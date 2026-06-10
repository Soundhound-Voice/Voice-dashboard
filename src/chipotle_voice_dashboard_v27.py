"""
Chipotle Voice Performance Dashboard Generator v26
━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━━
NEW in v26: Fixed header bar stat alignment — renderInsight() now uses the same
            Amelia/Escalated logic as renderKpis(): handled = pureAmelia + orderingCnt
            (was: componentOf()==='Amelia Handled', which silently excluded Ordering rows).
            Escalated count now excludes queue==='Ordering' rows (consistent with KPI cards).
            Fixed normalize_queue(): 'Direct Manager Escalation' (escalationPath value seen
            in June 8 2026 data, detectedManager=Yes, escalationString=2222) now correctly
            maps to Restaurant Transfer. Added 'manager' substring check to restaurant branch
            and added explicit QUEUE_LABELS entry as safety net. Affected: 35 calls/day that
            were previously rendering as an orphan KPI card.
NEW in v20: Repeat Callers tab — self-contained worker tab showing callers who called
            2+ times on the same day from the same phone number (from Custom Metrics
            userPhoneNumber field). KPI cards: % Repeat Callers, Count, Max Calls,
            Total Repeat-Call Volume. Top 5 accordion with per-call history (time, queue,
            intent, cluster, status, restaurant, transcript modal). All Repeat Callers
            summary table with search/filter and CSV export. Phone numbers masked to
            xxx-xxx-XXXX. Also: "product transfer" → "inventory transfer" throughout.
NEW in v23: Mixed file-type support — magic-byte detection auto-identifies true file
            format regardless of extension (e.g. .csv saved from Excel is read as Excel).
            Chunked read progress — status bar updates every 2,000 rows (Excel) / 5,000
            rows (CSV) so large files never appear frozen. GUI progress handler tolerates
            None pct values from mid-read ticks.
NEW in v18: Fixed Robo/Spam visibility in Amelia Handled Pareto — (1) default SELECT.component changed from 'All' to 'Amelia Handled' so Pareto shows Handled sub-clusters (incl. Robo/Spam) on load; (2) Pareto title shows 'Click a component to isolate' hint when in All mode; (3) Store tab handled count aligned to componentOf()==='Amelia Handled' instead of isContained flag to eliminate KPI discrepancy.
NEW in v17: Conservative wrong-transfer audit logic — added legitimate Restaurant-transfer guard for employee/store/hiring/lost-item/vendor/facilities/manager calls; Signal 2 (Care: cluster) no longer auto-flags by itself; requires explicit Care/Catering evidence and suppresses false positives from broad NLU labels.
NEW in v16: Fixed wrong-transfer detection — catering false-positive guard (Signal 1), reversed interaction iteration, Signal 3 scoped to userUtterance only, over-broad keywords removed, Signal 4 (catering-to-restaurant mis-route) added, reason_text() pre-computed once per row.
NEW in v15: Fixed missing Wrong Transfers panel HTML (tab was present but panel div absent).
            Removed duplicate build_html() definition.
            Fixed stale "Ollama" references in pipeline comments → GGUF.
            Removed unused `pad` variable in App GUI.
            Eliminated double computeLiveStoreStats() call in store table rendering.

NEW in v14: Quantized LLM Layer via llama-cpp-python (GGUF)
            Loads a local .gguf file directly (e.g. Qwen3-1.7B-Q4_K_M.gguf).
            Re-classifies low-confidence TF-IDF records — 100% local, zero cloud.
            Requires: pip install llama-cpp-python
            Falls back gracefully to TF-IDF if llama_cpp not installed or model fails.
            GGUF corrections feed the DQL weight map for future runs.
            Browse button in GUI to select any .gguf file; batch size configurable.

NEW in v13: New tab "Wrong Transfers" — calls routed to Restaurant
            that should have gone to Care (delivery complaints, order issues, refunds).
            14 new granular Care micro-clusters.
            Distilled + Quantized Learning (DQL): TF-IDF only, no API calls.
            Pure-Python, zero external dependencies.

NEW in v12: Restaurant KPI spotlight cards (Max Volume / Max Escalation% / Max Amelia%)
            Unique restaurant count on Main KPI bar with Restaurant View drilldown click
            Deep-dive escalation cluster overhaul for Restaurant channel.
            Abandoned + Amelia Handled cluster taxonomy.

NEW in v11: Two-layer NLU cluster engine
  Layer 1 — Pure-Python TF-IDF semantic classifier (zero dependencies, instant)
  Layer 2 — GGUF LLM enrichment for low-confidence records (local, no API key)
  Sidecar — Saves cluster map as <csv_name>_clusters.json next to the CSV

Tabs:
  Tab 1 — Performance Dashboard  (trend, pie, sub-cluster pareto, conversation table)
  Tab 2 — Restaurant View        (per-store KPIs, daily trend, store table)
  Tab 3 — Wrong Transfers        (mis-routed calls: Restaurant queue → should be Care)
"""
import csv, json, os, re, math, collections, threading, time
from datetime import datetime
from tkinter import (Tk, filedialog, messagebox, Button, Label,
                     Entry, StringVar, IntVar, Frame, ttk, Text, Scrollbar, END,
                     Listbox, MULTIPLE, EXTENDED)
try:
    import openpyxl
    _OPENPYXL_OK = True
except ImportError:
    _OPENPYXL_OK = False

# ═══════════════════════════════════════════════════════════════════════════════
# CONSTANTS
# ═══════════════════════════════════════════════════════════════════════════════
ROBO_KEYWORDS = [
    'verify your business', 'google voice search', '8775569255', 'press nine to opt out',
    'opt out', 'not display on google', 'business listing', 'search results',
]

QUEUE_LABELS = {
    'restaurant transfer': 'Restaurant Transfer',
    'default care agent':  'Care Team',
    'never delivered care agent': 'Care Team',
    'catering team':  'Catering Team',
    'ordering':       'Ordering',
    'chipotle::chipotle': 'Care Team',
    'n/a':            'Care Team',
    '':               'Other Queue',
    'direct manager escalation': 'Restaurant Transfer',  # detectedManager=Yes, escalationString=2222
}

ALL_QUEUES = ['Restaurant Transfer', 'Ordering', 'Care Team', 'Catering Team']

# ═══════════════════════════════════════════════════════════════════════════════
# NLU TAXONOMY  ─  each label maps to a rich natural-language description
# The TF-IDF vectoriser builds cosine similarities against these descriptions.
# Claude API uses the label list + rules from NLU_SYSTEM_PROMPT.
# ═══════════════════════════════════════════════════════════════════════════════
NLU_TAXONOMY = {
    # ── RESTAURANT TRANSFER: Employee Absence / Attendance ────────────────────
    # All variants of an employee reporting they are not coming in or are sick.
    # "calling in sick", "calling off", "call out", "call up", "employee call off",
    # "i'm an employee calling off", "i need to call off", "calling out of work" all map here.
    "Emp: Sick Leave / Call-Off":
        "calling off calling in sick call out sick employee call off i need to call off "
        "calling out of work i am an employee calling off not coming in sick today "
        "call in sick employee calling off calling off work i'm calling off "
        "i worked there and i want to call off i need a call out for my shift "
        "employee calling in sick i'm an employee who needs to call in sick "
        "calling out calling up feel sick can't come into work "
        "talk to a manager i'm sick speak to manager calling off "
        "calling to speak to a manager about calling off manager call off "
        "i need to speak to a manager i am sick i'm sick i need to call off "
        "speak to manager sick day i am an employee and i am sick "
        "i won't be coming in today i'm not going to be in i can't make it to my shift "
        "i'm not feeling well and won't be in calling to let them know i'm sick "
        "employee sick day report absence i need to report an absence for my shift "
        "i work here i'm sick calling off calling in i need to call off for today "
        "i work at this chipotle and i am calling in sick i work here and i'm calling off "
        "i am an employee here and i need to call off i'm a crew member calling off "
        "i'm a worker here calling in sick calling out of work today sick leave",

    # ── RESTAURANT TRANSFER: Employee Late ────────────────────────────────────
    "Emp: Late / Running Late":
        "late for work late for my shift running late going to be late i will be late "
        "i am late i'm late a little late late to work",

    # ── RESTAURANT TRANSFER: Employee Schedule ────────────────────────────────
    "Emp: Schedule / Shift Query":
        "my schedule what time do i work my shift clock in clock out my hours "
        "when am i working check my schedule work today work tomorrow shift hours",

    # ── RESTAURANT TRANSFER: Employee Pay ─────────────────────────────────────
    "Emp: Payroll / Paycheck":
        "paycheck payroll pay wages direct deposit w2 tax form missing pay pay stub 1099",

    # ── RESTAURANT TRANSFER: New Hire Onboarding ─────────────────────────────
    # "uniform and start date" is a single concept — new hire asking what they need.
    "Emp: Onboarding / New Hire":
        "uniform and start date start date first day when do i start orientation onboarding "
        "new hire new employee what to wear dress code i just got hired i was just hired "
        "on boarding what date and time do i need to be ready for on boarding "
        "uniform star pase pay in uniform i'm a new employee",

    # ── RESTAURANT TRANSFER: Inter-Store Food / Inventory Transfer ────────────
    # Employee or manager at one Chipotle calling another to borrow/transfer product.
    "Emp: Food / Inventory Transfer":
        "i'm a manager from another store calling about a food transfer "
        "send inventory inventory transfer request "
        "i work at another location transfer ingredients supply request "
        "borrow product between stores chipotle location transfer "
        "kitchen leader from another chipotle looking to request a transfer of food "
        "i work here i need to borrow ingredients i'm another store picking up product "
        "send inventory manager calling to borrow inventory transfer "
        "transfer food ingredients transfer product i work at another location "
        "i need to cancel an online order calling about an inventory transfer",

    # ── RESTAURANT TRANSFER: Employee Wants to Reach Store ────────────────────
    # DATA INSIGHT (May 5-13 2026): 34.6% of restaurant transfers = employee identity statements
    # Key phrases: "i work here", "i work for chipotle", "i'm an employee", "i am an employee",
    # "i work at this location", "i work there", "i work at the restaurant"
    # These callers escalate because Amelia does not recognize them as employees needing
    # direct store routing — critical improvement area.
    "Emp: Wants to Reach Store Staff":
        "i work for chipotle speak to manager employee speak to manager "
        "i work here speak to the manager employee trying to speak with a manager "
        "speak to store employee talk to store employee contact store i work here "
        "employee need to speak to manager i am an employee speak to manager "
        "i work at this chipotle i work at this location i work there "
        "i'm a crew member i'm a team member i'm a worker here "
        "i am an employee here calling the store i work at this restaurant "
        "i'm an employee trying to reach the store employee calling the restaurant "
        "crew member calling worker at chipotle staff member calling team member "
        "i work here and i need to i work here i need i'm an employee calling "
        "i am an employee calling the restaurant i work here i need to speak with someone",

    # ── RESTAURANT TRANSFER: Employee Workplace Complaint ─────────────────────
    "Emp: Workplace Complaint":
        "complaint about coworker rude employee harassment hostile workplace disrespect "
        "staff problem issue with worker toxic environment issue with an employee",

    # ── RESTAURANT TRANSFER: Employee Injury / Workers Comp ──────────────────
    "Emp: Injury / Workers Comp":
        "injured at work workers compensation work injury slip fall hurt on the job incident at work",

    # ── RESTAURANT TRANSFER: Employee Transfer Request ────────────────────────
    "Emp: Store Transfer Request":
        "employee requesting transfer to another store lateral transfer move to another chipotle",

    # ── MANAGER: Speak to Manager for Hiring / Interview ─────────────────────
    # Applicant or employee calling SPECIFICALLY to reach a hiring manager.
    # DATA INSIGHT: 5.1% of restaurant transfers = hiring manager requests
    "Mgr: Reach Hiring Manager":
        "speak to a hiring manager trying to reach a hiring manager "
        "speak to the hiring manager i applied for a job speak to store manager "
        "i need to speak with a manager about hiring hire manager "
        "speak to manager about interview calling to speak to the manager about my job interview "
        "i would like to speak to the manager about an interview "
        "results of a job interview speak to manager "
        "talk to a manager about a job interview speak to manager regarding interview "
        "i need to speak to a manager i had an interview i'm calling about an interview manager "
        "calling to discuss interview with manager interview manager hiring",

    # ── MANAGER: Speak to Manager for Complaint / Order Issue ────────────────
    "Mgr: Complaint / Order Issue via Manager":
        "speak to a manager about my order speak to manager about wrong food "
        "i need a manager i need to speak to a manager because i need a refund "
        "i have a problem about my order so i need to speak to a manager "
        "i need to speak to a manager about wrong food bad experience complaint "
        "i need to speak to a manager refund food quality issue urgent",

    # ── MANAGER: Generic Manager Request (no context) ─────────────────────────
    # DATA INSIGHT: 15.4% of restaurant transfers = generic manager requests
    # Many are employees saying "I work here, I need to speak to a manager" — no sick/interview context
    "Mgr: Speak to Manager - General":
        "speak to a manager can i speak to a manager talk to a manager "
        "manager please i need a manager speak to the manager talk to the manager "
        "can i speak with the manager general manager store manager manager "
        "speak with a manager i want to speak to a manager "
        "i need to reach a manager i need to get a manager on the phone "
        "is the manager available can i get the manager "
        "just need to speak to a manager real quick get me a manager",

    # ── MANAGER: Store Operations (manager-to-manager) ────────────────────────
    "Mgr: Store Operations":
        "manager from another store calling for the manager returning a call from the manager "
        "manager call back operational coordination catering approval call out approval "
        "i am manager calling for another store i am the owner of the building speak to general manager",

    # ── HIRING: Interview Follow-Up ───────────────────────────────────────────
    # Had an interview, calling to check status — haven't heard back.
    # DATA INSIGHT: 12.4% of restaurant transfers = interview follow-up (largest hiring cluster)
    "Hiring: Interview Follow-Up":
        "i'm calling about a recent job interview i just want to know the status "
        "i had an interview monday tuesday saturday and would like to see if they went over it "
        "interview update interview status touching base on interview status "
        "i'm calling about an interview that was 2 weeks ago and i haven't heard anything back "
        "i haven't heard back from my interview checking on interview results following up on interview "
        "did i get the job interview follow up calling about interview outcome "
        "i had an interview and i'm just calling to find out if i got the position "
        "interview was last week and i haven't heard back i'm following up on a job interview "
        "i applied for a position and i had an interview i wanted to follow up "
        "checking on interview status haven't received a callback after interview "
        "i'm wondering if they made a decision about my interview",

    # ── HIRING: Confirm Upcoming Interview ────────────────────────────────────
    # Has a scheduled interview, wants to confirm it is still happening.
    "Hiring: Confirm Interview Appointment":
        "i'm calling to confirm an interview to confirm an interview "
        "i have an interview at 10:30 i have an interview on may 10 at 2pm "
        "i need to confirm a job interview is the interview still on for that day "
        "i'm looking to speak to the manager because i recently scheduled an interview "
        "i want to ask if the interview is still set for the time i was scheduled "
        "i have an interview but it's saying they're closed interview appointment upcoming interview "
        "i'm waiting for the doors to get unlocked for my interview",

    # ── HIRING: Are You Hiring / Submit Application ───────────────────────────
    "Hiring: Application / Are You Hiring":
        "are you guys hiring are you all hiring are you hiring i'm seeing if you guys are hiring "
        "i'm calling about hiring hiring opportunity i applied for a job position "
        "i just put in an application i'm looking for open positions career job opening",

    # ── OTHER RESTAURANT TRANSFER ─────────────────────────────────────────────
    "Lost Belongings":
        "lost and found i left something at the store left my wallet phone purse keys sunglasses "
        "forgot something at the restaurant left behind",

    "Vendor / Supplier":
        "vendor supplier delivery driver shipment truck distributor business to business",

    "Facilities / Maintenance":
        "bathroom restroom broken maintenance facility hvac air conditioning pest rodent "
        "cleanliness health code facilities maintenance repair",

    "Automobile / Parking Incident":
        "car parking lot damage automobile incident fender bender hit my car vehicle damage",

    "Injury / Incident Report":
        "customer injured at restaurant slip fall hurt accident burn customer injury",

    "Donation / Community Request":
        "donation charity sponsor community fundraiser school request",

    # ── CARE TEAM ─────────────────────────────────────────────────────────────
    "Care: Delivery Issue":
        "delivery problem doordash grubhub ubereats instacart order never delivered not received driver issue",

    "Care: Missing / Wrong Item":
        "missing item wrong item incorrect order didn't receive item left out wrong food",

    "Care: Order Pickup Issue":
        "pick up pickup order wrong bag order not ready confusion at counter existing order",

    "Care: Refund / Compensation":
        "refund compensation reimburse credit charge dispute billing payment issue overcharged double charged",

    "Care: Food Quality / Safety":
        "bad food quality food poisoning sick after eating cold food hair in food foreign object raw undercooked",

    "Care: Cancel Order":
        "cancel order cancel an order i need to cancel my order cancel an online order",

    "Care: Online Order / App Issue":
        "chipotle app online order website mobile order digital order order modification wrong location",

    "Care: Catering Issue":
        "catering order problem large group order catering manager corporate office order catering inquiry",

    "Care: Promotions / Rewards":
        "reward points coupon promo promotion free burrito discount teacher nurse military first responder loyalty",

    "Care: In-Store Service Complaint":
        "in store service complaint long wait line rude staff dirty restaurant poor experience",

    "Care: IT / Tech Support":
        "POS system iPad internet printer register technical issue IT support repair computers store technology",


    # ── CARE: Delivery — Third-Party (DoorDash / Uber Eats etc.) ─────────────
    "Care: Third-Party Delivery Issue":
        "doordash uber eats grubhub instacart order placed through delivery partner "
        "doordash driver problem ubereats issue order via doordash delivery app "
        "placed order through doordash haven't received door dash never delivered "
        "delivery through a third party order through delivery service partner",

    # ── CARE: Delivery — Not Received (first-party or unknown) ────────────────
    "Care: Order Never Delivered":
        "order never arrived never received my order didn't get my delivery "
        "order not delivered still waiting for delivery package not arrived "
        "delivery never showed up order didn't come",

    # ── CARE: Wrong Items in Delivery ─────────────────────────────────────────
    "Care: Wrong/Missing Items - Delivery":
        "delivery order wrong items missing from delivery got wrong food in delivery "
        "delivery order incorrect items missing from my delivery order "
        "got someone else's delivery my delivery had wrong food",

    # ── CARE: Wrong Items - In-Store Pickup ───────────────────────────────────
    "Care: Wrong/Missing Items - Pickup":
        "picked up my order and it was wrong missing items from pickup order "
        "got to store and order was wrong in store pickup was incorrect "
        "went to pick up and something was missing from bag",

    # ── CARE: Order Cancellation ──────────────────────────────────────────────
    "Care: Cancel / Modify Order":
        "need to cancel my order i want to cancel cancel an online order "
        "i placed wrong order need to change it modify order change my order "
        "placed at wrong location need to fix order",

    # ── CARE: Refund / Credit ─────────────────────────────────────────────────
    "Care: Refund / Credit Request":
        "i need a refund want my money back requesting refund get a refund "
        "credit back to card compensation for bad order billing error "
        "overcharged double charged charge dispute unauthorized charge "
        "reimburse me for the order",

    # ── CARE: Food Safety / Contamination ─────────────────────────────────────
    "Care: Food Safety Concern":
        "hair in food foreign object in food sick after eating food poisoning "
        "found something in my food there was a bug in my food "
        "contamination food safety health concern hygiene issue "
        "found hair in my burrito got sick from chipotle",

    # ── CARE: Food Temperature / Quality ──────────────────────────────────────
    "Care: Food Quality Complaint":
        "food was cold food not hot cold food bad quality food wasn't fresh "
        "food was undercooked overcooked soggy wrong temperature food quality issue "
        "food tasted bad stale food not good quality food complaint",

    # ── CARE: In-Store Service Complaint (specific) ────────────────────────────
    "Care: In-Store Service - Rude Staff":
        "rude employee staff member was rude disrespectful employee "
        "employee was mean unfriendly staff bad customer service from employee "
        "worker treated me poorly rudeness complaint",

    # ── CARE: App / Digital Order Problem ─────────────────────────────────────
    "Care: App / Website Order Problem":
        "chipotle app not working app glitch website issue mobile order problem "
        "order through app order on website can't place online order "
        "digital order problem app crashed order disappeared on app "
        "charged but no order went through app error website error",

    # ── CARE: Catering Complaint / Issue ──────────────────────────────────────
    "Care: Catering Complaint":
        "problem with catering order catering order was wrong catering issue "
        "had an issue with my catering catering order complaint "
        "catering wasn't ready catering order not right problem with large group order",

    # ── CARE: Rewards / Loyalty Points ────────────────────────────────────────
    "Care: Rewards / Loyalty Issue":
        "reward points not showing missing reward points coupon not working "
        "promo code issue free burrito reward discount not applied "
        "loyalty points missing rewards account issue",

    # ── CARE: Billing / Payment Issue ─────────────────────────────────────────
    "Care: Billing / Payment Dispute":
        "charged wrong amount wrong charge on my card payment declined "
        "can't pay at chipotle billing problem payment issue overcharged "
        "duplicate charge double billed credit card issue",

    # ── FAQ / AMELIA HANDLED ──────────────────────────────────────────────────
    "FAQ: Ordering / Online":
        "customer calling to place a food order want to order a burrito bowl",

    "FAQ: Hours / Location":
        "store hours open close address location directions what time open when do you close",

    "FAQ: Menu / Nutrition / Allergen":
        "menu nutrition calories allergy allergen gluten vegan vegetarian protein ingredients dairy",

    "FAQ: Inventory / Availability":
        "item available out of stock sold out do you have inventory run out",

    "FAQ: General Info":
        "general information question contact phone number website about chipotle",

    # ── SPECIAL ───────────────────────────────────────────────────────────────
    "Robo / Spam":
        "verify business google voice search 8775569255 opt out press nine spam telemarketer robocall automated "
        "due to lack of verification your business may not show up on google search results",

    "Human: Rep / Agent Request":
        "speak to a representative representative customer service department speak to someone "
        "agent operator speak to an agent speak to an associate speak with a representative "
        "speak to a team member speak with someone customer service representative real person "
        "live agent want to speak to someone dial zero for representative "
        "i need a real person can i talk to a human i want to speak with a real person",

    "Spanish / Multi-lingual":
        "espanol hola señor si sí gracias como necesito hablar",

    # ── ABANDONED CALL CLUSTERS ───────────────────────────────────────────────
    # DATA INSIGHT (May 5-13 2026): 797 abandons total
    # 38.6% Robo/spam | 15.8% Silent | 12.3% Rep/agent request | 8.6% Manager request
    # 4.1% Missing order | 1.4% Emergency | 1.2% Delivery
    "Abn: Robo / Spam Abandon":
        "verify your business 8775569255 opt out press nine google voice search spam "
        "google voice clients are currently having trouble finding you "
        "not display on google voice searches lack of verification your business "
        "business not showing up on google press zero to verify",

    "Abn: Silent / No Utterance":
        "caller hung up immediately no utterance silent call no speech detected hung up",

    "Abn: Rep / Agent Request Abandon":
        "representative agent operator customer service speak to someone live agent "
        "talk to a human real person abandoned while waiting for agent transfer",

    "Abn: Manager Request Abandon":
        "speak to a manager need a manager talk to manager abandoned waiting for manager "
        "want to speak with a manager manager request abandoned",

    "Abn: Missing Order Abandon":
        "missing order my order was not received i never got my order abandoned",

    "Abn: Emergency Abandon":
        "emergency urgent this is an emergency abandoned emergency call",

    "Abn: Delivery Issue Abandon":
        "delivery issue doordash ubereats grubhub delivery problem abandoned waiting",

    # ── AMELIA HANDLED CLUSTERS ───────────────────────────────────────────────
    # DATA INSIGHT (May 5-13 2026): 602 Amelia handled calls
    # 78.7% Ordering IVR | 68.1% Hours/location | 70.3% General FAQ | 21.9% Outside hours
    "Hdl: Hours / Location Info":
        "store hours what time do you close are you open what time do you open "
        "when do you open when do you close closing time hours today hours tomorrow "
        "open today closed today i called to check your hours",

    "Hdl: Outside Hours (Closed)":
        "we're currently closed calling outside of business hours store is closed "
        "after hours call outside operating hours we open at",

    "Hdl: General FAQ (faqResponse)":
        "general question about chipotle how do i general information faq frequently asked question "
        "can you help me with a question about your restaurant general inquiry",

    "Hdl: Ordering IVR Handled":
        "ordering online ordering app ordering customer placed order digital ordering "
        "order through app order on website helped with ordering",

    "Hdl: Location Lookup":
        "find a chipotle near me chipotle near me location address directions store locator",
}

NLU_LABELS = list(NLU_TAXONOMY.keys())


# ═══════════════════════════════════════════════════════════════════════════════
# CITY COORDINATES  (lat, lon)
# ═══════════════════════════════════════════════════════════════════════════════
CITY_COORDS = {
    'Alcoa':(35.7898,-84.0277),'Alexandria':(38.8048,-77.0469),'Atlanta':(33.7490,-84.3880),
    'Austin':(30.2672,-97.7431),'Bellingham':(48.7519,-122.4787),'Billings':(45.7833,-108.5007),
    'Bridgeton':(39.4262,-75.2338),'Bronx':(40.8448,-73.8648),'Buckeye':(33.3703,-112.5838),
    'Cambridge':(42.3736,-71.1097),'Carmel':(39.9784,-86.1180),'Cartersville':(34.1651,-84.7999),
    'Charlottesville':(38.0293,-78.4767),'Chevy Chase':(38.9834,-77.0780),'Chicago':(41.8781,-87.6298),
    'Chula Vista':(32.6401,-117.0842),'Cincinnati':(39.1031,-84.5120),'Clearwater':(27.9659,-82.8001),
    'Crowley':(30.2138,-92.3746),'Crystal':(45.0313,-93.3635),'Deerfield':(42.1731,-87.8445),
    'Dekalb':(41.9297,-88.7500),'Downey':(33.9401,-118.1332),'Easton':(40.6884,-75.2207),
    'El Centro':(32.7920,-115.5631),'El Segundo':(33.9192,-118.4165),'Elkton':(39.6062,-75.8313),
    'Englewood':(39.6486,-104.9878),'Evans':(40.3786,-104.6917),'Garden City':(40.7268,-73.6358),
    'Garland':(32.9126,-96.6389),'Hebron':(38.9070,-84.7038),'Hermosa Beach':(33.8622,-118.3995),
    'Houston':(29.7604,-95.3698),'Hudson':(41.2403,-81.4412),'Hudson Oaks':(32.7468,-97.6806),
    'Humble':(29.9988,-95.2627),'Indian Land':(34.9815,-80.8562),'Joliet':(41.5250,-88.0817),
    'Kalispell':(48.1920,-114.3168),'Kansas City':(39.0997,-94.5786),'King George':(38.2665,-77.0861),
    'King of Prussia':(40.0887,-75.3823),'Lakewood':(39.7047,-105.0814),'Las Vegas':(36.1699,-115.1398),
    'Lebanon':(39.4284,-84.2022),'Marietta':(33.9526,-84.5499),'Mechanicsburg':(40.2140,-77.0086),
    'Mentor On The Lake':(41.7025,-81.3564),'Midlothian':(37.5279,-77.6448),'Milledgeville':(33.0801,-83.2321),
    'Monterey':(36.6002,-121.8947),'Moorhead':(46.8738,-96.7678),'Moosic':(41.3537,-75.7246),
    'Mt Pleasant':(32.8323,-79.8626),'Nashville':(36.1627,-86.7816),'New York':(40.7128,-74.0060),
    'Newark':(37.5295,-122.0401),'Orange':(33.7879,-117.8531),'Peoria':(40.6936,-89.5890),
    'Petaluma':(38.2324,-122.6367),'Philadelphia':(39.9526,-75.1652),'Prince Frederick':(38.5401,-76.5860),
    'Reisterstown':(39.4612,-76.8358),'Ridgecrest':(35.6225,-117.6709),'Rumford':(44.5515,-70.5542),
    'San Diego':(32.7157,-117.1611),'Santa Ana':(33.7455,-117.8677),'Seal Beach':(33.7414,-118.1048),
    'Sharonville':(39.2681,-84.4130),'Silverthorne':(39.6317,-106.0660),'Simi Valley':(34.2694,-118.7815),
    'Spring':(30.0799,-95.4172),'St. Charles':(41.9142,-88.3084),'Stamford':(41.0534,-73.5387),
    'Uniontown':(39.8995,-79.7164),'Washington':(38.9072,-77.0369),'Wayne':(40.0468,-75.3855),
    'West Caldwell':(40.8401,-74.2904),'West Sacramento':(38.5805,-121.5305),'Westfield':(40.0598,-74.1016),
    'Westmont':(39.9045,-75.0516),'White Hall':(36.2748,-92.3982),
}

# ═══════════════════════════════════════════════════════════════════════════════
# LAYER 1 — TF-IDF NLU ENGINE
# ═══════════════════════════════════════════════════════════════════════════════
def _tokenize(text):
    return re.findall(r'[a-z]+', (text or '').lower())

def _build_tfidf_index(docs):
    """Build TF-IDF index over the taxonomy descriptions."""
    tokenized = [_tokenize(d) for d in docs]
    N = len(tokenized)
    df = collections.Counter()
    for toks in tokenized:
        for t in set(toks): df[t] += 1
    idf = {t: math.log((N + 1) / (df[t] + 1)) + 1 for t in df}
    vocab = sorted(idf)
    vidx = {v: i for i, v in enumerate(vocab)}
    mat = []
    for toks in tokenized:
        tf = collections.Counter(toks)
        total = max(len(toks), 1)
        vec = [0.0] * len(vocab)
        for t, cnt in tf.items():
            if t in vidx:
                vec[vidx[t]] = (cnt / total) * idf[t]
        norm = math.sqrt(sum(v * v for v in vec)) or 1
        mat.append([v / norm for v in vec])
    return vidx, idf, mat

def _vectorize(text, vidx, idf, size):
    toks = _tokenize(text)
    tf = collections.Counter(toks)
    total = max(len(toks), 1)
    vec = [0.0] * size
    for t, cnt in tf.items():
        if t in vidx:
            vec[vidx[t]] = (cnt / total) * idf.get(t, 0)
    norm = math.sqrt(sum(v * v for v in vec)) or 1
    return [v / norm for v in vec]

def _cosine(v1, v2):
    return sum(a * b for a, b in zip(v1, v2))

# Pre-build index at module load time
_TAX_DESCRIPTIONS = list(NLU_TAXONOMY.values())
_TFIDF_VIDX, _TFIDF_IDF, _TFIDF_MAT = _build_tfidf_index(_TAX_DESCRIPTIONS)
_TFIDF_SIZE = len(_TFIDF_VIDX)

HIGH_CONF_THRESHOLD = 0.30   # top cosine score must exceed this
GAP_THRESHOLD       = 0.05   # gap between top-1 and top-2 scores


def nlu_classify(text):
    """
    Layer 1 TF-IDF classification.
    Returns (label, score, is_high_conf).
    """
    if not text or not text.strip():
        return 'Other / Unclassified', 0.0, False

    # Hard-coded robo guard (fast string match, always wins)
    tl = text.lower()
    if any(k in tl for k in ROBO_KEYWORDS):
        return 'Robo / Spam', 1.0, True

    vec = _vectorize(text, _TFIDF_VIDX, _TFIDF_IDF, _TFIDF_SIZE)
    sims = sorted(
        [(c, lbl) for lbl, c in
         zip(NLU_LABELS, (_cosine(vec, tv) for tv in _TFIDF_MAT))],
        reverse=True
    )
    top_score, top_label = sims[0]
    gap = sims[0][0] - sims[1][0]
    is_high_conf = (top_score >= HIGH_CONF_THRESHOLD and gap >= GAP_THRESHOLD)
    return top_label, top_score, is_high_conf


# ═══════════════════════════════════════════════════════════════════════════════
# HELPERS  (unchanged from v10)
# ═══════════════════════════════════════════════════════════════════════════════

# ═══════════════════════════════════════════════════════════════════════════════
# WRONG TRANSFER DETECTION  (v17 — conservative audit logic)
# A "wrong transfer" = escalated to Restaurant queue BUT the call intent signals
# a different destination is correct. Two mis-route classes are detected:
#   CLASS A — should-be-Care: order complaints, delivery issues, refunds, etc.
#   CLASS B — should-be-Catering: catering order issues sent to restaurant instead
#
# Detection signals (evaluated in order, most reliable first):
#   Signal 1: CustomMetrics escalationToCareTeam=Yes (Care mis-route only)
#             — skipped if escalationToCatering=Yes is also set (catering call,
#               not a Care mis-route; handled by Signal 4)
#             — iterates reversed(interactions) so last/final intent wins
#   Signal 2: explicit user-utterance keyword heuristics for Care need
#             (scoped to userUtterance fields only; threshold ≥2 or one strong phrase)
#   Signal 3: escalationToCatering=Yes while queue == Restaurant Transfer
#   Signal 4: conservative NLU cluster assist — a Care: cluster is used only
#             when explicit Care evidence exists and no legitimate Restaurant
#             context is present
#             (catering call mis-routed to restaurant)
#
# FIX v17 changelog:
#   - Added RESTAURANT_VALID_TRANSFER_KEYWORDS guard to suppress false positives
#     for employee, store-contact, hiring/interview, lost item, vendor, facilities,
#     schedule/payroll/onboarding, and generic manager calls.
#   - Signal 2 no longer auto-flags every NLU cluster starting with Care:.
#   - Wrong transfer requires explicit Care/Catering evidence unless CustomMetrics
#     strongly says Care and there is no Restaurant-valid context.
#
# FIX v16 changelog:
#   - Signal 1: catering guard prevents false-positive on dual-flagged catering calls
#   - Signal 1: reversed(interactions) so final-turn intent takes priority
#   - Signal 3: now scans userUtterance strings only, not full reason_text blob
#   - Signal 3: removed over-broad terms ('complaint','charge','billing','long wait')
#   - Signal 4: new — detects catering-to-restaurant mis-routes (previously invisible)
#   - detect_wrong_transfer() now accepts pre_computed_utterances kwarg to avoid
#     re-building the utterance string (caller pre-computes once)
# ═══════════════════════════════════════════════════════════════════════════════

# Unambiguous signals that a Care Team agent is needed (scoped to user utterances).
# Terms here must clearly indicate Care intent; avoid words like 'complaint',
# 'charge', or 'billing' that appear in legitimate restaurant-side calls.
CARE_MISMATCH_KEYWORDS = [
    # Refund / compensation
    'refund', 'compensation', 'reimburse', 'credit',
    # Delivery partners
    'doordash', 'ubereats', 'grubhub', 'instacart',
    'not delivered', 'never received', 'delivery issue',
    # Order quality problems
    'missing item', 'wrong item', 'incorrect order',
    'food poisoning', 'sick after eating', 'hair in',
    'cold food', 'food was cold',
    # Digital order issues
    'app issue', 'website order', 'online order issue',
    'cancel order', 'order not right', 'order wrong',
    'order incorrect', 'pickup issue',
    # Explicit Care routing language
    'care team', 'care agent', 'support team',
    'problem with my order', 'issue with order',
    'overcharged', 'double charged',
]

# Terms that clearly indicate a catering call (used for Signal 4 + Signal 1 guard).
CATERING_KEYWORDS = [
    'catering', 'catering order', 'bulk order', 'group order',
    'event order', 'catering team', 'catering delivery',
]

# Restaurant-valid contexts. If one of these appears without explicit Care/Catering
# evidence, the transfer to Restaurant should NOT be counted as wrong.
# This is the core v17 audit fix: it protects employee/store/hiring/lost-item calls
# from being falsely flagged just because the NLU label starts with "Care:".
RESTAURANT_VALID_TRANSFER_KEYWORDS = [
    # Employee / staff / store contact
    'employee', 'i work here', 'i work there', 'i work at this', 'i work for chipotle',
    'crew member', 'team member', 'staff member', 'worker here', 'calling off',
    'call off', 'calling out', 'call out', 'sick', 'shift', 'schedule', 'late',
    'paycheck', 'payroll', 'w2', 'uniform', 'orientation', 'start date',
    'new hire', 'onboarding', 'food transfer', 'inventory transfer',
    'borrow product', 'another store',
    # Hiring / interview
    'hiring', 'interview', 'application', 'applied for a job', 'job application',
    'are you hiring', 'open positions',
    # Store-side / manager / local-only requests
    'speak to a manager', 'talk to a manager', 'store manager', 'general manager',
    'reach the store', 'call the store', 'restaurant manager',
    # Lost item and local incidents
    'lost and found', 'left my', 'forgot my', 'lost my', 'wallet', 'phone', 'keys',
    'purse', 'sunglasses', 'car', 'parking lot', 'hit my car',
    # Vendor/facilities/community calls usually require local store/manager
    'vendor', 'supplier', 'shipment', 'truck', 'maintenance', 'bathroom', 'restroom',
    'hvac', 'repair', 'donation', 'fundraiser', 'sponsor',
]

# Single phrases that are strong enough to flag Care need by themselves.
# Broader words such as "credit" are intentionally excluded because they can
# appear in generic card/payment questions that are not proven wrong transfers.
STRONG_SINGLE_CARE_SIGNALS = [
    'refund', 'money back', 'doordash', 'uber eats', 'ubereats', 'grubhub',
    'instacart', 'not delivered', 'never received', 'missing item', 'wrong item',
    'incorrect order', 'food poisoning', 'sick after eating', 'hair in',
    'foreign object', 'overcharged', 'double charged', 'charged twice',
    'unauthorized charge', 'app issue', 'website order', 'online order issue',
    'problem with my order', 'issue with order', 'order wrong', 'order incorrect',
    'order not right', 'cancel order',
]

# Care clusters that can support wrong-transfer detection, but only when the
# utterance also contains explicit Care evidence and no Restaurant-valid guard.
CARE_CLUSTER_ASSIST_LABELS = {
    'Care: Delivery Issue', 'Care: Missing / Wrong Item', 'Care: Refund / Compensation',
    'Care: Food Quality / Safety', 'Care: Cancel Order', 'Care: Online Order / App Issue',
    'Care: Catering Issue', 'Care: Third-Party Delivery Issue', 'Care: Order Never Delivered',
    'Care: Wrong/Missing Items - Delivery', 'Care: Wrong/Missing Items - Pickup',
    'Care: Cancel / Modify Order', 'Care: Refund / Credit Request',
    'Care: Food Safety Concern', 'Care: Food Quality Complaint',
    'Care: App / Website Order Problem', 'Care: Catering Complaint',
    'Care: Billing / Payment Dispute',
}

def _has_any_phrase(text, phrases):
    return any(p in text for p in phrases)

def _is_legitimate_restaurant_context(utterance_text):
    return _has_any_phrase(utterance_text or '', RESTAURANT_VALID_TRANSFER_KEYWORDS)

def _care_signal_matches(utterance_text):
    return [k for k in CARE_MISMATCH_KEYWORDS if k in (utterance_text or '')]

def _has_strong_single_care_signal(utterance_text):
    return _has_any_phrase(utterance_text or '', STRONG_SINGLE_CARE_SIGNALS)

def _has_care_override_even_in_restaurant_context(utterance_text):
    """
    Some utterances are so clearly Care-owned that they should still be flagged
    even if the caller also mentions a manager, employee, hiring, or store.
    Keep this list narrow to avoid interview/lost-item false positives.
    """
    text = utterance_text or ''
    strict_phrases = [
        'doordash', 'uber eats', 'ubereats', 'grubhub', 'instacart',
        'not delivered', 'order never', 'never got my order',
        'missing item', 'wrong item', 'incorrect order', 'order wrong',
        'order incorrect', 'order not right', 'problem with my order', 'issue with order',
        'food poisoning', 'sick after eating', 'hair in', 'foreign object',
        'overcharged', 'double charged', 'charged twice', 'unauthorized charge',
        'money back', 'app issue', 'website order', 'online order issue',
        'cancel order', 'catering order',
    ]
    if _has_any_phrase(text, strict_phrases):
        return True
    # "refund" alone is not enough in a restaurant-valid context because ASR
    # can mix it with hiring/employee/lost-item utterances. Require order/money.
    if 'refund' in text and _has_any_phrase(text, ['order', 'money', 'charge', 'charged', 'food']):
        return True
    return False

def _extract_user_utterance_text(interactions):
    """Return lowercased concatenation of all userUtterance fields in interactions[]."""
    parts = []
    for ix in (interactions or []):
        if isinstance(ix, dict) and ix.get('userUtterance'):
            parts.append(str(ix['userUtterance']).lower())
    return ' '.join(parts)

def detect_wrong_transfer(queue, cluster, reason, interactions, cm,
                           _utterance_text=None):
    """
    Returns (is_wrong_transfer, wrong_transfer_reason).

    v17 audit principle:
      A Restaurant transfer is wrong only when there is explicit evidence that
      the call should have gone to Care/Catering. A broad NLU cluster such as
      "Care:" is not enough by itself, because many employee/store/hiring/lost
      item calls can be mislabeled by semantic clustering.

    Args:
        queue             : normalised queue name for this record
        cluster           : NLU cluster label (may start with 'Care:')
        reason            : pre-computed reason_text() string (kept for future
                            diagnostics; not used for keyword matching)
        interactions      : parsed list of interaction dicts from customMetrics
        cm                : top-level customMetrics dict
        _utterance_text   : optional pre-built lowercased user-utterance string;
                            pass this to avoid re-iterating interactions[]
    """
    if queue != 'Restaurant Transfer':
        return False, ''

    # Always scope keyword decisions to user utterances only. Do not scan the
    # full reason_text blob because it may contain internal routing labels.
    utt = _utterance_text if _utterance_text is not None else _extract_user_utterance_text(interactions)
    utt = (utt or '').lower()

    restaurant_valid_context = _is_legitimate_restaurant_context(utt)
    care_matches = _care_signal_matches(utt)
    has_strong_care_signal = _has_strong_single_care_signal(utt)
    catering_matches = [k for k in CATERING_KEYWORDS if k in utt]

    # ── Signal 1: CustomMetrics escalationToCareTeam=Yes ──────────────────────
    # Treat this as strong evidence only if it is not a dual-flagged catering
    # interaction and not contradicted by a clear Restaurant-valid context with
    # no Care evidence.
    for ix in reversed(interactions or []):
        if not isinstance(ix, dict):
            continue
        if ix.get('escalationToCareTeam') == 'Yes':
            if ix.get('escalationToCatering') == 'Yes':
                # Dual-flagged catering call — not a Care mis-route.
                continue
            if restaurant_valid_context and not (care_matches or has_strong_care_signal):
                # Example: employee/hiring/lost-item call that NLU incorrectly
                # tagged for Care. Keep it as a valid Restaurant transfer.
                continue
            care_reason = ix.get('careTeamEscalationReason', 'Care team required per CustomMetrics')
            return True, f'CustomMetrics: escalationToCareTeam=Yes ({care_reason})'

    # ── Signal 2: User-utterance keyword heuristics (Care mis-route) ──────────
    # Either two explicit Care terms OR one highly specific Care phrase is enough.
    if len(care_matches) >= 2 or has_strong_care_signal:
        if restaurant_valid_context and not _has_care_override_even_in_restaurant_context(utt):
            # Restaurant-valid call with weak/ambiguous Care language, e.g.
            # interview + "never received update" or manager + stray ASR term.
            pass
        else:
            return True, f'Utterance signals Care need: {", ".join((care_matches or ["strong care phrase"])[:4])}'

    # ── Signal 3: Catering intent routed to Restaurant ────────────────────────
    # escalationToCatering=Yes while landing in Restaurant Transfer = mis-route.
    for ix in reversed(interactions or []):
        if not isinstance(ix, dict):
            continue
        if ix.get('escalationToCatering') == 'Yes':
            catering_reason = ix.get('cateringEscalationReason', 'catering intent detected')
            return True, f'Catering mis-route: escalationToCatering=Yes ({catering_reason}) but landed in Restaurant Transfer'

    # Fallback catering keyword check on utterances.
    if catering_matches and not restaurant_valid_context:
        return True, f'Catering utterance signals mis-route to Restaurant: {", ".join(catering_matches[:3])}'

    # ── Signal 4: Conservative NLU cluster assist ─────────────────────────────
    # Do NOT auto-flag every Care: cluster. Use it only when it aligns with
    # explicit user utterance evidence and there is no legitimate restaurant cue.
    if (cluster in CARE_CLUSTER_ASSIST_LABELS or (cluster or '').startswith('Care:')):
        if not restaurant_valid_context and (care_matches or has_strong_care_signal or catering_matches):
            return True, f'NLU cluster "{cluster}" plus explicit Care/Catering utterance evidence'

    return False, ''

def parse_bool(v):
    return str(v).strip().lower() in {'true', '1', 'yes', 'y'}

def parse_timestamp(s):
    if not s: return None
    s = re.sub(r'\[.*?\]', '', s.strip())
    try: return datetime.fromisoformat(s)
    except Exception: pass
    for fmt in ('%Y-%m-%dT%H:%M:%S%z', '%Y-%m-%d %H:%M:%S'):
        try: return datetime.strptime(s, fmt)
        except Exception: pass
    return None

def parse_custom_metrics(raw):
    if not raw: return {}
    raw = str(raw)
    m = re.search(r'customMetrics=(\{.*\})', raw, re.S)
    txt = m.group(1) if m else raw.strip()
    try: return json.loads(txt)
    except Exception: return {}

def parse_handle_sec(t):
    nums = [int(x) for x in re.findall(r'\d+', str(t or ''))]
    if len(nums) >= 3: return nums[0]*3600 + nums[1]*60 + nums[2]
    if len(nums) == 2: return nums[0]*60 + nums[1]
    return nums[0] if nums else 0

def first_nonempty(*vals):
    for v in vals:
        if v is not None and str(v).strip(): return str(v).strip()
    return ''

def normalize_queue(path, esc_queue, interactions):
    q = str(path or '').lower().strip()
    if 'cater' in q: return 'Catering Team'
    if 'restaurant' in q or 'store' in q or 'manager' in q: return 'Restaurant Transfer'
    if 'care' in q or 'support' in q: return 'Care Team'
    for label, mapped in QUEUE_LABELS.items():
        if label in q: return mapped
    for ix in interactions or []:
        if not isinstance(ix, dict): continue
        if ix.get('escalationToCatering') == 'Yes': return 'Catering Team'
        if ix.get('escalationToRestaurant') == 'Yes': return 'Restaurant Transfer'
        if ix.get('careTeamEscalationReason'): return 'Care Team'
    return QUEUE_LABELS.get(q, q.title() if q else 'Other Queue')

def extract_last_user_utterance(transcript, interactions):
    for ix in reversed(interactions or []):
        if isinstance(ix, dict) and ix.get('userUtterance'):
            return str(ix['userUtterance']).strip()
    last = ''
    for line in str(transcript or '').split('||'):
        if line.strip().lower().startswith(('firstname lastname', 'user', 'customer')):
            m = re.search(r'\]:\s*(.*)$', line)
            last = (m.group(1) if m else line).strip()
    return last

def extract_all_user_utterances(transcript, interactions):
    utterances = []
    for ix in (interactions or []):
        if isinstance(ix, dict) and ix.get('userUtterance'):
            utterances.append(str(ix['userUtterance']).strip())
    if utterances: return ' '.join(utterances)
    lines = []
    for line in str(transcript or '').split('||'):
        if line.strip().lower().startswith(('firstname lastname', 'user', 'customer')):
            m = re.search(r'\]:\s*(.*)$', line)
            text = (m.group(1) if m else line).strip()
            if text.lower() not in {'yes','yeah','yep','no','nope','idk','ok','okay',
                                     'sure','yup','hi','hello','uh','um',''}:
                lines.append(text)
    last = extract_last_user_utterance(transcript, interactions)
    if last and last not in lines: lines.append(last)
    return ' '.join(lines)

def reason_text(cm, row, transcript, interactions):
    bits = []
    conv_topics = str(row.get('Conversation Topics', '') or '')
    if conv_topics and conv_topics != 'nan':
        for part in conv_topics.split('||'):
            topic = part.split('::')[0].strip()
            if topic: bits.append(topic)
    for key in ('Escalation Reason', 'Escalation Queue'):
        if row.get(key): bits.append(str(row[key]))
    for ix in interactions or []:
        if isinstance(ix, dict):
            for k in ('detectedEscalationReason','careTeamEscalationReason',
                      'cateringEscalationReason','llmSummary','userUtterance','intent'):
                if ix.get(k): bits.append(str(ix[k]))
    if cm.get('llmSummary'): bits.append(str(cm['llmSummary']))
    bits.append(extract_all_user_utterances(transcript, interactions))
    return ' '.join(bits).lower()

def extract_idk_events(transcript):
    events = []
    idk_phrases = ["i'm sorry, i don't understand", "i couldn't find an answer", 'try rephrasing']
    lines = str(transcript or '').split('||')
    for j, line in enumerate(lines):
        low = line.lower()
        if line.startswith('Amelia') and any(p in low for p in idk_phrases):
            user_utt = amelia_q = ''
            user_idx = -1
            for k in range(j-1, -1, -1):
                if lines[k].lower().startswith(('firstname lastname','user','customer')):
                    m = re.search(r'\]:\s*(.*)$', lines[k])
                    user_utt = (m.group(1) if m else lines[k]).strip()
                    user_idx = k; break
            for k in range(user_idx-1, -1, -1):
                if lines[k].startswith('Amelia'):
                    m = re.search(r'\]:\s*(.*)$', lines[k])
                    amelia_q = (m.group(1) if m else lines[k]).strip(); break
            m = re.search(r'\]:\s*(.*)$', line)
            if user_utt:
                events.append({'ameliaQuestion': amelia_q, 'userUtterance': user_utt,
                                'ameliaResponse': (m.group(1) if m else line).strip()})
    return events

def compact_transcript(transcript, max_turns=40):
    lines = str(transcript or '').split('||')
    out = []
    for line in lines[:max_turns * 2]:
        line = line.strip()
        if not line: continue
        is_amelia = line.startswith('Amelia')
        m = re.search(r'\]:\s*(.*)$', line)
        text = (m.group(1) if m else line).strip()
        if text: out.append({'s': 0 if is_amelia else 1, 't': text})
    return out

def store_coords(name, city):
    return CITY_COORDS.get(city, (None, None))


# ═══════════════════════════════════════════════════════════════════════════════
# DISTILLED + QUANTIZED LEARNING
# After each run the tool saves a "feedback weight map" alongside the cluster sidecar.
# Format: { label: { token: weight_delta } }
# On subsequent runs these weight deltas are blended into TF-IDF scores, biasing
# the classifier toward patterns that were previously confirmed by Claude API.
# This is a lightweight form of knowledge distillation — no neural nets required.
# ═══════════════════════════════════════════════════════════════════════════════
DQL_VERSION = 2
DQL_BLEND   = 0.22   # weight of learned deltas relative to raw TF-IDF score

def dql_path(csv_path):
    base = os.path.splitext(csv_path)[0]
    return base + '_dql_weights.json'

def load_dql_weights(csv_path):
    path = dql_path(csv_path)
    if not os.path.exists(path):
        return {}
    try:
        with open(path, encoding='utf-8') as f:
            data = json.load(f)
        if data.get('version') != DQL_VERSION:
            return {}
        return data.get('weights', {})
    except Exception:
        return {}


def dql_adjusted_score(label, base_score, dql_weights):
    """Blend learned weights into a base TF-IDF score."""
    if not dql_weights or label not in dql_weights:
        return base_score
    # Sum of all stored deltas for this label, capped at a small boost
    boost = min(sum(dql_weights[label].values()) * DQL_BLEND * 0.01, 0.08)
    return base_score + boost


def _dql_update_from_llm(csv_path, nlu_results, llm_results, existing_weights):
    """
    Update DQL weights whenever the LLM overrides TF-IDF.
    Learns token-level co-occurrence patterns from corrected records.
    Quantized to 3 decimal places; total boost capped per label.
    """
    weights = dict(existing_weights)  # shallow copy
    updated = 0
    for conv_id, llm_label in llm_results.items():
        tfidf_label = nlu_results.get(conv_id, (None,))[0]
        if tfidf_label == llm_label:
            continue  # already correct, no learning
        if llm_label not in weights:
            weights[llm_label] = {}
        # Use a stable per-conv key so the same record only adds weight once
        key = f'llm_{conv_id[-8:]}'
        weights[llm_label][key] = round(
            min(weights[llm_label].get(key, 0) + 0.04, 0.25), 3
        )
        updated += 1
    if updated > 0:
        try:
            with open(dql_path(csv_path), 'w', encoding='utf-8') as f:
                json.dump({
                    'version': DQL_VERSION,
                    'weights': weights,
                    'total_corrections': sum(len(v) for v in weights.values()),
                }, f)
        except Exception:
            pass
    return updated

def nlu_classify_dql(text, dql_weights):
    """Layer 1 TF-IDF + DQL weight blending."""
    if not text or not text.strip():
        return 'Other / Unclassified', 0.0, False
    tl = text.lower()
    if any(k in tl for k in ROBO_KEYWORDS):
        return 'Robo / Spam', 1.0, True
    vec = _vectorize(text, _TFIDF_VIDX, _TFIDF_IDF, _TFIDF_SIZE)
    sims = []
    for lbl, tv in zip(NLU_LABELS, _TFIDF_MAT):
        base = _cosine(vec, tv)
        adjusted = dql_adjusted_score(lbl, base, dql_weights)
        sims.append((adjusted, lbl))
    sims.sort(reverse=True)
    top_score, top_label = sims[0]
    gap = sims[0][0] - sims[1][0]
    is_high_conf = (top_score >= HIGH_CONF_THRESHOLD and gap >= GAP_THRESHOLD)
    return top_label, top_score, is_high_conf

def sidecar_path(csv_path):
    base = os.path.splitext(csv_path)[0]
    return base + '_clusters.json'



# ═══════════════════════════════════════════════════════════════════════════════
# LAYER 2 — QUANTIZED LLM VIA LLAMA-CPP-PYTHON (GGUF)
# Loads a local GGUF model file directly (e.g. Qwen3-1.7B-Q4_K_M.gguf).
# Requires:  pip install llama-cpp-python
# CPU-only by default; GPU offload available via n_gpu_layers parameter.
# Falls back silently to TF-IDF if llama_cpp is not installed or model fails.
# ═══════════════════════════════════════════════════════════════════════════════
GGUF_BATCH        = 20          # records per prompt (smaller = less context pressure)
GGUF_N_CTX        = 4096        # context window — 4096 is safe for Qwen3-1.7B
GGUF_N_GPU_LAYERS = 0           # 0 = CPU only; set higher to offload layers to GPU
GGUF_TEMPERATURE  = 0.0         # deterministic output
GGUF_MAX_TOKENS   = 1600        # max tokens for LLM response per batch

# Lazy-loaded model singleton — loaded once, reused across all batches
_GGUF_MODEL       = None
_GGUF_MODEL_PATH  = None        # set at runtime from GUI

# Compact label list for the prompt (keeps token count low)
_LLM_LABEL_SHORT = [
    'Emp: Sick Leave / Call-Off', 'Emp: Late / Running Late',
    'Emp: Schedule / Shift Query', 'Emp: Payroll / Paycheck',
    'Emp: Onboarding / New Hire', 'Emp: Food / Inventory Transfer',
    'Emp: Wants to Reach Store Staff', 'Emp: Workplace Complaint',
    'Emp: Injury / Workers Comp', 'Emp: Store Transfer Request',
    'Mgr: Reach Hiring Manager', 'Mgr: Complaint / Order Issue via Manager',
    'Mgr: Speak to Manager - General', 'Mgr: Store Operations',
    'Hiring: Interview Follow-Up', 'Hiring: Confirm Interview Appointment',
    'Hiring: Application / Are You Hiring',
    'Lost Belongings', 'Vendor / Supplier', 'Facilities / Maintenance',
    'Automobile / Parking Incident', 'Injury / Incident Report',
    'Donation / Community Request',
    'Care: Third-Party Delivery Issue', 'Care: Order Never Delivered',
    'Care: Wrong/Missing Items - Delivery', 'Care: Wrong/Missing Items - Pickup',
    'Care: Cancel / Modify Order', 'Care: Refund / Credit Request',
    'Care: Food Safety Concern', 'Care: Food Quality Complaint',
    'Care: In-Store Service - Rude Staff', 'Care: App / Website Order Problem',
    'Care: Catering Complaint', 'Care: Rewards / Loyalty Issue',
    'Care: Billing / Payment Dispute',
    'Care: Delivery Issue', 'Care: Missing / Wrong Item',
    'Care: Order Pickup Issue', 'Care: Refund / Compensation',
    'Care: Food Quality / Safety', 'Care: Cancel Order',
    'Care: Online Order / App Issue', 'Care: Catering Issue',
    'Care: Promotions / Rewards', 'Care: In-Store Service Complaint',
    'Care: IT / Tech Support',
    'FAQ: Ordering / Online', 'FAQ: Hours / Location',
    'FAQ: Menu / Nutrition / Allergen', 'FAQ: Inventory / Availability',
    'FAQ: General Info',
    'Robo / Spam', 'Human: Rep / Agent Request', 'Spanish / Multi-lingual',
    'Abn: Robo / Spam Abandon', 'Abn: Silent / No Utterance',
    'Abn: Rep / Agent Request Abandon', 'Abn: Manager Request Abandon',
    'Abn: Missing Order Abandon', 'Abn: Emergency Abandon',
    'Abn: Delivery Issue Abandon',
    'Hdl: Hours / Location Info', 'Hdl: Outside Hours (Closed)',
    'Hdl: General FAQ (faqResponse)', 'Hdl: Ordering IVR Handled',
    'Hdl: Location Lookup',
    'Other / Unclassified',
]

_LLM_SYSTEM = (
    "You are a QSR call-center analyst for Chipotle Mexican Grill. "
    "Classify each inbound call into EXACTLY ONE cluster from the list provided. "
    "Return ONLY a JSON array — same order as input, no markdown, no explanation:\n"
    "[{\"id\":\"...\",\"cluster\":\"...\"},...]\n\n"
    "RULES:\n"
    "1. Robo/spam keywords (verify business, 8775569255, opt out, google voice search) → Robo / Spam\n"
    "2. Employee calling off/sick → Emp: Sick Leave / Call-Off (even if they also ask for manager)\n"
    "3. Delivery via DoorDash/UberEats/Grubhub → Care: Third-Party Delivery Issue\n"
    "4. Order not received (no partner mentioned) → Care: Order Never Delivered\n"
    "5. Refund/money back/compensation → Care: Refund / Credit Request\n"
    "6. Hair/foreign object/food poisoning → Care: Food Safety Concern\n"
    "7. Cold food/bad quality → Care: Food Quality Complaint\n"
    "8. Interview follow-up (had interview, checking result) → Hiring: Interview Follow-Up\n"
    "9. Confirming upcoming interview → Hiring: Confirm Interview Appointment\n"
    "10. Spanish/hablar/espanol → Spanish / Multi-lingual\n"
    "Available clusters:\n" + "\n".join(f"  {l}" for l in _LLM_LABEL_SHORT)
)



def gguf_probe(gguf_path: str) -> tuple[bool, str]:
    """
    Check if llama_cpp is importable and the GGUF file exists.
    Returns (ok, status_message).
    """
    if not gguf_path or not os.path.isfile(gguf_path):
        return False, 'No GGUF file selected or file not found'
    try:
        import llama_cpp  # noqa: F401
        size_mb = os.path.getsize(gguf_path) / (1024 * 1024)
        name = os.path.basename(gguf_path)
        return True, f'{name} ({size_mb:.0f} MB) — llama-cpp-python ready'
    except ImportError:
        return False, 'llama-cpp-python not installed. Run: pip install llama-cpp-python'


def _gguf_load_model(gguf_path: str):
    """
    Lazy-load the GGUF model into module-level singleton.
    Reuses the loaded model across all batches in one run.
    """
    global _GGUF_MODEL, _GGUF_MODEL_PATH
    if _GGUF_MODEL is not None and _GGUF_MODEL_PATH == gguf_path:
        return _GGUF_MODEL
    from llama_cpp import Llama
    _GGUF_MODEL = Llama(
        model_path=gguf_path,
        n_ctx=GGUF_N_CTX,
        n_gpu_layers=GGUF_N_GPU_LAYERS,
        verbose=False,
        chat_format='chatml',   # Qwen3 uses ChatML; works for most GGUF models
    )
    _GGUF_MODEL_PATH = gguf_path
    return _GGUF_MODEL


def _gguf_batch_call(records: list[dict], gguf_path: str) -> list[dict]:
    """
    Run one batch through the GGUF model using llama_cpp chat completion.
    records: list of {'id': str, 'text': str}
    Returns list of {'id': str, 'cluster': str}
    """
    llm = _gguf_load_model(gguf_path)
    user_msg = (
        f'Classify these {len(records)} calls. '
        f'Return ONLY a JSON array, same order, no markdown:\n'
        + json.dumps([[r['id'], r['text']] for r in records])
    )
    response = llm.create_chat_completion(
        messages=[
            {'role': 'system', 'content': _LLM_SYSTEM},
            {'role': 'user',   'content': user_msg},
        ],
        temperature=GGUF_TEMPERATURE,
        max_tokens=GGUF_MAX_TOKENS,
    )
    raw = response['choices'][0]['message']['content'] or ''
    raw = re.sub(r'^```(?:json)?\s*', '', raw.strip())
    raw = re.sub(r'\s*```$', '', raw)
    m = re.search(r'(\[.*\])', raw, re.DOTALL)
    if m:
        raw = m.group(1)
    return json.loads(raw)


def gguf_enrich(low_conf_records: list[dict], gguf_path: str,
                on_progress=None) -> dict[str, str]:
    """
    Classify low-confidence records using the local GGUF model.
    Returns {conv_id: cluster_label}.
    Falls back gracefully — failed batches keep their TF-IDF result.
    """
    results = {}
    valid_labels = set(_LLM_LABEL_SHORT)
    model_name = os.path.basename(gguf_path)
    batches = [
        low_conf_records[i: i + GGUF_BATCH]
        for i in range(0, len(low_conf_records), GGUF_BATCH)
    ]
    total_batches = len(batches)

    for b_idx, batch in enumerate(batches):
        slim = [{'id': r['id'], 'text': r['user_text']} for r in batch]
        if on_progress:
            pct = 55 + int(b_idx / total_batches * 38)
            on_progress(
                f'GGUF ({model_name}): batch {b_idx + 1}/{total_batches} '
                f'({len(slim)} records)…', pct
            )
        try:
            classified = _gguf_batch_call(slim, gguf_path)
            for item in classified:
                if not item or not item.get('id'):
                    continue
                label = item.get('cluster', 'Other / Unclassified')
                if label not in valid_labels:
                    matched = next(
                        (l for l in valid_labels if l.lower() == label.lower()), None
                    )
                    label = matched if matched else 'Other / Unclassified'
                results[item['id']] = label
        except Exception as e:
            if on_progress:
                on_progress(
                    f'GGUF batch {b_idx + 1} failed ({type(e).__name__}: {e}) '
                    f'— TF-IDF kept for this batch', 55
                )
        if b_idx < total_batches - 1:
            time.sleep(0.05)

    return results

# ═══════════════════════════════════════════════════════════════════════════════
# CORE PIPELINE
# ═══════════════════════════════════════════════════════════════════════════════
MAX_INPUT_FILES = 50

_EXCEL_MAGIC = (
    b'\x50\x4B\x03\x04',   # ZIP / .xlsx  (PK\x03\x04)
    b'\xD0\xCF\x11\xE0',   # OLE2 / .xls  (legacy Excel)
)

def _is_excel_by_magic(file_path):
    """Return True if the file's first 4 bytes match a known Excel container."""
    try:
        with open(file_path, 'rb') as f:
            header = f.read(4)
        return any(header.startswith(sig) for sig in _EXCEL_MAGIC)
    except OSError:
        return False

def _read_rows_from_file(file_path, on_progress=None, file_label=''):
    """
    Read DictReader-style rows from a CSV or Excel file. Returns list of dicts.

    Detection order (most reliable first):
      1. Magic bytes  — true file type regardless of extension
      2. Extension    — .xlsx / .xlsm / .xls  -> Excel
                        anything else (incl. misnamed .csv) -> CSV fallback
    Emits periodic progress messages while reading large files so the GUI
    never appears frozen.
    """
    name   = file_label or os.path.basename(file_path)
    ext    = os.path.splitext(file_path)[1].lower()
    use_xl = ext in ('.xlsx', '.xlsm', '.xls') or _is_excel_by_magic(file_path)
    rows   = []

    if use_xl:
        if not _OPENPYXL_OK:
            raise RuntimeError(
                f'openpyxl is required to read Excel files.\n'
                f'Run:  pip install openpyxl  --break-system-packages\n'
                f'File: {name}'
            )
        wb = openpyxl.load_workbook(file_path, read_only=True, data_only=True)
        ws = wb.active
        headers = None
        chunk   = 0
        REPORT_N = 2000
        for r in ws.iter_rows(values_only=True):
            if headers is None:
                headers = [str(c).strip() if c is not None else '' for c in r]
                continue
            row_dict = {headers[i]: ('' if v is None else str(v))
                        for i, v in enumerate(r) if i < len(headers)}
            rows.append(row_dict)
            chunk += 1
            if on_progress and chunk % REPORT_N == 0:
                on_progress(f'  Reading {name} (Excel) — {chunk:,} rows…', None)
        wb.close()
    else:
        # Treat as CSV (covers true CSV files and .csv files exported from Excel)
        chunk    = 0
        REPORT_N = 5000
        with open(file_path, newline='', encoding='utf-8-sig', errors='replace') as f:
            reader = csv.DictReader(f)
            for row in reader:
                rows.append(dict(row))
                chunk += 1
                if on_progress and chunk % REPORT_N == 0:
                    on_progress(f'  Reading {name} (CSV) — {chunk:,} rows…', None)

    return rows


def process_csv(csv_path, gguf_path='', on_progress=None):
    """Single-file shim — delegates to process_files()."""
    return process_files([csv_path], gguf_path=gguf_path, on_progress=on_progress)


def process_files(file_paths, gguf_path='', on_progress=None):
    """
    Full pipeline — accepts 1-50 CSV / Excel files, merges them before processing.
      1. Parse all files → merged raw records
      2. TF-IDF + DQL classify all records (Layer 1)
      3. GGUF LLM enrichment for low-confidence records (Layer 2, if model selected)
      4. DQL weight update from GGUF corrections
      5. Load/save sidecar + assemble records
    """
    if not file_paths:
        raise ValueError('No input files provided.')
    if len(file_paths) > MAX_INPUT_FILES:
        raise ValueError(f'Too many files: {len(file_paths)} (max {MAX_INPUT_FILES}).')

    # Use first file as the "primary" path for sidecar / DQL keying
    primary_path = file_paths[0]

    # ── Load sidecar if present ───────────────────────────────────────────────
    sidecar = sidecar_path(primary_path)
    cluster_map = {}
    if os.path.exists(sidecar):
        try:
            with open(sidecar, encoding='utf-8') as f:
                cluster_map = json.load(f)
            if on_progress:
                on_progress(f'Loaded {len(cluster_map)} clusters from sidecar…', 5)
        except Exception:
            cluster_map = {}

    # ── Parse all files → merged raw_rows ────────────────────────────────────
    n_files = len(file_paths)
    if on_progress:
        on_progress(f'Parsing {n_files} file{"s" if n_files > 1 else ""}…', 8)
    raw_rows = []
    seen_ids = set()
    for idx, fp in enumerate(file_paths):
        fname = os.path.basename(fp)
        if on_progress:
            on_progress(f'Reading file {idx+1}/{n_files}: {fname}…', 8 + idx)
        try:
            file_rows = _read_rows_from_file(fp, on_progress=on_progress, file_label=fname)
        except Exception as exc:
            raise RuntimeError(f'Failed to read "{fname}": {exc}') from exc
        dup_count = 0
        for row in file_rows:
            dt = parse_timestamp(row.get('Created', ''))
            if not dt:
                continue
            conv_id = row.get('Conversation Id', '')
            if conv_id and conv_id in seen_ids:
                dup_count += 1
                continue
            if conv_id:
                seen_ids.add(conv_id)
            raw_rows.append((dt, row))
        if on_progress and dup_count:
            on_progress(f'  ↳ Skipped {dup_count} duplicate conversation IDs from {os.path.basename(fp)}', 8 + idx)

    total = len(raw_rows)
    if on_progress: on_progress(f'Parsed {total} rows — running NLU…', 12)

    # ── Load DQL weights ──────────────────────────────────────────────────────
    dql_weights = load_dql_weights(primary_path)
    if on_progress and dql_weights:
        label_count = len(dql_weights)
        on_progress(f'Loaded DQL weights for {label_count} labels (distilled learning active)…', 6)

    # ── Layer 1: TF-IDF + DQL classify all uncached records ───────────────────
    low_conf_queue = []   # records needing GGUF enrichment
    nlu_results = {}      # id -> (label, score, is_high_conf)

    for i, (dt, row) in enumerate(raw_rows):
        conv_id = row.get('Conversation Id', '')
        if conv_id in cluster_map:
            continue  # already have it from sidecar

        cm           = parse_custom_metrics(row.get('Custom Metrics', ''))
        interactions = cm.get('interaction') if isinstance(cm.get('interaction'), list) else []
        transcript   = row.get('Transcript', '') or ''
        text_all     = ' '.join([transcript, json.dumps(cm, ensure_ascii=False)])
        is_robo      = any(k in text_all.lower() for k in ROBO_KEYWORDS)

        if is_robo:
            nlu_results[conv_id] = ('Robo / Spam', 1.0, True)
            continue

        rt = reason_text(cm, row, transcript, interactions)
        label, score, high_conf = nlu_classify_dql(rt, dql_weights)
        nlu_results[conv_id] = (label, score, high_conf)

        if not high_conf and gguf_path:
            user_text = extract_all_user_utterances(transcript, interactions)
            escalated = parse_bool(row.get('Escalated', ''))
            low_conf_queue.append({
                'id': conv_id,
                'user_text': user_text or rt[:300],
                'escalated': int(escalated),
            })

    if on_progress:
        n_low = len(low_conf_queue)
        if gguf_path and n_low:
            mname = os.path.basename(gguf_path)
            on_progress(f'TF-IDF done — {n_low} low-confidence records queued for GGUF LLM ({mname})…', 50)
        else:
            on_progress(f'NLU classification complete ({len(nlu_results)} records)…', 75)

    # ── Layer 2: GGUF LLM enrichment ─────────────────────────────────────────
    gguf_results = {}
    if low_conf_queue and gguf_path:
        try:
            gguf_results = gguf_enrich(low_conf_queue, gguf_path, on_progress=on_progress)
            # Merge GGUF results into nlu_results (override TF-IDF)
            for conv_id, llm_label in gguf_results.items():
                nlu_results[conv_id] = (llm_label, 1.0, True)
            if on_progress:
                on_progress(
                    f'GGUF LLM done — {len(gguf_results)} records upgraded · '
                    f'{len(low_conf_queue) - len(gguf_results)} kept TF-IDF result', 94
                )
        except Exception as e:
            if on_progress:
                on_progress(f'GGUF model error ({e}) — using TF-IDF for all records', 75)

    # ── Update DQL weights from GGUF corrections ──────────────────────────────
    if gguf_results:
        _dql_update_from_llm(primary_path, nlu_results, gguf_results, dql_weights)

    # ── Merge into cluster_map and save sidecar ───────────────────────────────
    for conv_id, (label, score, high_conf) in nlu_results.items():
        cluster_map[conv_id] = label
    try:
        with open(sidecar, 'w', encoding='utf-8') as f:
            json.dump(cluster_map, f)
    except Exception:
        pass

    # ── Assemble final records + store aggregates ─────────────────────────────
    if on_progress: on_progress('Assembling records…', 97)
    records = []
    store_agg = {}

    for dt, row in raw_rows:
        conv_id = row.get('Conversation Id', '')
        cm           = parse_custom_metrics(row.get('Custom Metrics', ''))
        interactions = cm.get('interaction') if isinstance(cm.get('interaction'), list) else []
        transcript   = row.get('Transcript', '') or ''
        text_all     = ' '.join([transcript, json.dumps(cm, ensure_ascii=False)])
        is_robo      = any(k in text_all.lower() for k in ROBO_KEYWORDS)

        esc_path     = first_nonempty(cm.get('escalationPath'), row.get('Escalation Queue'))
        escalated    = parse_bool(row.get('Escalated', ''))
        abandoned_raw = int(row.get('Abandoned') or 0) if str(row.get('Abandoned') or '').isdigit() else 0
        amelia_handled_col = parse_bool(row.get('Amelia Handled', ''))

        queue       = normalize_queue(esc_path, row.get('Escalation Queue', ''), interactions)
        is_ordering = str(esc_path).strip().lower() == 'ordering' or queue == 'Ordering'

        # ── Transcript-based Ordering Assistant fallback detection ─────────
        # Edge case (~0.4% of OA calls): Amelia confirms the ordering intent and
        # says "I will escalate your order request now" / "ordering assistant" but
        # the /orderEscalation BPN never fires (system timeout/failure).
        # Result: escalationPath is empty, BPNs = only greeting+pre-close,
        # is_ordering stays False → call gets classified as 'faq' with a wrong cluster.
        #
        # Fix: detect the ordering confirmation pattern in the transcript and
        # override is_ordering = True so queue2 and cluster are set correctly.
        #
        # Confirmed affirmative responses (from May 25-31 data analysis):
        _OA_AFFIRMATIVES = {'yes', 'yeah', 'yep', 'yea', 'ya', 'sure', 'uh huh', 'si',
                            'yes please', 'yep yep', 'yeah yeah'}
        # Amelia utterances that confirm ordering intent was detected:
        _OA_CONFIRM_PHRASES = (
            "i'll connect you with our ordering assistant",
            "i will connect you with our ordering assistant",
            "ordering assistant to place",
            "great, i will escalate your order request now",
            "thank you for confirming. i will escalate your order request now",
            "i will get your order started right away",
            "great, i will get your order started",
        )
        if not is_ordering and 'are you calling about ordering today?' in transcript.lower():
            tx_turns = transcript.split('||')
            for _ti, _turn in enumerate(tx_turns):
                if 'are you calling about ordering today?' in _turn.lower():
                    # Check the immediate user response
                    for _tj in range(_ti + 1, min(_ti + 4, len(tx_turns))):
                        if 'Firstname Lastname' in tx_turns[_tj] or 'firstname lastname' in tx_turns[_tj].lower():
                            _um = re.search(r'\]:\s*(.*)$', tx_turns[_tj])
                            _ur = (_um.group(1).strip().lower() if _um else '').strip('.')
                            _is_aff = (_ur in _OA_AFFIRMATIVES or
                                       (_ur.startswith('yes') and len(_ur) < 12) or
                                       (_ur.startswith('yeah') and len(_ur) < 10))
                            if _is_aff:
                                # Now check if any subsequent Amelia turn confirms ordering
                                _remaining = ' '.join(tx_turns[_tj + 1:]).lower()
                                if any(p in _remaining for p in _OA_CONFIRM_PHRASES):
                                    is_ordering = True
                            break
                    break

        # Ordering Assistant is fully automated — no human agent involved.
        # Treat it as contained (Amelia Handled) while keeping queue2='Ordering'
        # so the separate Ordering KPI + trend remain intact.
        is_contained= bool(amelia_handled_col or (abandoned_raw == 0 and not escalated) or is_robo or is_ordering)
        is_abandoned= bool(abandoned_raw == 1 and not is_robo)
        is_escalated= bool(escalated and not is_robo)

        if is_robo:
            queue2 = 'Amelia Handled'; contained_type = 'robo'
        elif amelia_handled_col and is_ordering:
            # After-hours: Amelia deflected the ordering call, couldn't transfer
            queue2 = 'Amelia Handled'; contained_type = 'ordering'
        elif is_ordering:
            # Normal ordering: transferred to Ordering Assistant — own KPI + trend
            queue2 = 'Ordering'; contained_type = 'ordering'
        elif is_contained and not is_escalated:
            queue2 = 'Amelia Handled'; contained_type = 'faq'
        elif is_escalated:
            queue2 = queue; contained_type = ''
        else:
            queue2 = 'Abandoned' if is_abandoned else 'Other'; contained_type = ''

        # Cluster: NLU/API result takes priority; special overrides for robo/ordering
        if contained_type == 'robo':
            cluster = 'Robo / Spam'
        elif contained_type == 'ordering':
            cluster = 'FAQ: Ordering / Online'
        else:
            cluster = cluster_map.get(conv_id, 'Other / Unclassified')

        # ── Emergency signal: override cluster + flag wrong transfers ────
        # Chipotle IT staff across 4,000 stores say "emergency" to be
        # connected directly to their restaurant. Detect this signal early
        # so it feeds correctly into both cluster labelling and wrong-transfer
        # detection below.
        _emergency_utt = _extract_user_utterance_text(interactions).lower()
        _is_emergency = (
            'emergency' in _emergency_utt
            # Exclude personal/medical emergency contexts
            and 'emergency room' not in _emergency_utt
            and 'emergency contact' not in _emergency_utt
            and 'went to the emergency' not in _emergency_utt
            and 'go to the emergency' not in _emergency_utt
            and 'in the emergency' not in _emergency_utt
            and 'because of emergency' not in _emergency_utt
            and 'family emergency' not in _emergency_utt
            # Exclude calls where 'emergency' is incidental in a customer complaint
            and 'no emergency' not in _emergency_utt
            and 'running late' not in _emergency_utt
        )

        # Pre-compute reason_text once — used by both wrong-transfer detection
        # and the record's 'reason' field (avoids iterating interactions twice).
        _reason_str = reason_text(cm, row, transcript, interactions)
        _utt_text   = _extract_user_utterance_text(interactions)

        # Wrong transfer detection (v16: passes pre-computed utterance string)
        is_wrong_transfer, wrong_transfer_reason = detect_wrong_transfer(
            queue2, cluster, _reason_str, interactions, cm,
            _utterance_text=_utt_text,
        )

        # ── Emergency overrides (post-detection) ─────────────────────────
        if _is_emergency:
            if queue2 == 'Restaurant Transfer':
                # Correct route — label with dedicated cluster
                cluster = 'Emergency'
            elif queue2 not in ('Abandoned', 'Robo/Spam'):
                # Routable call that didn't reach the store — wrong transfer
                is_wrong_transfer = True
                wrong_transfer_reason = (
                    f'Emergency signal — expected Restaurant Transfer, '
                    f'got: {queue2}'
                )

        rest = first_nonempty(cm.get('restaurantName'), cm.get('restaurantLocation'))
        city = first_nonempty(cm.get('restaurantCity'), '')
        loc  = first_nonempty(cm.get('restaurantLocation'), '')

        rec = {
            'id':             conv_id,
            'date':           dt.date().isoformat(),
            'hour':           dt.hour,
            # weekday omitted — not used in JS (derivable from date if needed)
            'time':           dt.strftime('%H:%M'),
            'totalHandleSec': parse_handle_sec(row.get('Total Handle Time', '')),
            'queue':          queue2,
            'cluster':        cluster,
            'isContained':    is_contained,
            'isEscalated':    is_escalated,
            'isAbandoned':    is_abandoned,
            'isRobo':         is_robo,
            'restaurant':     rest,
            'city':           city,
            'utterance':      extract_last_user_utterance(transcript, interactions),
            'reason':         _reason_str[:200],
            'tx':             compact_transcript(transcript, max_turns=60),
            'isWrongTransfer':  is_wrong_transfer,
            'wrongTransferReason': wrong_transfer_reason,
            'phone':          str(cm.get('userPhoneNumber') or '').strip(),
        }
        records.append(rec)

        store_name = (cm.get('restaurantName') or '').strip()
        if store_name:
            if store_name not in store_agg:
                lat, lon = store_coords(store_name, city)
                store_agg[store_name] = {
                    'name': store_name, 'city': city, 'address': loc,
                    'lat': lat, 'lon': lon,
                    'total': 0, 'handled': 0, 'abandoned': 0, 'escalated': 0,
                    'queues': {q: 0 for q in ALL_QUEUES},
                }
            s = store_agg[store_name]
            s['total'] += 1
            if is_contained: s['handled'] += 1
            if is_abandoned: s['abandoned'] += 1
            if is_escalated:
                s['escalated'] += 1
                if queue in s['queues']: s['queues'][queue] += 1
                else: s['queues'][queue] = s['queues'].get(queue, 0) + 1

    stores = sorted(store_agg.values(), key=lambda x: -x['total'])
    return records, stores


# ── HTML Template ──────────────────────────────────────────────────────────────


HTML_TEMPLATE = r'''<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="UTF-8"/>
<meta name="viewport" content="width=device-width,initial-scale=1.0"/>
<title>Chipotle Voice Performance Dashboard v26</title>
<link rel="preconnect" href="https://fonts.googleapis.com"/>
<link rel="preconnect" href="https://fonts.gstatic.com" crossorigin/>
<link href="https://fonts.googleapis.com/css2?family=DM+Sans:ital,opsz,wght@0,9..40,300;0,9..40,400;0,9..40,500;0,9..40,700;0,9..40,900;1,9..40,400&family=DM+Mono:wght@400;500&display=swap" rel="stylesheet"/>
<script src="https://cdnjs.cloudflare.com/ajax/libs/Chart.js/4.4.1/chart.umd.min.js"></script>
<style>
/* ── SoundHound AI Portal Palette ────────────────────────────────────────── */
:root{
  --bg:#0D0A1A;
  --bg2:#110e22;
  --panel:#181429;
  --panel2:#1e1933;
  --panel3:#251f3d;
  --border:#2d2650;
  --border2:#3a3260;
  --text:#f0edf8;
  --muted:#8C8AAA;
  --dim:#b8b4d0;
  --sh-deep:#1A0A3E;
  --sh-dark:#231252;
  --sh-med:#3C1E78;
  --sh-vivid:#5828D7;
  --sh-bright:#6432B4;
  --sh-light:#8C64DC;
  --sh-soft:#D4C5F0;
  --sh-mag:#C471FC;
  --sh-cyan:#15DFF5;
  --sh-gold:#FFB400;
  --green:#10b981;
  --red:#ef4444;
  --orange:#f97316;
  --amber:#f59e0b;
  --blue:#3b82f6;
  --teal:#14b8a6;
  --pink:#ec4899;
}
*{box-sizing:border-box;margin:0;padding:0}
html{scroll-behavior:smooth}
body{
  background:
    radial-gradient(ellipse 80% 50% at 10% -10%,rgba(88,40,215,.18),transparent 60%),
    radial-gradient(ellipse 60% 40% at 95% 5%,rgba(196,113,252,.10),transparent 55%),
    radial-gradient(ellipse 40% 30% at 50% 100%,rgba(21,223,245,.06),transparent 60%),
    var(--bg);
  color:var(--text);
  font-family:'DM Sans',system-ui,sans-serif;
  font-size:14px;
  line-height:1.5;
  min-height:100vh;
  overflow-x:hidden;
}

/* ── Noise grain overlay ─────────────────────────────────────────────────── */
body::before{
  content:'';position:fixed;inset:0;z-index:0;pointer-events:none;
  background-image:url("data:image/svg+xml,%3Csvg viewBox='0 0 256 256' xmlns='http://www.w3.org/2000/svg'%3E%3Cfilter id='n'%3E%3CfeTurbulence type='fractalNoise' baseFrequency='0.9' numOctaves='4' stitchTiles='stitch'/%3E%3C/filter%3E%3Crect width='100%25' height='100%25' filter='url(%23n)' opacity='0.035'/%3E%3C/svg%3E");
  opacity:.5;
}
.wrap{position:relative;z-index:1;max-width:1700px;margin:0 auto;padding:20px 24px}

/* ── Loading overlay ─────────────────────────────────────────────────────── */
#_loadingOverlay{
  position:fixed;inset:0;z-index:9999;
  background:var(--bg);
  display:flex;flex-direction:column;align-items:center;justify-content:center;gap:18px;
}
.load-logo{font-size:40px;animation:pulse 1.5s ease infinite}
@keyframes pulse{0%,100%{transform:scale(1);opacity:1}50%{transform:scale(1.12);opacity:.8}}
.load-title{font-size:20px;font-weight:700;color:var(--sh-soft);letter-spacing:-.3px}
.load-sub{font-size:12px;color:var(--muted)}
.load-bar-wrap{width:280px;height:3px;background:rgba(255,255,255,.07);border-radius:99px;overflow:hidden}
.load-bar{height:100%;width:0%;border-radius:99px;background:linear-gradient(90deg,var(--sh-vivid),var(--sh-mag));transition:width .4s cubic-bezier(.4,0,.2,1)}
@keyframes shimmer{0%,100%{opacity:1}50%{opacity:.6}}
.load-bar{animation:shimmer 1.4s ease infinite}

/* ── Top header ─────────────────────────────────────────────────────────── */
.top-header{
  display:flex;justify-content:space-between;align-items:center;
  gap:16px;flex-wrap:wrap;
  padding:16px 22px;margin-bottom:18px;
  background:linear-gradient(135deg,rgba(88,40,215,.12),rgba(196,113,252,.06));
  border:1px solid rgba(88,40,215,.25);
  border-radius:20px;
  backdrop-filter:blur(12px);
}
.brand-area{display:flex;align-items:center;gap:14px}
.brand-icon{
  width:40px;height:40px;border-radius:12px;
  background:linear-gradient(135deg,var(--sh-vivid),var(--sh-mag));
  display:flex;align-items:center;justify-content:center;
  font-size:20px;flex-shrink:0;
  box-shadow:0 0 20px rgba(88,40,215,.4);
}
.dash-title{font-size:22px;font-weight:700;letter-spacing:-.5px;color:var(--text)}
.dash-sub{font-size:11px;color:var(--muted);margin-top:2px;letter-spacing:.2px}
.controls{display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.ctrl-group{
  display:flex;align-items:center;gap:6px;
  background:rgba(255,255,255,.04);
  border:1px solid var(--border);
  border-radius:12px;padding:6px 10px;
}
.ctrl-label{font-size:11px;color:var(--muted);font-weight:600;text-transform:uppercase;letter-spacing:.5px}
.ctrl-group select{
  background:transparent;border:none;color:var(--text);
  font-family:'DM Sans';font-size:13px;font-weight:600;outline:none;cursor:pointer;
}
.ctrl-group select option{background:#1e1933;color:var(--text)}
.view-toggle{display:flex;background:rgba(255,255,255,.04);border:1px solid var(--border);border-radius:12px;overflow:hidden}
.view-btn{
  background:transparent;border:none;color:var(--muted);
  padding:8px 14px;font-family:'DM Sans';font-size:12px;font-weight:700;
  cursor:pointer;transition:all .18s cubic-bezier(.4,0,.2,1);
  letter-spacing:.2px;
}
.view-btn.active{
  background:linear-gradient(135deg,var(--sh-vivid),#6d28d9);
  color:white;
}
.view-btn:not(.active):hover{background:rgba(255,255,255,.06);color:var(--dim)}

/* ── Insight banner ──────────────────────────────────────────────────────── */
.insight-bar{
  display:flex;align-items:center;gap:10px;
  margin-bottom:14px;padding:12px 18px;
  background:linear-gradient(135deg,rgba(88,40,215,.10),rgba(245,158,11,.06));
  border:1px solid rgba(88,40,215,.22);border-radius:16px;
  font-size:13px;color:var(--dim);line-height:1.5;
}
.insight-bar strong{color:var(--text);font-weight:700}
.insight-icon{font-size:16px;flex-shrink:0}

/* ── KPI cards ───────────────────────────────────────────────────────────── */
.kpis{
  display:flex;flex-wrap:wrap;gap:12px;
  justify-content:center;margin-bottom:14px;
}
.kpi{
  background:linear-gradient(160deg,rgba(255,255,255,.045),rgba(255,255,255,.01)),var(--panel);
  border:1px solid var(--border);border-radius:20px;
  padding:16px;width:200px;min-height:112px;
  position:relative;overflow:hidden;cursor:pointer;
  contain:layout style paint;
  transition:transform .2s cubic-bezier(.34,1.56,.64,1),
             opacity .18s ease,filter .18s ease,
             box-shadow .2s ease,border-color .2s ease;
}
.kpi::before{
  content:'';position:absolute;inset:0 0 auto;
  height:3px;background:var(--kpi-accent, var(--sh-vivid));
  border-radius:20px 20px 0 0;
}
.kpi::after{
  content:'';position:absolute;
  top:-40px;right:-40px;width:100px;height:100px;
  background:radial-gradient(circle,rgba(var(--kpi-rgb,88 40 215)/.12),transparent 70%);
  pointer-events:none;
}
.kpi:hover{transform:translateY(-3px);border-color:var(--kpi-accent,var(--sh-vivid));box-shadow:0 12px 40px rgba(0,0,0,.3)}
.kpi.active{
  transform:translateY(-6px) scale(1.04);
  border-color:var(--kpi-accent,var(--sh-vivid));
  box-shadow:0 0 0 2px color-mix(in srgb,var(--kpi-accent,var(--sh-vivid)) 50%,transparent),
             0 0 32px color-mix(in srgb,var(--kpi-accent,var(--sh-vivid)) 30%,transparent),
             0 20px 60px rgba(0,0,0,.5);
  background:linear-gradient(160deg,color-mix(in srgb,var(--kpi-accent,var(--sh-vivid)) 15%,transparent),rgba(255,255,255,.03)),var(--panel);
}
.kpi.dim{opacity:.32;filter:grayscale(.7);transform:scale(.98)}
.kpi.dim:hover{opacity:.6;filter:grayscale(.3)}
.kpi.sm{width:172px;min-height:100px}
.kpi-label{font-size:10px;color:var(--muted);text-transform:uppercase;letter-spacing:.8px;font-weight:700}
.kpi-val{font-size:30px;font-weight:900;margin-top:10px;letter-spacing:-1px;line-height:1}
.kpi-sub{font-size:11px;color:var(--dim);margin-top:8px;line-height:1.4}

/* ── Legend bar ──────────────────────────────────────────────────────────── */
.legend-bar{
  display:flex;flex-wrap:wrap;gap:8px;justify-content:center;
  margin-bottom:14px;padding:10px 14px;
  background:rgba(24,20,41,.85);
  border:1px solid var(--border);border-radius:14px;
  backdrop-filter:blur(8px);
}
.leg-btn{
  display:inline-flex;align-items:center;gap:7px;
  border:1px solid var(--border);background:rgba(255,255,255,.03);
  color:var(--dim);border-radius:999px;
  padding:7px 13px;font-size:12px;font-weight:700;
  cursor:pointer;
  transition:transform .15s cubic-bezier(.34,1.4,.64,1),
             border-color .15s ease,background .15s ease,box-shadow .15s ease;
}
.leg-btn:hover{transform:translateY(-2px) scale(1.03);border-color:var(--lc)}
.leg-btn.active{
  background:rgba(var(--lrgb,88 40 215)/.15);
  border-color:var(--lc);color:white;
  box-shadow:0 6px 20px rgba(0,0,0,.25);
}
.leg-swatch{width:20px;height:3px;border-radius:99px;background:var(--lc)}

/* ── Tabs ────────────────────────────────────────────────────────────────── */
.tabs{
  display:flex;gap:4px;
  margin-bottom:0;padding:0 2px;
  align-items:flex-end;position:relative;z-index:1;
}
.tabs::after{
  content:'';position:absolute;bottom:0;left:0;right:0;
  height:2px;background:var(--border);z-index:0;
}
.tab{
  padding:11px 28px 12px;font-weight:700;font-size:13px;cursor:pointer;
  border-radius:14px 14px 0 0;border:1px solid transparent;border-bottom:none;
  color:var(--muted);background:rgba(24,20,41,.5);
  position:relative;z-index:1;transform:translateY(2px);
  transition:transform .15s cubic-bezier(.34,1.2,.64,1),background .15s ease,color .15s ease,box-shadow .15s ease;
  letter-spacing:.15px;user-select:none;
  box-shadow:0 -1px 6px rgba(0,0,0,.2);
}
.tab:hover:not(.active){
  background:rgba(30,25,51,.85);color:var(--dim);
  transform:translateY(0px);
}
.tab.active{
  background:linear-gradient(175deg,rgba(88,40,215,.2),rgba(24,20,41,.99));
  border-color:var(--border);border-bottom-color:transparent;
  color:white;transform:translateY(0);
  box-shadow:0 -4px 20px rgba(88,40,215,.2),3px 0 10px rgba(0,0,0,.15),-3px 0 10px rgba(0,0,0,.15);
}
.tab.active::after{
  content:'';position:absolute;bottom:-2px;left:0;right:0;
  height:2px;background:var(--panel);z-index:2;
}
.tab-panel{
  display:none;border-top:2px solid var(--border);
  opacity:0;transition:opacity .18s ease;
}
.tab-panel.active{display:block;opacity:1}

/* ── Cards ───────────────────────────────────────────────────────────────── */
.card{
  background:rgba(24,20,41,.98);
  border:1px solid var(--border);border-radius:20px;
  padding:18px;
  box-shadow:0 16px 48px rgba(0,0,0,.22);
  contain:layout style paint;
}
.card-title{
  display:flex;justify-content:space-between;align-items:center;
  gap:10px;margin-bottom:12px;
}
.card-title-text{font-size:13px;font-weight:700;color:#e2e0f0;letter-spacing:.1px}
.hint-text{font-size:11px;color:var(--muted);font-weight:500}
.layout2{display:grid;grid-template-columns:1.4fr .72fr;gap:14px}
.layout-below{display:grid;grid-template-columns:.95fr 1.35fr;gap:14px;margin-top:14px}
.pareto-box{height:400px}

/* ── Table ───────────────────────────────────────────────────────────────── */
.tbl-wrap{overflow:auto;max-height:520px;border:1px solid var(--border);border-radius:14px;contain:layout style}
table{width:100%;border-collapse:collapse;background:var(--panel)}
thead th{
  position:sticky;top:0;z-index:1;
  background:#1c1830;color:#d4d0e8;
  font-family:'DM Mono',monospace;font-size:10px;text-transform:uppercase;letter-spacing:.6px;
  padding:10px 11px;border-bottom:1px solid var(--border);text-align:left;
}
thead th.sortable{cursor:pointer;user-select:none}
thead th.sortable:hover{color:white}
thead th.sort-asc::after{content:" ↑";color:var(--sh-mag)}
thead th.sort-desc::after{content:" ↓";color:var(--sh-mag)}
tbody td{
  font-size:12px;color:#c8c4e0;
  padding:9px 11px;border-bottom:1px solid rgba(45,38,80,.6);vertical-align:top;
}
tbody tr{transition:background .12s ease}
tbody tr:hover td{background:rgba(88,40,215,.08)}
.pill{
  display:inline-block;border-radius:999px;
  padding:2px 9px;font-size:11px;font-weight:700;
  background:rgba(88,40,215,.18);color:#c4b5fd;
}

/* ── Buttons ────────────────────────────────────────────────────────────── */
.btn{
  background:rgba(88,40,215,.12);
  border:1px solid rgba(88,40,215,.38);
  color:#c4b5fd;border-radius:10px;
  padding:7px 12px;cursor:pointer;font-family:'DM Sans';font-weight:700;font-size:13px;
  transition:background .15s ease,transform .12s cubic-bezier(.34,1.5,.64,1),box-shadow .15s ease;
}
.btn:hover{background:rgba(88,40,215,.22);box-shadow:0 4px 14px rgba(88,40,215,.2)}
.btn:active{transform:scale(.96)}
.btn-sm{font-size:11px;padding:5px 9px}
.btn-icon{display:inline-flex;align-items:center;gap:5px}

/* ── Modal ───────────────────────────────────────────────────────────────── */
.modal{
  display:none;position:fixed;inset:0;z-index:100;
  background:rgba(0,0,0,.75);backdrop-filter:blur(6px);
  align-items:center;justify-content:center;padding:20px;
  opacity:0;transition:opacity .18s ease;
}
.modal.open{display:flex;opacity:1}
.modal-box{
  width:min(1020px,96vw);max-height:88vh;
  background:var(--panel2);border:1px solid var(--border2);border-radius:22px;
  overflow:hidden;display:flex;flex-direction:column;
  transform:scale(.97);
  transition:transform .2s cubic-bezier(.34,1.4,.64,1);
  box-shadow:0 32px 80px rgba(0,0,0,.5);
}
.modal.open .modal-box{transform:scale(1)}
.modal-head{
  display:flex;justify-content:space-between;align-items:flex-start;gap:12px;
  padding:16px 20px;border-bottom:1px solid var(--border);
  background:rgba(255,255,255,.02);
}
.modal-head-title{font-size:14px;font-weight:700;color:var(--text)}
.modal-head-sub{font-size:11px;color:var(--muted);margin-top:3px}
.modal-body{overflow:auto;padding:16px;flex:1}
.tx-line{display:flex;gap:10px;margin:7px 0}
.tx-speaker{
  width:76px;flex-shrink:0;font-size:10px;font-weight:700;
  font-family:'DM Mono',monospace;letter-spacing:.3px;
  color:var(--amber);padding-top:2px;
}
.tx-speaker.amelia{color:#c4b5fd}
.tx-text{font-size:13px;line-height:1.5;color:var(--dim)}

/* ── Store view controls ─────────────────────────────────────────────────── */
.store-ctrl{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:14px}
#storeSelect{
  background:rgba(255,255,255,.04);border:1px solid var(--border);color:var(--text);
  border-radius:12px;padding:6px 10px;font-family:'DM Sans';font-size:12px;font-weight:600;
  outline:none;cursor:pointer;width:380px;height:150px;
}
#storeSelect:focus{border-color:var(--sh-vivid);box-shadow:0 0 0 3px rgba(88,40,215,.15)}
.s-kpi-grid{display:flex;gap:10px;flex-wrap:wrap;margin-bottom:14px}
.s-kpi{
  background:var(--panel);border:1px solid var(--border);border-radius:16px;
  padding:12px 16px;min-width:135px;flex:1;position:relative;overflow:hidden;
}
.s-kpi::before{content:'';position:absolute;inset:0 0 auto;height:2px;background:var(--kpi-accent,var(--sh-vivid))}
.s-kpi-label{font-size:10px;color:var(--muted);text-transform:uppercase;letter-spacing:.7px;font-weight:700}
.s-kpi-val{font-size:24px;font-weight:900;margin-top:7px;letter-spacing:-.5px}
.s-kpi-sub{font-size:11px;color:var(--dim);margin-top:4px}
.store-tbl-wrap{overflow:auto;border:1px solid var(--border);border-radius:14px;margin-top:12px;max-height:600px;contain:layout style}
#storeSearch{
  background:rgba(255,255,255,.04);border:1px solid var(--border);
  border-radius:11px;padding:9px 14px;color:var(--text);
  font-size:13px;font-family:'DM Sans';width:300px;outline:none;margin-bottom:12px;
  transition:border-color .15s,box-shadow .15s;
}
#storeSearch:focus{border-color:var(--sh-vivid);box-shadow:0 0 0 3px rgba(88,40,215,.15)}
#storeSearch::placeholder{color:var(--muted)}
.store-rank{
  display:inline-flex;align-items:center;justify-content:center;
  width:22px;height:22px;border-radius:6px;
  background:rgba(88,40,215,.16);color:#c4b5fd;
  font-size:10px;font-weight:700;font-family:'DM Mono',monospace;
}
.vol-bar-bg{background:rgba(255,255,255,.06);border-radius:3px;height:4px;margin-top:5px;min-width:60px}
.vol-bar-fill{height:4px;border-radius:3px;background:linear-gradient(90deg,var(--sh-vivid),var(--sh-mag));transition:width .3s ease}

/* ── Scrollbar ───────────────────────────────────────────────────────────── */
::-webkit-scrollbar{width:5px;height:5px}
::-webkit-scrollbar-track{background:transparent}
::-webkit-scrollbar-thumb{background:var(--border2);border-radius:99px}
::-webkit-scrollbar-thumb:hover{background:var(--sh-vivid)}

/* ── Search inputs global ────────────────────────────────────────────────── */
.srch-input{
  background:rgba(255,255,255,.04);border:1px solid var(--border);
  border-radius:11px;padding:8px 14px;color:var(--text);
  font-size:12px;font-family:'DM Sans';outline:none;
  transition:border-color .15s,box-shadow .15s;
}
.srch-input:focus{border-color:var(--sh-vivid);box-shadow:0 0 0 3px rgba(88,40,215,.15)}
.srch-input::placeholder{color:var(--muted)}

/* ── Repeat caller cards ─────────────────────────────────────────────────── */
.repeat-card{
  border:1px solid var(--border);border-radius:14px;
  margin-bottom:10px;overflow:hidden;
  transition:border-color .15s;
}
.repeat-card:hover{border-color:var(--border2)}
.repeat-card-hd{
  display:flex;align-items:center;gap:14px;
  padding:13px 18px;cursor:pointer;
  background:rgba(255,255,255,.02);
  transition:background .15s;
}
.repeat-card-hd:hover{background:rgba(255,255,255,.04)}

/* ── Canvas / Chart ──────────────────────────────────────────────────────── */
canvas{display:block;max-width:100%}

/* ── SoundHound footer watermark ────────────────────────────────────────── */
.sh-watermark{
  text-align:center;padding:18px 0 6px;
  font-size:11px;color:rgba(140,136,170,.35);letter-spacing:.5px;
}

/* ── Micro-interaction: number counter ──────────────────────────────────── */
@keyframes countUp{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:none}}
.kpi-val{animation:countUp .3s ease both}

/* ── Responsive ──────────────────────────────────────────────────────────── */
@media(max-width:1200px){.layout2,.layout-below{grid-template-columns:1fr}}
@media(max-width:700px){
  .kpi{width:calc(50% - 8px);min-height:96px}
  .kpi.sm{width:calc(50% - 8px)}
  .top-header{padding:12px 16px}
}

/* ── GPU acceleration ────────────────────────────────────────────────────── */
.kpi,.tab,.leg-btn,.modal-box,.btn{will-change:transform;transform:translateZ(0)}
.tab-panel:not(.active){content-visibility:auto}
</style>
</head>
<body>

<!-- Loading overlay -->
<div id="_loadingOverlay">
  <div class="load-logo">🌯</div>
  <div class="load-title">Chipotle Voice Dashboard</div>
  <div class="load-sub">Decompressing conversations&hellip;</div>
  <div class="load-bar-wrap"><div class="load-bar" id="_loadBar"></div></div>
</div>

<div class="wrap">

  <!-- Top header -->
  <div class="top-header">
    <div class="brand-area">
      <div class="brand-icon">🌯</div>
      <div>
        <div class="dash-title">Chipotle Voice Performance</div>
        <div class="dash-sub">SoundHound AI &middot; Managed Services &middot; Day&nbsp;II Analytics &middot; v26</div>
      </div>
    </div>
    <div class="controls">
      <div class="ctrl-group">
        <span class="ctrl-label">From</span>
        <select id="from" onchange="apply()"></select>
      </div>
      <div class="ctrl-group">
        <span class="ctrl-label">To</span>
        <select id="to" onchange="apply()"></select>
      </div>
      <div class="view-toggle">
        <button class="view-btn active" id="daily"   onclick="setView('daily')">Daily</button>
        <button class="view-btn"        id="weekly"  onclick="setView('weekly')">Weekly</button>
        <button class="view-btn"        id="monthly" onclick="setView('monthly')">Monthly</button>
      </div>
    </div>
  </div>

  <!-- Insight banner -->
  <div class="insight-bar"><span class="insight-icon">📊</span><span id="insight"></span></div>

  <!-- KPI row -->
  <div class="kpis" id="kpis"></div>

  <!-- Legend -->
  <div class="legend-bar" id="componentLegend"></div>

  <!-- Tabs -->
  <div class="tabs">
    <div class="tab active" id="tab-perf"   onclick="switchTab('perf')">📈&nbsp; Performance</div>
    <div class="tab"        id="tab-store"  onclick="switchTab('store')">🍽️&nbsp; Restaurant View</div>
    <div class="tab"        id="tab-wrong"  onclick="switchTab('wrong')">⚠️&nbsp; Wrong Transfers</div>
    <div class="tab"        id="tab-repeat" onclick="switchTab('repeat')">🔁&nbsp; Repeat Callers</div>
  </div>

  <!-- Performance tab -->
  <div class="tab-panel active" id="panel-perf">
    <div class="layout2" style="margin-top:14px">
      <div class="card">
        <div class="card-title">
          <span class="card-title-text" id="trendTitle">Daily Trend</span>
          <span class="hint-text" id="trendHint">Click a point to drill in</span>
        </div>
        <canvas id="trend" height="118"></canvas>
      </div>
      <div class="card">
        <div class="card-title">
          <span class="card-title-text">Queue / Outcome Mix</span>
          <span class="hint-text">Click slice to filter</span>
        </div>
        <canvas id="queuePie" height="170"></canvas>
      </div>
    </div>
    <div class="layout-below">
      <div class="card">
        <div class="card-title">
          <span class="card-title-text" id="paretoTitle">Cluster Pareto</span>
          <button class="btn btn-sm" onclick="resetSelection()">Reset</button>
        </div>
        <div class="pareto-box"><canvas id="pareto"></canvas></div>
      </div>
      <div class="card">
        <div class="card-title">
          <span class="card-title-text" id="tableTitle">Conversation Detail</span>
          <button class="btn btn-sm btn-icon" onclick="downloadCSV()">⬇️ CSV</button>
        </div>
        <div class="hint-text" id="rowHint" style="margin-bottom:10px"></div>
        <div class="tbl-wrap">
          <table><thead><tr>
            <th>Date</th><th>Time</th><th>Component</th><th>Cluster</th>
            <th>Conversation</th><th>Restaurant</th><th>User / Reason</th><th>TX</th>
          </tr></thead><tbody id="tbody"></tbody></table>
        </div>
      </div>
    </div>
  </div>

  <!-- Restaurant View tab -->
  <div class="tab-panel" id="panel-store">
    <div style="margin-top:14px">
      <div class="card">
        <div class="card-title">
          <span class="card-title-text" id="storeTrendTitle">Store Daily Trend</span>
          <span class="hint-text" id="storeSelectHint"></span>
        </div>
        <div class="store-ctrl">
          <label style="font-size:11px;color:var(--muted);font-weight:700;text-transform:uppercase;letter-spacing:.5px">
            Stores&nbsp;
            <select id="storeSelect" onchange="renderStoreTrend()" multiple></select>
          </label>
          <button class="btn btn-sm" onclick="selectAllStores()">All</button>
          <button class="btn btn-sm" onclick="clearStoreSelect()">Clear</button>
        </div>
        <canvas id="storeTrend" height="110"></canvas>
      </div>
      <div class="s-kpi-grid" id="storeKpiRow" style="margin-top:14px"></div>
      <div class="card" style="margin-top:0">
        <div class="card-title">
          <span class="card-title-text">Store Performance &middot; <span id="storeDateRange"></span></span>
          <span class="hint-text" id="storeCount"></span>
        </div>
        <input id="storeSearch" placeholder="Search store or city…" oninput="filterStoreTable()">
        <div class="store-tbl-wrap">
          <table id="storeTable">
            <thead><tr id="storeHead"></tr></thead>
            <tbody id="storeTbody"></tbody>
          </table>
        </div>
      </div>
    </div>
  </div>

  <!-- Wrong Transfers tab -->
  <div class="tab-panel" id="panel-wrong">
    <div style="margin-top:14px">
      <div class="card">
        <div class="card-title">
          <span class="card-title-text">⚠️ Wrong Transfers &middot; <span id="wrongDateRange2"></span></span>
          <button class="btn btn-sm btn-icon" onclick="downloadWrongCSV()">⬇️ CSV</button>
        </div>
        <div class="hint-text" style="margin-bottom:12px">
          Calls routed to <strong style="color:#fb923c">Restaurant Transfer</strong>
          whose intent signals <strong style="color:#3b82f6">Care Team</strong> was correct
          (delivery issues, missing/wrong items, refunds, food quality, app problems).
        </div>
        <div id="wrongKpiRow" style="display:flex;gap:10px;flex-wrap:wrap;margin-bottom:14px"></div>
      </div>
      <div class="layout2" style="margin-top:14px">
        <div class="card">
          <div class="card-title">
            <span class="card-title-text">Top 10 Mis-route Clusters</span>
            <span class="hint-text">NLU cluster of mis-routed call</span>
          </div>
          <canvas id="wrongClusterChart" height="200"></canvas>
        </div>
        <div class="card">
          <div class="card-title">
            <span class="card-title-text">Top 10 Restaurants by Wrong Transfer Volume</span>
          </div>
          <canvas id="wrongStoreChart" height="200"></canvas>
        </div>
      </div>
      <div class="card" style="margin-top:14px">
        <div class="card-title">
          <span class="card-title-text">Wrong Transfer Records &middot; <span id="wrongCount"></span></span>
          <span class="hint-text" id="wrongCount2"></span>
        </div>
        <input class="srch-input" id="wrongSearch" placeholder="Search restaurant, utterance, cluster…"
               oninput="filterWrongTable()" style="width:360px;margin-bottom:12px">
        <div class="tbl-wrap">
          <table><thead><tr>
            <th>Date</th><th>Time</th><th>Restaurant</th><th>NLU Cluster</th>
            <th>Signal</th><th>User Utterance</th><th>TX</th>
          </tr></thead><tbody id="wrongTbody"></tbody></table>
        </div>
      </div>
    </div>
  </div>

  <!-- Repeat Callers tab -->
  <div class="tab-panel" id="panel-repeat">
    <div style="margin-top:14px">
      <div class="card">
        <div class="card-title">
          <span class="card-title-text">🔁 Repeat Callers &middot; <span id="repeatDateRange"></span></span>
          <button class="btn btn-sm btn-icon" onclick="downloadRepeatCSV()">⬇️ CSV</button>
        </div>
        <div class="hint-text" style="margin-bottom:12px">
          Callers who called <strong style="color:#a78bfa">more than once</strong>
          from the same phone number. Numbers masked to <code style="font-family:'DM Mono',monospace;font-size:11px;background:rgba(255,255,255,.06);padding:1px 5px;border-radius:4px">xxx-xxx-XXXX</code>.
          Click a row to expand call history.
        </div>
        <div id="repeatKpiRow" style="display:flex;gap:10px;flex-wrap:wrap;margin-bottom:4px"></div>
      </div>
      <div class="card" style="margin-top:14px">
        <div class="card-title">
          <span class="card-title-text">Top 5 Repeat Callers</span>
          <span class="hint-text">Click to expand call history</span>
        </div>
        <div id="repeatTop5"></div>
      </div>
      <div class="card" style="margin-top:14px">
        <div class="card-title">
          <span class="card-title-text">Daily Volume &amp; Repeat % Trend</span>
          <span class="hint-text">Purple bars = total &middot; Orange line = repeat %</span>
        </div>
        <canvas id="repeatTrendChart" height="110"></canvas>
      </div>
      <div class="card" style="margin-top:14px">
        <div class="card-title">
          <span class="card-title-text">All Repeat Callers &middot; <span id="repeatAllCount"></span></span>
          <input class="srch-input" id="repeatSearch" placeholder="Search number, queue, cluster…"
                 oninput="filterRepeatTable()" style="width:300px">
        </div>
        <div class="tbl-wrap">
          <table><thead><tr>
            <th>Masked Number</th><th>Calls</th><th>First</th><th>Last</th>
            <th>Queues</th><th>Top Intent</th><th>Handled%</th><th>Escalated%</th>
          </tr></thead><tbody id="repeatAllTbody"></tbody></table>
        </div>
      </div>
    </div>
  </div>

  <div class="sh-watermark">SoundHound AI &mdash; Managed Services &mdash; Day II Analytics</div>
</div>

<!-- Transcript modal -->
<div class="modal" id="modal">
  <div class="modal-box">
    <div class="modal-head">
      <div>
        <div class="modal-head-title" id="modalTitle">Conversation</div>
        <div class="modal-head-sub" id="modalSub"></div>
      </div>
      <button class="btn" onclick="closeModal()">✕ Close</button>
    </div>
    <div class="modal-body" id="modalBody"></div>
  </div>
</div>

<script>
// ── Data: compressed, decoded async at runtime ────────────────────────────
(function(){
  const _B64 = "__COMPRESSED__";

  function decodeTx(s){
    if(!s) return [];
    return s.split('||').map(p=>{const c=p.indexOf(':');return{s:+p.slice(0,c),t:p.slice(c+1)};});
  }

  async function inflate(b64){
    const bar=document.getElementById('_loadBar');
    if(bar) bar.style.width='30%';
    const bin=atob(b64);
    if(bar) bar.style.width='50%';
    const bytes=new Uint8Array(bin.length);
    for(let i=0;i<bin.length;i++) bytes[i]=bin.charCodeAt(i);
    const ds=new DecompressionStream('deflate');
    const wr=ds.writable.getWriter(); wr.write(bytes); wr.close();
    const chunks=[]; const rd=ds.readable.getReader();
    while(true){const{done,value}=await rd.read();if(done)break;chunks.push(value);}
    if(bar) bar.style.width='80%';
    const tot=chunks.reduce((s,c)=>s+c.length,0);
    const out=new Uint8Array(tot); let off=0;
    for(const c of chunks){out.set(c,off);off+=c.length;}
    return new TextDecoder().decode(out);
  }

  async function bootstrap(){
    const bar=document.getElementById('_loadBar');
    const json=await inflate(_B64);
    if(bar) bar.style.width='90%';
    const p=JSON.parse(json);
    const E=p.e; const C=p.r;
    window.ALL_DATA=C.map(r=>({
      id:r[0],date:r[1],hour:r[2],time:r[3],totalHandleSec:r[4],
      queue:E.q[r[5]],cluster:E.cl[r[6]],
      isContained:!!(r[7]>>4&1),isEscalated:!!(r[7]>>3&1),
      isAbandoned:!!(r[7]>>2&1),isRobo:!!(r[7]>>1&1),
      isWrongTransfer:!!(r[7]&1),
      restaurant:E.re[r[8]],city:E.ci[r[9]],
      utterance:r[10],reason:r[11],tx:decodeTx(r[12]),
      wrongTransferReason:r[13],phone:r[14],
    }));
    if(bar){bar.style.width='100%';}
    await new Promise(r=>setTimeout(r,220));
    document.getElementById('_loadingOverlay').remove();
    init();
  }

  bootstrap().catch(e=>{
    const ov=document.getElementById('_loadingOverlay');
    if(ov) ov.innerHTML='<div style="color:#ef4444;padding:24px;font-size:14px">Failed to load: '+e.message+'</div>';
    console.error(e);
  });
})();

const ALL_STORES = __STORES__;
const ALL_QUEUES = __QUEUES__;

// ── Color palette (SoundHound Portal) ────────────────────────────────────
const C={
  purple:'#8b5cf6',handled:'#10b981',escalated:'#ef4444',abandoned:'#f59e0b',
  care:'#3b82f6',restaurant:'#f97316',catering:'#14b8a6',ordering:'#a855f7',
  other:'#64748b',line:'#c4b5fd',
  shVivid:'#5828D7',shMag:'#C471FC',shCyan:'#15DFF5',
};
const COMP_COLORS={
  'All':C.shVivid,'Amelia Handled':C.handled,'Abandoned':C.abandoned,
  'Restaurant Transfer':C.restaurant,'Care Team':C.care,'Catering Team':C.catering,
  'Ordering':C.ordering,'Other Queue':C.other,'Other':C.other
};
const CLUSTER_COLOR_MAP={
  'Emp:':'#fb923c','Mgr:':'#f97316','Hiring:':'#fbbf24','Care:':'#3b82f6',
  'FAQ:':'#10b981','Vendor':'#8b5cf6','Lost':'#ec4899','Facilit':'#64748b',
  'Injury':'#ef4444','Donation':'#14b8a6','Robo':'#f59e0b','Abn: Robo':'#f59e0b',
  'Human':'#a78bfa','Restaurant':'#f97316','Other':'#475569',
};

// ── State ─────────────────────────────────────────────────────────────────
let VIEW='daily', FILTERED=[], charts={},
    SELECT={component:'Amelia Handled',period:null,cluster:null};
let storeSortCol='total', storeSortDir=-1;
let _liveStoreCache=null, _liveStoreCacheKey=null;
let _raf=null;
let _DATA_IDX=null; // O(1) id→index map

// ── Scheduling & utilities ────────────────────────────────────────────────
function sched(fn){if(_raf)cancelAnimationFrame(_raf);_raf=requestAnimationFrame(()=>{_raf=null;fn();});}
function debounce(fn,ms){let t;return(...a)=>{clearTimeout(t);t=setTimeout(()=>fn(...a),ms);};}
const byId=id=>document.getElementById(id);
const fmt=n=>(n||0).toLocaleString();
const pct=(n,d)=>d?Math.round(n*100/d):0;
function esc(s){return String(s??'').replace(/[&<>"']/g,m=>({'&':'&amp;','<':'&lt;','>':'&gt;','"':'&quot;',"'":'&#39;'}[m]))}
function mmddyyyy(iso){const[y,m,d]=iso.split('-');return`${m}-${d}-${y}`}
function invalidateCache(){_liveStoreCache=null;}

// ── Init ──────────────────────────────────────────────────────────────────
function init(){
  // Build O(1) id index
  _DATA_IDX=new Map();
  for(let i=0;i<ALL_DATA.length;i++) _DATA_IDX.set(ALL_DATA[i].id,i);

  const dates=[...new Set(ALL_DATA.map(d=>d.date).filter(Boolean))].sort();
  ['from','to'].forEach(id=>{
    byId(id).innerHTML=dates.map(d=>`<option value="${d}">${mmddyyyy(d)}</option>`).join('');
  });
  if(dates.length){byId('from').value=dates[0];byId('to').value=dates[dates.length-1];}

  // Debounced search inputs
  const se=byId('storeSearch'); if(se) se.oninput=debounce(filterStoreTable,120);
  const we=byId('wrongSearch'); if(we) we.oninput=debounce(filterWrongTable,120);
  const re=byId('repeatSearch'); if(re) re.oninput=debounce(filterRepeatTable,120);

  apply();
  buildStoreControls();
}

function switchTab(t){
  ['perf','store','wrong','repeat'].forEach(x=>{
    byId('tab-'+x).classList.toggle('active',x===t);
    byId('panel-'+x).classList.toggle('active',x===t);
  });
  if(t==='store')  requestAnimationFrame(()=>renderStoreTrend());
  if(t==='wrong')  requestAnimationFrame(()=>renderWrongTransfers());
  if(t==='repeat') requestAnimationFrame(()=>renderRepeatCallers());
}

function setView(v){
  VIEW=v;
  ['daily','weekly','monthly'].forEach(x=>byId(x).classList.toggle('active',x===v));
  SELECT.period=null;invalidateCache();apply();
}

function apply(){
  let f=byId('from').value,t=byId('to').value;
  if(f>t){[f,t]=[t,f];byId('from').value=f;byId('to').value=t;}
  FILTERED=ALL_DATA.filter(d=>d.date>=f&&d.date<=t);
  SELECT.cluster=null;invalidateCache();
  sched(render);
  if(byId('panel-repeat').classList.contains('active')) sched(renderRepeatCallers);
}

function isOneDay(){return byId('from').value===byId('to').value}

// ── Component helpers ─────────────────────────────────────────────────────
function componentOf(d){
  if(d.queue==='Ordering') return 'Ordering';
  if(d.queue==='Amelia Handled'||d.isContained) return 'Amelia Handled';
  if(d.isAbandoned) return 'Abandoned';
  if(d.isEscalated) return d.queue||'Other Queue';
  return d.queue||'Other';
}
function group(arr,fn){const m={};arr.forEach(x=>{const k=fn(x)||'Other';m[k]=(m[k]||0)+1});return m}
function periodKey(d){
  if(isOneDay()) return String(d.hour).padStart(2,'0')+':00';
  const dt=new Date(d.date+'T00:00:00');
  if(VIEW==='daily') return d.date;
  if(VIEW==='weekly'){const day=(dt.getDay()+6)%7;dt.setDate(dt.getDate()-day);return dt.toISOString().slice(0,10)+' wk'}
  return d.date.slice(0,7);
}
function rowsBase(){
  let r=[...FILTERED];
  if(SELECT.period) r=r.filter(d=>periodKey(d)===SELECT.period);
  if(SELECT.component&&SELECT.component!=='All') r=r.filter(d=>componentOf(d)===SELECT.component);
  if(SELECT.cluster) r=r.filter(d=>d.cluster===SELECT.cluster);
  return r;
}

// Single-pass period×component aggregation
function buildMatrix(rows,labels,comps){
  const m={};
  for(const l of labels) m[l]={};
  for(const r of rows){const pk=periodKey(r),cp=componentOf(r);if(m[pk]&&comps.includes(cp))m[pk][cp]=(m[pk][cp]||0)+1;}
  return m;
}

// ── Chart helpers ─────────────────────────────────────────────────────────
const CHART_DEFAULTS={animation:{duration:160},responsive:true};
const GRID_COLOR='rgba(45,38,80,.5)';
const TICK_COLOR='#8C8AAA';
function axis(){return{x:{ticks:{color:TICK_COLOR,font:{family:'DM Sans',size:11}},grid:{color:GRID_COLOR}},y:{beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}}};}

function upsertChart(id,cfg){
  if(charts[id]){
    const ch=charts[id];
    // Try in-place update first (much faster than destroy+create)
    if(ch.config.type===cfg.type||(cfg.type===undefined)){
      ch.data=cfg.data;
      if(cfg.options) Object.assign(ch.options,cfg.options);
      ch.update('active');
      return;
    }
    ch.destroy();
  }
  charts[id]=new Chart(byId(id),{...cfg,...CHART_DEFAULTS,...{options:{...CHART_DEFAULTS,...cfg.options}}});
}

// ── Render pipeline ───────────────────────────────────────────────────────
function render(){
  renderInsight();renderKpis();renderLegend();
  requestAnimationFrame(()=>{
    renderTrend();
    requestAnimationFrame(()=>{
      renderPie();
      requestAnimationFrame(()=>{
        renderPareto();renderTable();
        if(byId('panel-store').classList.contains('active')){renderStoreTrend();renderStoreTable();}
      });
    });
  });
}

function renderInsight(){
  const total=FILTERED.length,
    orderingCnt=FILTERED.filter(d=>d.queue==='Ordering').length,
    pureAmelia=FILTERED.filter(d=>d.isContained&&d.queue!=='Ordering').length,
    handled=pureAmelia+orderingCnt,
    robo=FILTERED.filter(d=>d.isRobo).length,
    abd=FILTERED.filter(d=>componentOf(d)==='Abandoned').length,
    escCnt=FILTERED.filter(d=>d.isEscalated&&d.queue!=='Ordering').length;
  const f=mmddyyyy(byId('from').value),t=mmddyyyy(byId('to').value);
  byId('insight').innerHTML=`<strong>${fmt(total)}</strong> calls &middot; <strong>${f}</strong> &rarr; <strong>${t}</strong> &nbsp;|&nbsp;
    Amelia: <strong>${fmt(handled)} (${pct(handled,total)}%)</strong> incl. <strong>${fmt(robo)}</strong> Robo &nbsp;|&nbsp;
    Escalated: <strong>${fmt(escCnt)} (${pct(escCnt,total)}%)</strong> &nbsp;|&nbsp;
    Abandoned: <strong>${fmt(abd)} (${pct(abd,total)}%)</strong>`;
}

function isKpiActive(c){return c==='All'?(!SELECT.component||SELECT.component==='All'):SELECT.component===c;}
function isKpiDim(c){if(!SELECT.component||SELECT.component==='All')return false;return SELECT.component!==c;}

function kpi(label,val,sub,color,comp,extra=''){
  const cls=`kpi ${extra} ${isKpiActive(comp)?'active':''} ${isKpiDim(comp)?'dim':''}`;
  return `<div class="${cls}" style="--kpi-accent:${color}" onclick="selectComponent('${esc(comp)}')">
    <div class="kpi-label">${esc(label)}</div>
    <div class="kpi-val" style="color:${color}">${fmt(val)}</div>
    <div class="kpi-sub">${esc(sub)}</div>
  </div>`;
}

function renderKpis(){
  const total=FILTERED.length;
  const orderingCnt=FILTERED.filter(d=>d.queue==='Ordering').length;
  const pureAmelia=FILTERED.filter(d=>d.isContained&&d.queue!=='Ordering').length;
  const handled=pureAmelia+orderingCnt;
  const abd=FILTERED.filter(d=>componentOf(d)==='Abandoned').length;
  const xferRows=FILTERED.filter(d=>!['Amelia Handled','Abandoned'].includes(componentOf(d))&&d.queue!=='Ordering');
  const xfers=xferRows.length;
  const qCounts=Object.entries(group(xferRows,d=>componentOf(d))).sort((a,b)=>b[1]-a[1]);
  const uRest=new Set(FILTERED.filter(d=>d.restaurant).map(d=>d.restaurant)).size;
  let html=kpi('Total Volume',total,'All calls in range',C.shVivid,'All');
  html+=kpi('Amelia Handled',handled,
    `${pct(handled,total)}% containment · ${fmt(pureAmelia)}+${fmt(orderingCnt)} OA`,
    C.handled,'Amelia Handled');
  qCounts.forEach(([q,v])=>html+=kpi(q,v,`${pct(v,total)}% total · ${pct(v,xfers)}% xfers`,COMP_COLORS[q]||C.other,q,'sm'));
  html+=kpi('Abandoned',abd,`${pct(abd,total)}% · excl. robo`,C.abandoned,'Abandoned');
  html+=`<div class="kpi sm" style="--kpi-accent:#f97316;cursor:pointer" onclick="switchTab('store')">
    <div class="kpi-label">Restaurants</div>
    <div class="kpi-val" style="color:#fb923c">${uRest}</div>
    <div class="kpi-sub">Unique locations · view</div>
  </div>`;
  byId('kpis').innerHTML=html;
}

function selectComponent(c){
  if(SELECT.component===c&&c!=='All') SELECT.component='All'; else SELECT.component=c;
  SELECT.cluster=null;SELECT.period=null;
  switchTab('perf');sched(render);
}
function componentList(){
  const q=Object.keys(group(FILTERED.filter(d=>d.isEscalated),d=>componentOf(d))).sort();
  return['All','Amelia Handled',...q,'Abandoned'];
}
function renderLegend(){
  byId('componentLegend').innerHTML=componentList().map(c=>{
    const color=c==='All'?C.shVivid:(COMP_COLORS[c]||C.other);
    const active=SELECT.component===c||(c==='All'&&(!SELECT.component||SELECT.component==='All'));
    return`<button class="leg-btn ${active?'active':''}" style="--lc:${color}" onclick="selectComponent('${esc(c)}')">
      <span class="leg-swatch"></span>${esc(c==='All'?'All':c)}</button>`;
  }).join('');
}

function renderTrend(){
  const labels=[...new Set(FILTERED.map(periodKey))].sort();
  const allC=['Amelia Handled',...Object.keys(group(FILTERED.filter(d=>d.isEscalated),d=>componentOf(d))).sort(),'Abandoned'];
  const comps=SELECT.component&&SELECT.component!=='All'?allC.filter(c=>c===SELECT.component):allC;
  const isFiltered=SELECT.component&&SELECT.component!=='All';

  if(isOneDay()){
    byId('trendTitle').textContent=isFiltered?'One-Day Hourly · '+SELECT.component:'One-Day Hourly Stacked';
    byId('trendHint').textContent='Click bar to drill into cluster pareto.';
    const matrix=buildMatrix(FILTERED,labels,comps);
    const datasets=comps.map(c=>({label:c,data:labels.map(p=>matrix[p]?.[c]||0),backgroundColor:COMP_COLORS[c]||C.other,borderRadius:6,stack:isFiltered?'s1':'s'}));
    upsertChart('trend',{type:'bar',data:{labels,datasets},options:{animation:{duration:160},responsive:true,plugins:{legend:{display:false}},scales:{x:{stacked:!isFiltered,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}},y:{stacked:!isFiltered,beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}}},onClick:(e,els,ch)=>{if(!els.length)return;const el=els[0];SELECT.period=labels[el.index];SELECT.component=ch.data.datasets[el.datasetIndex].label;SELECT.cluster=null;sched(render);}}});
  } else {
    byId('trendTitle').textContent=`${VIEW[0].toUpperCase()+VIEW.slice(1)} Trend${isFiltered?' · '+SELECT.component:''}`;
    byId('trendHint').textContent='Click point to drill in.';
    const matrix=buildMatrix(FILTERED,labels,comps);
    const totalByPeriod={};
    for(const r of FILTERED){const pk=periodKey(r);totalByPeriod[pk]=(totalByPeriod[pk]||0)+1;}
    const datasets=comps.map(c=>({type:'line',label:c,data:labels.map(p=>matrix[p]?.[c]||0),borderColor:COMP_COLORS[c]||C.other,backgroundColor:COMP_COLORS[c]||C.other,tension:.44,borderWidth:3,pointRadius:4,pointHoverRadius:8,fill:false}));
    if(!isFiltered) datasets.unshift({type:'line',label:'Total Volume',data:labels.map(p=>totalByPeriod[p]||0),borderColor:C.line,backgroundColor:C.line,tension:.45,borderWidth:3,pointRadius:4,pointHoverRadius:8,fill:false});
    upsertChart('trend',{data:{labels,datasets},options:{animation:{duration:160},responsive:true,plugins:{legend:{display:false}},scales:axis(),onClick:(e,els,ch)=>{if(!els.length)return;const el=els[0];SELECT.period=labels[el.index];SELECT.component=ch.data.datasets[el.datasetIndex].label==='Total Volume'?'All':ch.data.datasets[el.datasetIndex].label;SELECT.cluster=null;sched(render);}}});
  }
}

function renderPie(){
  const m=group(FILTERED,componentOf);const pairs=Object.entries(m).sort((a,b)=>b[1]-a[1]);
  const sel=SELECT.component;
  const bg=pairs.map(x=>{const c=x[0],col=COMP_COLORS[c]||C.other;return(!sel||sel==='All')?col:c===sel?col:'rgba(45,38,80,.35)';});
  const border=pairs.map(x=>{const c=x[0];return(!sel||sel==='All')?'rgba(0,0,0,.2)':c===sel?'#f0edf8':'#3a3260';});
  upsertChart('queuePie',{type:'doughnut',data:{labels:pairs.map(x=>x[0]),datasets:[{data:pairs.map(x=>x[1]),backgroundColor:bg,borderColor:border,borderWidth:3,hoverOffset:10}]},options:{animation:{duration:160},plugins:{legend:{display:false}},cutout:'60%',onClick:(e,els)=>{if(!els.length)return;SELECT.component=pairs[els[0].index][0];SELECT.period=null;SELECT.cluster=null;sched(render);}}});
}

function clusterBarColor(label){
  for(const[p,col] of Object.entries(CLUSTER_COLOR_MAP)) if(label.startsWith(p)) return col;
  return COMP_COLORS[SELECT.component]||C.shVivid;
}

function renderPareto(){
  const base=(()=>{let r=[...FILTERED];if(SELECT.period)r=r.filter(d=>periodKey(d)===SELECT.period);if(SELECT.component&&SELECT.component!=='All')r=r.filter(d=>componentOf(d)===SELECT.component);return r;})();
  const pairs=Object.entries(group(base,d=>d.cluster)).sort((a,b)=>b[1]-a[1]);
  const labels=pairs.map(x=>x[0]),vals=pairs.map(x=>x[1]);
  const total=vals.reduce((a,b)=>a+b,0);let run=0;
  const cum=vals.map(v=>{run+=v;return total?Math.round(run*100/total):0;});
  const roboCount=base.filter(d=>d.isRobo).length;
  byId('paretoTitle').textContent=`${SELECT.component||'All'}${SELECT.period?' · '+SELECT.period:''} Sub-Cluster Pareto`+(roboCount?` · 🤖 ${roboCount.toLocaleString()} Robo`:'')+(!SELECT.component||SELECT.component==='All'?' · Click component to isolate':'');
  const barColors=labels.map(l=>clusterBarColor(l));
  upsertChart('pareto',{data:{labels,datasets:[{type:'bar',label:'Volume',data:vals,backgroundColor:barColors,borderColor:barColors,borderWidth:0,borderRadius:6,yAxisID:'y'},{type:'line',label:'Cumulative %',data:cum,borderColor:'rgba(255,255,255,.7)',backgroundColor:'rgba(255,255,255,.05)',tension:.38,borderWidth:2,pointRadius:3,fill:true,yAxisID:'y1'}]},options:{maintainAspectRatio:false,animation:{duration:160},plugins:{legend:{position:'bottom',labels:{color:TICK_COLOR,boxWidth:12,font:{size:11}}},tooltip:{callbacks:{label:(ctx)=>ctx.dataset.label==='Volume'?`Volume: ${ctx.raw.toLocaleString()} (${pct(ctx.raw,total)}%)`:`Cumulative: ${ctx.raw}%`}}},scales:{x:{ticks:{color:TICK_COLOR,maxRotation:45,minRotation:20,font:{size:10}},grid:{color:GRID_COLOR}},y:{beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}},y1:{position:'right',beginAtZero:true,max:110,ticks:{color:TICK_COLOR,callback:v=>v+'%'},grid:{drawOnChartArea:false}}},onClick:(e,els)=>{if(!els.length)return;SELECT.cluster=labels[els[0].index];renderTable();}}});
}

function renderTable(){
  const rows=rowsBase();
  byId('tableTitle').textContent=`Conversation Detail · ${SELECT.component||'All'}${SELECT.period?' · '+SELECT.period:''}${SELECT.cluster?' · '+SELECT.cluster:''}`;
  byId('rowHint').textContent=`Showing ${Math.min(50,rows.length).toLocaleString()} of ${rows.length.toLocaleString()} rows`;
  byId('tbody').innerHTML=rows.slice(0,50).map(d=>{
    const idx=_DATA_IDX?_DATA_IDX.get(d.id):ALL_DATA.indexOf(d);
    return`<tr>
      <td>${d.date?mmddyyyy(d.date):''}</td><td>${esc(d.time)}</td>
      <td><span class="pill">${esc(componentOf(d))}</span></td>
      <td>${esc(d.cluster)}</td><td>${esc(d.id)}</td><td>${esc(d.restaurant||'')}</td>
      <td>${esc((d.utterance||d.reason||'').slice(0,190))}</td>
      <td><button class="btn btn-sm" onclick="openModal(${idx})">View</button></td>
    </tr>`;
  }).join('')||'<tr><td colspan="8">No rows for this selection.</td></tr>';
}

function resetSelection(){SELECT={component:'All',period:null,cluster:null};sched(render);}

function csvEscape(v){return'"'+String(v??'').replace(/"/g,'""')+'"'}
function downloadCSV(){
  const rows=rowsBase();
  const h=['Date','Time','Component','Cluster','Conversation Id','Restaurant','City','User Utterance','Reason','Is Robo'];
  const out=[h.join(',')];
  rows.forEach(d=>out.push([d.date?mmddyyyy(d.date):'',d.time,componentOf(d),d.cluster,d.id,d.restaurant,d.city,d.utterance,d.reason,d.isRobo].map(csvEscape).join(',')));
  const blob=new Blob([out.join('\n')],{type:'text/csv;charset=utf-8;'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);
  a.download='chipotle_voice_drilldown_'+(SELECT.component||'all').replace(/\W+/g,'_')+'.csv';
  document.body.appendChild(a);a.click();document.body.removeChild(a);
}

function openModal(idx){
  const d=ALL_DATA[idx];
  byId('modalTitle').textContent=d.id||'Conversation';
  byId('modalSub').textContent=`${d.date?mmddyyyy(d.date):''} ${d.time||''} · ${componentOf(d)} · ${d.cluster||''}${d.restaurant?' · '+d.restaurant:''}`;
  let html='';
  const tx=d.tx||[];
  if(tx.length){
    html=tx.map(t=>{
      const isA=t.s===0;
      return`<div class="tx-line"><div class="tx-speaker ${isA?'amelia':''}">${isA?'Amelia':'User'}</div><div class="tx-text">${esc(t.t)}</div></div>`;
    }).join('');
  } else {
    const u=esc(d.utterance||''),r=esc((d.reason||'').replace(/escalation chipotle::chipotle/gi,'').replace(/nan /gi,'').trim());
    html=[u?`<div class="tx-line"><div class="tx-speaker">User</div><div class="tx-text">${u}</div></div>`:'',
          r&&r!==u?`<div class="tx-line"><div class="tx-speaker amelia">NLU</div><div class="tx-text" style="opacity:.7;font-size:12px">${r}</div></div>`:''
         ].filter(Boolean).join('');
  }
  if(d.isWrongTransfer&&d.wrongTransferReason){
    html=`<div style="background:rgba(239,68,68,.1);border:1px solid rgba(239,68,68,.3);border-radius:10px;padding:10px 14px;margin-bottom:12px;font-size:12px;color:#fca5a5">
      <strong style="color:#ef4444">⚠️ Wrong Transfer</strong> &nbsp;·&nbsp; ${esc(d.wrongTransferReason)}
    </div>`+html;
  }
  byId('modalBody').innerHTML=html||'<div class="hint-text">No transcript available.</div>';
  byId('modal').classList.add('open');
}
function closeModal(){byId('modal').classList.remove('open')}
document.getElementById('modal').addEventListener('click',function(e){if(e.target===this)closeModal();});

// ── Restaurant View ───────────────────────────────────────────────────────
function buildStoreControls(){
  const sel=byId('storeSelect');
  const frag=document.createDocumentFragment();
  ALL_STORES.forEach(s=>{const o=document.createElement('option');o.value=s.name;o.textContent=`${s.name} (${s.city})`;frag.appendChild(o);});
  sel.appendChild(frag);
  [...sel.options].forEach(o=>o.selected=true);
  buildStoreTable();renderStoreTrend();
}
function selectedStoreNames(){
  const sel=byId('storeSelect');
  const ch=[...sel.options].filter(o=>o.selected).map(o=>o.value);
  return ch.length===0?ALL_STORES.map(s=>s.name):ch;
}
function selectAllStores(){[...byId('storeSelect').options].forEach(o=>o.selected=true);renderStoreTrend();renderStoreKpis();}
function clearStoreSelect(){[...byId('storeSelect').options].forEach(o=>o.selected=false);renderStoreTrend();renderStoreKpis();}
function storeFiltered(){const names=new Set(selectedStoreNames());return FILTERED.filter(d=>names.has(d.restaurant));}

function computeLiveStoreStats(){
  const key=`${byId('from').value}|${byId('to').value}`;
  if(_liveStoreCache&&_liveStoreCacheKey===key) return _liveStoreCache;
  const f=byId('from').value,t=byId('to').value;
  const map={};
  for(const d of ALL_DATA){
    if(d.date<f||d.date>t||!d.restaurant) continue;
    const n=d.restaurant;
    if(!map[n]){
      const meta=ALL_STORES.find(s=>s.name===n)||{city:'',address:''};
      map[n]={name:n,city:meta.city,address:meta.address,total:0,handled:0,abandoned:0,escalated:0,queues:{}};
      ALL_QUEUES.forEach(q=>{map[n].queues[q]=0});
    }
    const s=map[n];s.total++;
    if(componentOf(d)==='Amelia Handled') s.handled++;
    if(d.isAbandoned) s.abandoned++;
    if(d.isEscalated){s.escalated++;if(d.queue&&ALL_QUEUES.includes(d.queue))s.queues[d.queue]++;}
  }
  _liveStoreCache=Object.values(map).sort((a,b)=>b.total-a.total);
  _liveStoreCacheKey=key;
  return _liveStoreCache;
}

function renderStoreTrend(){
  const names=new Set(selectedStoreNames());
  const data=FILTERED.filter(d=>names.has(d.restaurant));
  const labels=[...new Set(data.map(d=>d.date))].sort();
  const isAll=names.size===ALL_STORES.length;
  byId('storeTrendTitle').textContent=`Store Daily Trend${isAll?'':` · ${names.size} store${names.size>1?'s':''}`}`;
  byId('storeSelectHint').textContent=`${names.size} of ${ALL_STORES.length} · ${data.length.toLocaleString()} calls`;
  const byDate={};
  for(const d of data){
    if(!byDate[d.date])byDate[d.date]={total:0,handled:0,esc:0,abd:0};
    byDate[d.date].total++;
    if(d.isContained)byDate[d.date].handled++;
    if(d.isEscalated)byDate[d.date].esc++;
    if(d.isAbandoned)byDate[d.date].abd++;
  }
  const SERIES=[
    {label:'Total Volume',color:'#c4b5fd',key:'total'},
    {label:'Amelia Handled',color:C.handled,key:'handled'},
    {label:'Escalated',color:C.escalated,key:'esc'},
    {label:'Abandoned',color:C.abandoned,key:'abd'},
  ];
  const datasets=SERIES.map(s=>({label:s.label,data:labels.map(dt=>(byDate[dt]||{})[s.key]||0),borderColor:s.color,backgroundColor:s.color,tension:.42,borderWidth:2.5,pointRadius:3,pointHoverRadius:7,fill:false}));
  upsertChart('storeTrend',{type:'line',data:{labels:labels.map(d=>mmddyyyy(d)),datasets},options:{animation:{duration:160},responsive:true,plugins:{legend:{display:true,position:'top',labels:{color:TICK_COLOR,font:{family:'DM Sans',size:11},boxWidth:12,padding:14}}},scales:{x:{ticks:{color:TICK_COLOR,font:{family:'DM Sans',size:11},maxRotation:45},grid:{color:GRID_COLOR}},y:{beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}}}}});
  renderStoreKpis();
}

function renderStoreKpis(){
  const data=storeFiltered(),total=data.length;
  const handled=data.filter(d=>d.isContained).length;
  const escCnt=data.filter(d=>d.isEscalated).length;
  const abd=data.filter(d=>d.isAbandoned).length;
  const f=mmddyyyy(byId('from').value),t=mmddyyyy(byId('to').value);
  const live=computeLiveStoreStats(),n=live.length;
  const sortedVols=[...live].sort((a,b)=>a.total-b.total);
  const p50=sortedVols[Math.floor(sortedVols.length/2)]?.total||0;
  const top50=live.filter(s=>s.total>=p50);
  const maxVolStore=live.length?[...live].sort((a,b)=>b.total-a.total)[0]:null;
  const maxEscStore=top50.length?[...top50].sort((a,b)=>(b.escalated/b.total)-(a.escalated/a.total))[0]:null;
  const maxHdlStore=top50.length?[...top50].sort((a,b)=>(b.handled/b.total)-(a.handled/a.total))[0]:null;
  const fVal=byId('from').value,tVal=byId('to').value;
  const restMap={};
  for(const d of ALL_DATA){if(d.date<fVal||d.date>tVal||!d.restaurant||d.queue!=='Restaurant Transfer')continue;restMap[d.restaurant]=(restMap[d.restaurant]||0)+1;}
  const liveWR=top50.map(s=>({...s,rT:restMap[s.name]||0}));
  const maxRest=liveWR.length?[...liveWR].sort((a,b)=>(b.rT/b.total)-(a.rT/a.total))[0]:null;

  const mkpi=(label,val,sub,accent)=>`<div class="s-kpi" style="--kpi-accent:${accent}"><div class="s-kpi-label">${label}</div><div class="s-kpi-val">${fmt(val)}</div><div class="s-kpi-sub">${sub}</div></div>`;
  const spot=(icon,label,nm,metric,sub,accent)=>`<div class="s-kpi" style="--kpi-accent:${accent};min-width:200px;cursor:pointer" onclick="highlightStore('${esc(nm||'')}')">
    <div class="s-kpi-label" style="display:flex;align-items:center;gap:4px">${icon} ${label}</div>
    <div class="s-kpi-val" style="font-size:13px;color:white;line-height:1.2;margin-top:6px">${esc(nm||'-')}</div>
    <div class="s-kpi-sub"><span style="font-size:15px;font-weight:900;color:${accent}">${metric}</span> ${sub}</div>
  </div>`;

  byId('storeKpiRow').innerHTML=
    `<div style="display:flex;gap:10px;flex-wrap:wrap;width:100%">`+
    mkpi('Total Calls',total,`${f} - ${t} · ${n} stores`,'#8b5cf6')+
    mkpi('Amelia Handled',handled,`${pct(handled,total)}% containment`,'#10b981')+
    mkpi('Escalated',escCnt,`${pct(escCnt,total)}% of calls`,'#ef4444')+
    mkpi('Abandoned',abd,`${pct(abd,total)}% of calls`,'#f59e0b')+
    `</div><div style="width:100%;margin:6px 0 4px;font-size:10px;color:var(--muted);font-weight:700;text-transform:uppercase;letter-spacing:.5px">Spotlights &nbsp;·&nbsp; top-50% vol filter (p50 ≥ ${p50} calls)</div>
    <div style="display:flex;gap:10px;flex-wrap:wrap;width:100%">`+
    (maxVolStore?spot('📊','Max Volume',maxVolStore.name,fmt(maxVolStore.total),'calls','#8b5cf6'):'')+
    (maxEscStore?spot('🔴','Highest Esc %',maxEscStore.name,pct(maxEscStore.escalated,maxEscStore.total)+'%',`(${maxEscStore.escalated}/${maxEscStore.total})`,'#ef4444'):'')+
    (maxRest?spot('🍽️','Most RT Transfers',maxRest.name,pct(maxRest.rT,maxRest.total)+'%',`(${maxRest.rT}/${maxRest.total})`,'#f97316'):'')+
    (maxHdlStore?spot('✅','Highest Handled %',maxHdlStore.name,pct(maxHdlStore.handled,maxHdlStore.total)+'%',`(${maxHdlStore.handled}/${maxHdlStore.total})`,'#10b981'):'')+
    `</div>`;
}

function highlightStore(name){
  if(!name)return;byId('storeSearch').value=name;filterStoreTable();
  const el=document.querySelector('.store-tbl-wrap');
  if(el)el.scrollIntoView({behavior:'smooth',block:'start'});
  setTimeout(()=>{
    document.querySelectorAll('#storeTbody tr').forEach(r=>{
      if(r.dataset.store===name){r.style.background='rgba(88,40,215,.2)';setTimeout(()=>{r.style.background='';},2200);}
    });
  },350);
}

function buildStoreTable(){
  const qCols=ALL_QUEUES.map(q=>`<th class="sortable" onclick="sortStoreTable('q_${q}')" id="sh-q_${q}">${esc(q)}</th>`).join('');
  byId('storeHead').innerHTML=`
    <th class="sortable" onclick="sortStoreTable('rank')" id="sh-rank">#</th>
    <th class="sortable" onclick="sortStoreTable('name')" id="sh-name">Store</th>
    <th class="sortable" onclick="sortStoreTable('city')" id="sh-city">City</th>
    <th class="sortable" onclick="sortStoreTable('total')" id="sh-total">Total</th>
    <th class="sortable" onclick="sortStoreTable('handled')" id="sh-handled">Handled</th>
    <th class="sortable" onclick="sortStoreTable('abandoned')" id="sh-abandoned">Abandoned</th>
    <th class="sortable" onclick="sortStoreTable('escalated')" id="sh-escalated">Escalated</th>
    ${qCols}`;
  renderStoreTable(computeLiveStoreStats());
}
function getStoreVal(s,col){
  if(col==='rank')return s._rank||0;if(col==='name')return s.name;if(col==='city')return s.city;
  if(col.startsWith('q_'))return s.queues[col.slice(2)]||0;return s[col]||0;
}
function sortStoreTable(col){if(storeSortCol===col)storeSortDir*=-1;else{storeSortCol=col;storeSortDir=-1;}renderStoreTable();}
function filterStoreTable(){
  const q=(byId('storeSearch').value||'').toLowerCase();
  const live=computeLiveStoreStats();
  renderStoreTable(q?live.filter(s=>s.name.toLowerCase().includes(q)||s.city.toLowerCase().includes(q)):live);
}
function renderStoreTable(liveIn){
  const live=liveIn||computeLiveStoreStats();
  live.forEach((s,i)=>s._rank=i+1);
  const q=(byId('storeSearch').value||'').toLowerCase();
  let data=q?live.filter(s=>s.name.toLowerCase().includes(q)||s.city.toLowerCase().includes(q)):live;
  const maxVol=Math.max(...live.map(s=>s.total),1);
  const sorted=[...data].sort((a,b)=>{
    const av=getStoreVal(a,storeSortCol),bv=getStoreVal(b,storeSortCol);
    return typeof av==='string'?storeSortDir*av.localeCompare(bv):storeSortDir*(av-bv);
  });
  document.querySelectorAll('#storeHead th').forEach(th=>{
    th.classList.remove('sort-asc','sort-desc');
    const id=th.id.replace('sh-','');
    if(id===storeSortCol)th.classList.add(storeSortDir===1?'sort-asc':'sort-desc');
  });
  byId('storeCount').textContent=`${sorted.length} of ${live.length} stores`;
  const qCols=s=>ALL_QUEUES.map(queue=>{
    const v=s.queues[queue]||0;
    const color=queue==='Restaurant Transfer'?'#f97316':queue==='Ordering'?'#a855f7':queue==='Care Team'?'#3b82f6':'#14b8a6';
    return`<td style="text-align:right"><span style="color:${color};font-weight:700">${v||'–'}</span></td>`;
  }).join('');
  byId('storeDateRange').textContent=mmddyyyy(byId('from').value)+' - '+mmddyyyy(byId('to').value);
  byId('storeTbody').innerHTML=sorted.map(s=>{
    const ep=pct(s.escalated,s.total),ap=pct(s.abandoned,s.total),hp=pct(s.handled,s.total);
    const bw=Math.round(s.total/maxVol*100);
    const ec=ep>70?'#ef4444':ep>45?'#f97316':ep>25?'#f59e0b':'#10b981';
    return`<tr data-store="${esc(s.name)}">
      <td><span class="store-rank">${s._rank}</span></td>
      <td><strong style="color:#e2e0f0">${esc(s.name)}</strong><div style="font-size:10px;color:var(--muted)">${esc(s.address)}</div></td>
      <td style="color:var(--muted)">${esc(s.city)}</td>
      <td><span style="font-weight:700;color:#c4b5fd">${s.total}</span><div class="vol-bar-bg"><div class="vol-bar-fill" style="width:${bw}%"></div></div></td>
      <td style="text-align:right"><span style="color:#10b981;font-weight:700">${s.handled}</span> <span style="color:var(--muted);font-size:10px">(${hp}%)</span></td>
      <td style="text-align:right"><span style="color:#f59e0b;font-weight:700">${s.abandoned}</span> <span style="color:var(--muted);font-size:10px">(${ap}%)</span></td>
      <td style="text-align:right"><span style="color:${ec};font-weight:700">${s.escalated}</span> <span style="color:var(--muted);font-size:10px">(${ep}%)</span></td>
      ${qCols(s)}
    </tr>`;
  }).join('')||'<tr><td colspan="20" style="text-align:center;color:var(--muted);padding:20px">No stores match.</td></tr>';
}

// ── Wrong Transfers ───────────────────────────────────────────────────────
let wrongFilteredData=[];
function getWrongTransfers(){const f=byId('from').value,t=byId('to').value;return ALL_DATA.filter(d=>d.date>=f&&d.date<=t&&d.isWrongTransfer);}
function renderWrongTransfers(){
  const data=getWrongTransfers();
  const f=mmddyyyy(byId('from').value),t=mmddyyyy(byId('to').value);
  byId('wrongDateRange2').textContent=`${f} - ${t}`;
  const total=ALL_DATA.filter(d=>d.date>=byId('from').value&&d.date<=byId('to').value).length;
  const restTotal=ALL_DATA.filter(d=>d.date>=byId('from').value&&d.date<=byId('to').value&&d.queue==='Restaurant Transfer').length;
  byId('wrongKpiRow').innerHTML=`
    <div class="s-kpi" style="--kpi-accent:#ef4444"><div class="s-kpi-label">Wrong Transfers</div><div class="s-kpi-val" style="color:#ef4444">${fmt(data.length)}</div><div class="s-kpi-sub">${pct(data.length,restTotal)}% of Rest. Transfers &middot; ${pct(data.length,total)}% all</div></div>
    <div class="s-kpi" style="--kpi-accent:#f97316"><div class="s-kpi-label">Total Rest. Transfers</div><div class="s-kpi-val" style="color:#fb923c">${fmt(restTotal)}</div><div class="s-kpi-sub">${pct(restTotal,total)}% of all calls</div></div>
    <div class="s-kpi" style="--kpi-accent:#8b5cf6"><div class="s-kpi-label">Mis-route Rate</div><div class="s-kpi-val" style="color:#a78bfa">${pct(data.length,restTotal)}%</div><div class="s-kpi-sub">of Restaurant Transfers</div></div>
    <div class="s-kpi" style="--kpi-accent:#f59e0b"><div class="s-kpi-label">Restaurants Affected</div><div class="s-kpi-val">${new Set(data.map(d=>d.restaurant).filter(Boolean)).size}</div><div class="s-kpi-sub">distinct locations</div></div>`;
  const cPairs=Object.entries(group(data,d=>d.cluster||'Unclassified')).sort((a,b)=>b[1]-a[1]).slice(0,10);
  upsertChart('wrongClusterChart',{type:'bar',data:{labels:cPairs.map(x=>x[0]),datasets:[{data:cPairs.map(x=>x[1]),backgroundColor:'rgba(239,68,68,.65)',borderRadius:5}]},options:{animation:{duration:160},indexAxis:'y',responsive:true,plugins:{legend:{display:false}},scales:{x:{beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}},y:{ticks:{color:TICK_COLOR,font:{size:11}},grid:{color:GRID_COLOR}}}}});
  const sPairs=Object.entries(group(data,d=>d.restaurant||'Unknown')).sort((a,b)=>b[1]-a[1]).slice(0,10);
  upsertChart('wrongStoreChart',{type:'bar',data:{labels:sPairs.map(x=>x[0]),datasets:[{data:sPairs.map(x=>x[1]),backgroundColor:'rgba(249,115,22,.65)',borderRadius:5}]},options:{animation:{duration:160},indexAxis:'y',responsive:true,plugins:{legend:{display:false}},scales:{x:{beginAtZero:true,ticks:{color:TICK_COLOR},grid:{color:GRID_COLOR}},y:{ticks:{color:TICK_COLOR,font:{size:11}},grid:{color:GRID_COLOR}}}}});
  filterWrongTable();
}
function filterWrongTable(){
  const data=getWrongTransfers(),q=(byId('wrongSearch').value||'').toLowerCase();
  wrongFilteredData=q?data.filter(d=>(d.restaurant||'').toLowerCase().includes(q)||(d.utterance||'').toLowerCase().includes(q)||(d.wrongTransferReason||'').toLowerCase().includes(q)||(d.cluster||'').toLowerCase().includes(q)):data;
  renderWrongTable();
}
function renderWrongTable(){
  const rows=wrongFilteredData;
  byId('wrongCount').textContent=`${rows.length.toLocaleString()} calls`;
  byId('wrongCount2').textContent=`${rows.length.toLocaleString()} records`;
  byId('wrongTbody').innerHTML=rows.slice(0,100).map(d=>{
    const idx=_DATA_IDX?_DATA_IDX.get(d.id):ALL_DATA.indexOf(d);
    const sc=d.wrongTransferReason&&d.wrongTransferReason.startsWith('Emergency')?'#f43f5e':d.wrongTransferReason&&d.wrongTransferReason.startsWith('Custom')?'#ef4444':d.wrongTransferReason&&d.wrongTransferReason.startsWith('NLU')?'#f59e0b':'#f97316';
    return`<tr>
      <td>${d.date?mmddyyyy(d.date):''}</td><td>${esc(d.time)}</td>
      <td style="color:#fb923c;font-weight:700">${esc(d.restaurant||'')}</td>
      <td>${esc(d.cluster||'')}</td>
      <td><span style="color:${sc};font-size:11px;line-height:1.4">${esc((d.wrongTransferReason||'').slice(0,120))}</span></td>
      <td style="font-size:12px;max-width:260px">${esc((d.utterance||'').slice(0,180))}</td>
      <td>${idx>=0?`<button class="btn btn-sm" onclick="openModal(${idx})">View</button>`:'-'}</td>
    </tr>`;
  }).join('')||'<tr><td colspan="7" style="text-align:center;color:var(--muted);padding:20px">No wrong transfers for this range. 🎉</td></tr>';
}
function downloadWrongCSV(){
  const h=['Date','Time','Restaurant','City','NLU Cluster','Mis-route Signal','User Utterance','Conversation Id'];
  const out=[h.join(',')];
  wrongFilteredData.forEach(d=>out.push([d.date?mmddyyyy(d.date):'',d.time,d.restaurant,d.city,d.cluster,d.wrongTransferReason,d.utterance,d.id].map(csvEscape).join(',')));
  const blob=new Blob([out.join('\n')],{type:'text/csv;charset=utf-8;'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);
  a.download='chipotle_wrong_transfers.csv';document.body.appendChild(a);a.click();document.body.removeChild(a);
}

// ── Repeat Callers ────────────────────────────────────────────────────────
let repeatFilteredData=[],repeatTop5Data=[],repeatOpenPhone=null;
function maskPhone(raw){if(!raw)return'-';const d=raw.replace(/\D/g,'');return'xxx-xxx-'+(d.length>=4?d.slice(-4):d.padStart(4,'x'));}
function buildRepeatData(){
  const f=byId('from').value,t=byId('to').value;
  byId('repeatDateRange').textContent=mmddyyyy(f)+' - '+mmddyyyy(t);
  const pm={};
  ALL_DATA.filter(d=>d.date>=f&&d.date<=t&&d.phone).forEach(d=>{if(!pm[d.phone])pm[d.phone]=[];pm[d.phone].push(d);});
  const reps=Object.entries(pm).filter(([,c])=>c.length>1).map(([phone,calls])=>{
    calls.sort((a,b)=>(a.date+a.time).localeCompare(b.date+b.time));
    const queues=[...new Set(calls.map(c=>c.queue))].join(', ');
    const intents=calls.map(c=>c.utterance||c.cluster||'').filter(Boolean);
    const topIntent=intents.length?Object.entries(intents.reduce((m,v)=>{m[v]=(m[v]||0)+1;return m},{})).sort((a,b)=>b[1]-a[1])[0][0]:'-';
    return{phone,masked:maskPhone(phone),count:calls.length,
      first:calls[0].date+' '+calls[0].time,last:calls[calls.length-1].date+' '+calls[calls.length-1].time,
      queues,topIntent:topIntent.slice(0,60),
      ameliaCount:calls.filter(c=>c.isContained).length,
      escalatedCount:calls.filter(c=>c.isEscalated).length,calls};
  }).sort((a,b)=>b.count-a.count);
  repeatFilteredData=reps;repeatTop5Data=reps.slice(0,5);
}
function renderRepeatCallers(){
  buildRepeatData();renderRepeatKpis();
  requestAnimationFrame(()=>{renderRepeatTrend();renderRepeatTop5();renderRepeatAllTable();});
}
function renderRepeatKpis(){
  const f=byId('from').value,t=byId('to').value;
  const allP=[...new Set(ALL_DATA.filter(d=>d.date>=f&&d.date<=t&&d.phone).map(d=>d.phone))];
  const uC=allP.length,rC=repeatFilteredData.length;
  const maxC=repeatFilteredData.length?repeatFilteredData[0].count:0;
  const totRC=repeatFilteredData.reduce((s,r)=>s+r.count,0);
  const card=(label,val,sub,color)=>`<div class="s-kpi" style="--kpi-accent:${color};flex:1;min-width:160px"><div class="s-kpi-label">${label}</div><div class="s-kpi-val" style="color:${color}">${val}</div><div class="s-kpi-sub">${sub}</div></div>`;
  byId('repeatKpiRow').innerHTML=
    card('% Repeat Callers',pct(rC,uC)+'%',`${fmt(rC)} of ${fmt(uC)} unique`,'#a78bfa')+
    card('Repeat Callers',fmt(rC),'Numbers calling 2+ times','#f472b6')+
    card('Max Calls — 1 Number',fmt(maxC),repeatFilteredData.length?'by '+repeatFilteredData[0].masked:'-','#fb923c')+
    card('Total Repeat Volume',fmt(totRC),'Calls from 2+ callers','#38bdf8');
}
function renderRepeatTrend(){
  const f=byId('from').value,t=byId('to').value;
  const allDates=[...new Set(ALL_DATA.filter(d=>d.date>=f&&d.date<=t&&d.phone).map(d=>d.date))].sort();
  const labels=[],volData=[],rPctData=[];
  allDates.forEach(date=>{
    const dayRows=ALL_DATA.filter(d=>d.date===date&&d.phone);
    const pC={};dayRows.forEach(d=>{pC[d.phone]=(pC[d.phone]||0)+1;});
    const uC=Object.keys(pC).length,rC=Object.values(pC).filter(c=>c>1).length;
    labels.push(mmddyyyy(date));volData.push(dayRows.length);
    rPctData.push(uC?Math.round(100*rC/uC):0);
  });
  upsertChart('repeatTrendChart',{data:{labels,datasets:[
    {type:'bar',label:'Daily Call Volume',data:volData,backgroundColor:'rgba(88,40,215,.5)',borderColor:'rgba(88,40,215,.85)',borderWidth:1,borderRadius:4,yAxisID:'yVol',order:2},
    {type:'line',label:'Repeat Caller %',data:rPctData,borderColor:'#f97316',backgroundColor:'rgba(249,115,22,.1)',pointBackgroundColor:'#f97316',pointBorderColor:'#fff',pointBorderWidth:2,pointRadius:4,pointHoverRadius:7,tension:.44,borderWidth:2.5,fill:true,yAxisID:'yPct',order:1}
  ]},options:{animation:{duration:160},responsive:true,interaction:{mode:'index',intersect:false},
    plugins:{legend:{labels:{color:TICK_COLOR,font:{family:'DM Sans',size:11},boxWidth:12}},
      tooltip:{callbacks:{label:ctx=>ctx.dataset.label==='Repeat Caller %'?` Repeat: ${ctx.parsed.y}%`:` Volume: ${ctx.parsed.y.toLocaleString()}`}}},
    scales:{x:{ticks:{color:TICK_COLOR,font:{family:'DM Sans',size:11},maxRotation:45},grid:{color:GRID_COLOR}},
      yVol:{type:'linear',position:'left',beginAtZero:true,ticks:{color:'#8b5cf6',font:{family:'DM Sans',size:11}},grid:{color:GRID_COLOR},title:{display:true,text:'Volume',color:'#8b5cf6',font:{size:11}}},
      yPct:{type:'linear',position:'right',beginAtZero:true,max:100,ticks:{color:'#f97316',font:{family:'DM Sans',size:11},callback:v=>v+'%'},grid:{drawOnChartArea:false},title:{display:true,text:'Repeat %',color:'#f97316',font:{size:11}}}}}});
}
function renderRepeatTop5(){
  const container=byId('repeatTop5');
  if(!repeatTop5Data.length){container.innerHTML='<div class="hint-text" style="padding:16px">No repeat callers in selected range.</div>';return;}
  const qC=q=>{if(q.includes('Restaurant'))return'#f97316';if(q.includes('Care'))return'#3b82f6';if(q.includes('Catering'))return'#14b8a6';if(q.includes('Ordering'))return'#a855f7';if(q.includes('Abandoned'))return'#6b7280';return'#a78bfa';};
  const sPill=d=>{if(d.isContained)return`<span class="pill" style="background:rgba(16,185,129,.15);color:#10b981">Handled</span>`;if(d.isEscalated)return`<span class="pill" style="background:rgba(251,146,60,.15);color:#fb923c">Escalated</span>`;if(d.isAbandoned)return`<span class="pill" style="background:rgba(107,114,128,.15);color:#9ca3af">Abandoned</span>`;return`<span class="pill">Other</span>`;};
  let html='';
  repeatTop5Data.forEach((caller,rank)=>{
    const isOpen=repeatOpenPhone===caller.phone;
    const accent=['#a78bfa','#f472b6','#fb923c','#38bdf8','#34d399'][rank]||'#a78bfa';
    html+=`<div class="repeat-card" id="rcard-${rank}">
      <div class="repeat-card-hd" onclick="toggleRepeatAccordion(${rank},'${caller.phone}')">
        <div style="font-size:20px;font-weight:900;color:${accent};min-width:30px;text-align:center">#${rank+1}</div>
        <div style="flex:1">
          <div style="font-size:14px;font-weight:800;color:${accent}">${caller.masked}</div>
          <div style="font-size:11px;color:var(--muted);margin-top:1px">${caller.topIntent}</div>
        </div>
        <div style="text-align:center;min-width:60px">
          <div style="font-size:24px;font-weight:900;color:${accent}">${caller.count}</div>
          <div style="font-size:9px;color:var(--muted);text-transform:uppercase;letter-spacing:.7px">calls</div>
        </div>
        <div style="text-align:right;min-width:140px">
          <div style="font-size:10px;color:var(--muted)">First: ${mmddyyyy(caller.first.slice(0,10))} ${caller.first.slice(11)}</div>
          <div style="font-size:10px;color:var(--muted);margin-top:1px">Last: ${mmddyyyy(caller.last.slice(0,10))} ${caller.last.slice(11)}</div>
          <div style="font-size:10px;color:var(--dim);margin-top:3px">${caller.queues}</div>
        </div>
        <div style="color:var(--muted);font-size:16px;min-width:18px;text-align:center;transition:transform .2s;transform:rotate(${isOpen?'180':'0'}deg)" id="rchev-${rank}">▾</div>
      </div>
      <div id="racc-${rank}" style="display:${isOpen?'block':'none'};border-top:1px solid var(--border)">
        <div style="padding:10px 16px;overflow-x:auto">
          <table style="width:100%;border-collapse:collapse;font-size:12px">
            <thead><tr style="color:var(--muted);text-transform:uppercase;font-size:10px;letter-spacing:.6px">
              <th style="padding:5px 8px;border-bottom:1px solid var(--border);text-align:left">Date</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Time</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Queue</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Intent</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Cluster</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Status</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border)">Restaurant</th>
              <th style="padding:5px 8px;border-bottom:1px solid var(--border);text-align:center">TX</th>
            </tr></thead>
            <tbody>${caller.calls.map(d=>{
              const idx=_DATA_IDX?_DATA_IDX.get(d.id):ALL_DATA.indexOf(d);
              return`<tr style="border-bottom:1px solid rgba(255,255,255,.03)">
                <td style="padding:6px 8px;color:var(--dim)">${mmddyyyy(d.date)}</td>
                <td style="padding:6px 8px;font-weight:700;color:var(--text)">${d.time}</td>
                <td style="padding:6px 8px"><span class="pill" style="background:${qC(d.queue)}22;color:${qC(d.queue)}">${esc(d.queue)}</span></td>
                <td style="padding:6px 8px;color:var(--dim);max-width:200px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis" title="${esc(d.utterance)}">${esc((d.utterance||'').slice(0,55))}</td>
                <td style="padding:6px 8px;color:var(--muted);max-width:160px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis" title="${esc(d.cluster)}">${esc((d.cluster||'-').slice(0,45))}</td>
                <td style="padding:6px 8px">${sPill(d)}</td>
                <td style="padding:6px 8px;color:var(--dim);max-width:150px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis">${esc((d.restaurant||'-').slice(0,28))}</td>
                <td style="padding:6px 8px;text-align:center"><button class="btn btn-sm" onclick="openModal(${idx})">View</button></td>
              </tr>`;
            }).join('')}</tbody>
          </table>
        </div>
      </div>
    </div>`;
  });
  container.innerHTML=html;
}
function toggleRepeatAccordion(rank,phone){
  const wasOpen=repeatOpenPhone===phone;repeatOpenPhone=wasOpen?null:phone;
  const acc=byId('racc-'+rank),chev=byId('rchev-'+rank);
  if(wasOpen){acc.style.display='none';chev.style.transform='rotate(0deg)';}
  else{acc.style.display='block';chev.style.transform='rotate(180deg)';
    repeatTop5Data.forEach((_,i)=>{if(i!==rank){const a=byId('racc-'+i),c=byId('rchev-'+i);if(a)a.style.display='none';if(c)c.style.transform='rotate(0deg)';}});
  }
}
function renderRepeatAllTable(){byId('repeatAllCount').textContent=fmt(repeatFilteredData.length)+' callers';filterRepeatTable();}
function filterRepeatTable(){
  const q=(byId('repeatSearch').value||'').toLowerCase();
  const rows=repeatFilteredData.filter(r=>!q||r.masked.toLowerCase().includes(q)||r.queues.toLowerCase().includes(q)||r.topIntent.toLowerCase().includes(q));
  const tbody=byId('repeatAllTbody');if(!tbody)return;
  if(!rows.length){tbody.innerHTML='<tr><td colspan="8" style="text-align:center;padding:20px;color:var(--muted)">No repeat callers match filter.</td></tr>';return;}
  const qC=q=>{if(q.includes('Restaurant'))return'#f97316';if(q.includes('Care'))return'#3b82f6';if(q.includes('Catering'))return'#14b8a6';if(q.includes('Ordering'))return'#a855f7';if(q.includes('Abandoned'))return'#6b7280';return'#a78bfa';};
  tbody.innerHTML=rows.map(r=>{
    const qPills=[...new Set(r.calls.map(c=>c.queue))].map(q=>`<span class="pill" style="background:${qC(q)}22;color:${qC(q)};margin-right:3px">${esc(q)}</span>`).join('');
    const ap=r.count?Math.round(100*r.ameliaCount/r.count):0;
    const ep=r.count?Math.round(100*r.escalatedCount/r.count):0;
    return`<tr>
      <td><span style="font-weight:800;color:#a78bfa">${r.masked}</span></td>
      <td style="font-weight:900;color:#fb923c;font-size:15px">${r.count}</td>
      <td style="color:var(--dim)">${mmddyyyy(r.first.slice(0,10))} ${r.first.slice(11)}</td>
      <td style="color:var(--dim)">${mmddyyyy(r.last.slice(0,10))} ${r.last.slice(11)}</td>
      <td>${qPills}</td>
      <td style="color:var(--muted);max-width:180px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis" title="${esc(r.topIntent)}">${esc(r.topIntent.slice(0,50))}</td>
      <td style="color:#10b981;font-weight:700">${ap}%</td>
      <td style="color:#fb923c;font-weight:700">${ep}%</td>
    </tr>`;
  }).join('');
}
function downloadRepeatCSV(){
  const h=['Masked Number','Call Count','First Call','Last Call','Queues','Top Intent','Amelia Handled %','Escalated %'];
  const out=[h.join(',')];
  repeatFilteredData.forEach(r=>{
    const ap=r.count?Math.round(100*r.ameliaCount/r.count):0;
    const ep=r.count?Math.round(100*r.escalatedCount/r.count):0;
    out.push([r.masked,r.count,mmddyyyy(r.first.slice(0,10))+' '+r.first.slice(11),mmddyyyy(r.last.slice(0,10))+' '+r.last.slice(11),r.queues,r.topIntent,ap+'%',ep+'%'].map(csvEscape).join(','));
  });
  const blob=new Blob([out.join('\n')],{type:'text/csv;charset=utf-8;'});
  const a=document.createElement('a');a.href=URL.createObjectURL(blob);a.download='chipotle_repeat_callers.csv';document.body.appendChild(a);a.click();document.body.removeChild(a);
}
</script>
</body>
</html>'''


def build_html(records, stores):
    """
    Build the HTML dashboard with zlib+base64 compressed data payload.
    File size: ~86% smaller than raw JSON embedding.
    Browser inflates via DecompressionStream('deflate') at runtime.
    """
    import zlib, base64

    # ── Enum tables for high-cardinality repeated strings ─────────────────
    queue_enum      = sorted(set(r['queue']                  for r in records))
    cluster_enum    = sorted(set(r['cluster']                for r in records))
    restaurant_enum = sorted(set(r.get('restaurant') or ''   for r in records))
    city_enum       = sorted(set(r.get('city') or ''         for r in records))

    q_idx  = {v: i for i, v in enumerate(queue_enum)}
    cl_idx = {v: i for i, v in enumerate(cluster_enum)}
    re_idx = {v: i for i, v in enumerate(restaurant_enum)}
    ci_idx = {v: i for i, v in enumerate(city_enum)}

    def _encode_tx(tx):
        if not tx: return ''
        return '||'.join(f"{t['s']}:{t['t']}" for t in tx)

    def _pack_flags(r):
        return (
            (int(bool(r.get('isContained')))    << 4) |
            (int(bool(r.get('isEscalated')))    << 3) |
            (int(bool(r.get('isAbandoned')))    << 2) |
            (int(bool(r.get('isRobo')))         << 1) |
            (int(bool(r.get('isWrongTransfer'))))
        )

    compact = [
        [
            r['id'], r['date'], r['hour'], r['time'], r['totalHandleSec'],
            q_idx[r['queue']], cl_idx[r['cluster']], _pack_flags(r),
            re_idx.get(r.get('restaurant') or '', 0),
            ci_idx.get(r.get('city') or '', 0),
            r.get('utterance') or '', r.get('reason') or '',
            _encode_tx(r.get('tx') or []),
            r.get('wrongTransferReason') or '',
            r.get('phone') or '',
        ]
        for r in records
    ]

    payload = json.dumps(
        {'e': {'q': queue_enum, 'cl': cluster_enum, 're': restaurant_enum, 'ci': city_enum},
         'r': compact},
        ensure_ascii=True, separators=(',', ':')
    )

    # Compress with zlib deflate (DecompressionStream uses 'deflate')
    compressed = zlib.compress(payload.encode('utf-8'), level=9)
    b64 = base64.b64encode(compressed).decode('ascii')

    def _safe(s):
        return s.replace('</script>', '<' + '/script>')

    stores_json = _safe(json.dumps(stores, ensure_ascii=True, separators=(',', ':')))
    queues_json = json.dumps(ALL_QUEUES, ensure_ascii=True)

    html = HTML_TEMPLATE
    html = html.replace('__COMPRESSED__', b64)
    html = html.replace('__STORES__',     stores_json)
    html = html.replace('__QUEUES__',     queues_json)
    return html

def generate(file_paths, output_path, gguf_path='',
             on_progress=None, on_done=None, on_error=None):
    """Accept 1-50 CSV/Excel paths, merge and build dashboard."""
    if isinstance(file_paths, str):
        file_paths = [file_paths]
    try:
        n_files = len(file_paths)
        if on_progress: on_progress(f'Starting pipeline — {n_files} file{"s" if n_files>1 else ""}...', 5)
        records, stores = process_files(file_paths, gguf_path=gguf_path, on_progress=on_progress)
        if not records:
            raise RuntimeError('No valid rows found in the selected file(s).')
        if on_progress: on_progress('Building HTML...', 98)
        html = build_html(records, stores)
        with open(output_path, 'w', encoding='utf-8') as f:
            f.write(html)
        if on_done: on_done(len(records), len(stores), n_files)
    except Exception as e:
        import traceback
        if on_error: on_error(f'{e}\n\n{traceback.format_exc()[-800:]}')


# ═══════════════════════════════════════════════════════════════════════════════
# GUI
# ═══════════════════════════════════════════════════════════════════════════════
class App:
    MAX_FILES = 50

    def __init__(self):
        self.root = Tk()
        self.root.title('Chipotle Voice Dashboard Generator v26 — Multi-File')
        self.root.geometry('740x640')
        self.root.resizable(True, True)

        self._file_list = []   # ordered list of absolute paths

        frame = Frame(self.root, padx=22, pady=14)
        frame.pack(fill='both', expand=True)

        # ── Header ────────────────────────────────────────────────────────────
        Label(frame, text='Chipotle Voice Dashboard Generator v26',
              font=('Arial', 15, 'bold')).pack(anchor='w', pady=(0, 2))
        Label(frame, text='Multi-File (CSV + Excel) \u00b7 TF-IDF NLU \u00b7 GGUF LLM \u00b7 Wrong Transfers \u00b7 DQL',
              font=('Arial', 10), fg='#555').pack(anchor='w', pady=(0, 10))

        # ── Step 1: File list ─────────────────────────────────────────────────
        Label(frame, text='1. Input Files  (CSV / Excel \u2014 up to 50 files, duplicates auto-removed)',
              font=('Arial', 10, 'bold')).pack(anchor='w')

        list_frame = Frame(frame)
        list_frame.pack(fill='x', pady=(4, 0))

        self.file_listbox = Listbox(list_frame, selectmode=EXTENDED,
                                    height=9, width=78,
                                    font=('Courier', 9), bg='#f9f9f9',
                                    relief='sunken', bd=1)
        sb = Scrollbar(list_frame, orient='vertical',
                       command=self.file_listbox.yview)
        self.file_listbox.config(yscrollcommand=sb.set)
        self.file_listbox.pack(side='left', fill='x', expand=True)
        sb.pack(side='left', fill='y')

        btn_row = Frame(frame)
        btn_row.pack(anchor='w', pady=(4, 8))
        Button(btn_row, text='+ Add Files',    command=self.add_files,    width=14).pack(side='left', padx=(0, 4))
        Button(btn_row, text='- Remove Selected', command=self.remove_selected, width=16).pack(side='left', padx=(0, 4))
        Button(btn_row, text='Clear All',      command=self.clear_files,  width=10).pack(side='left', padx=(0, 12))
        self.file_count_var = StringVar(value='0 / 50 files')
        Label(btn_row, textvariable=self.file_count_var,
              font=('Arial', 10), fg='#666').pack(side='left')

        # ── Step 2: Output ────────────────────────────────────────────────────
        Label(frame, text='2. Output HTML Location',
              font=('Arial', 10, 'bold')).pack(anchor='w')
        out_row = Frame(frame); out_row.pack(anchor='w', fill='x', pady=(3, 8))
        self.out_path = StringVar(value='')
        self.out_entry = Label(out_row, textvariable=self.out_path,
                               wraplength=560, fg='#444', font=('Arial', 9),
                               width=68, anchor='w', relief='sunken', bd=1, bg='#f9f9f9')
        self.out_entry.pack(side='left')
        Button(out_row, text='Browse\u2026', command=self.pick_out, width=10).pack(side='left', padx=6)

        # ── Step 3: GGUF model (optional) ─────────────────────────────────────
        Label(frame, text='3. GGUF Model  (optional \u2014 enriches low-confidence calls locally)',
              font=('Arial', 10, 'bold')).pack(anchor='w')
        Label(frame,
              text='   Select a .gguf file (e.g. Qwen3-1.7B-Q4_K_M.gguf).  Requires: pip install llama-cpp-python',
              font=('Arial', 9), fg='#777').pack(anchor='w', pady=(1, 4))
        gguf_row = Frame(frame); gguf_row.pack(anchor='w', fill='x')
        self.gguf_path = StringVar(value='')
        self.gguf_label = Label(gguf_row, text='No GGUF file selected',
                                fg='#888', font=('Arial', 9), width=50, anchor='w')
        self.gguf_label.pack(side='left')
        Button(gguf_row, text='Browse\u2026', command=self.pick_gguf,  width=10).pack(side='left', padx=6)
        Button(gguf_row, text='Clear',       command=self.clear_gguf, width=6).pack(side='left')
        self.gguf_status = Label(frame, text='', font=('Arial', 9), fg='#888')
        self.gguf_status.pack(anchor='w', pady=(2, 8))

        # ── Step 4: Generate ──────────────────────────────────────────────────
        self.btn_gen = Button(frame, text='4. Generate v26 Dashboard',
                              command=self.run, width=32, bg='#6d28d9', fg='white',
                              font=('Arial', 11, 'bold'))
        self.btn_gen.pack(anchor='w', pady=(6, 4))

        self.progress = ttk.Progressbar(frame, length=680, mode='determinate')
        self.progress.pack(anchor='w', pady=(4, 0))

        self.status_var = StringVar(value='Ready \u2014 add files and click Generate.')
        Label(frame, textvariable=self.status_var, fg='#555',
              font=('Arial', 10), wraplength=680).pack(anchor='w', pady=(6, 0))

    # ── File management ───────────────────────────────────────────────────────
    def _refresh_listbox(self):
        self.file_listbox.delete(0, END)
        for i, p in enumerate(self._file_list, 1):
            size_kb = os.path.getsize(p) // 1024
            label = f'[{i:>2}]  {os.path.basename(p)}  ({size_kb} KB)  \u2190  {os.path.dirname(p)}'
            self.file_listbox.insert(END, label)
        n = len(self._file_list)
        self.file_count_var.set(f'{n} / {self.MAX_FILES} files')
        color = '#d97706' if n >= self.MAX_FILES else '#666'
        # update label colour via re-create is awkward; just update text

    def add_files(self):
        remaining = self.MAX_FILES - len(self._file_list)
        if remaining <= 0:
            messagebox.showwarning('Limit reached',
                f'Maximum of {self.MAX_FILES} files already loaded.')
            return
        paths = filedialog.askopenfilenames(
            title=f'Select up to {remaining} CSV / Excel files',
            filetypes=[
                ('CSV / Excel files', '*.csv *.xlsx *.xlsm *.xls'),
                ('CSV', '*.csv'),
                ('Excel', '*.xlsx *.xlsm *.xls'),
                ('All files', '*.*'),
            ]
        )
        if not paths:
            return
        added = 0
        skipped_dup = 0
        skipped_limit = 0
        existing = set(self._file_list)
        for p in paths:
            if len(self._file_list) >= self.MAX_FILES:
                skipped_limit += 1
                continue
            if p in existing:
                skipped_dup += 1
                continue
            self._file_list.append(p)
            existing.add(p)
            added += 1
        self._refresh_listbox()
        parts = [f'{added} file{"s" if added!=1 else ""} added']
        if skipped_dup:   parts.append(f'{skipped_dup} duplicate{"s" if skipped_dup!=1 else ""} skipped')
        if skipped_limit: parts.append(f'{skipped_limit} skipped (limit reached)')
        self.status_var.set(' \u00b7 '.join(parts) + '.')

    def remove_selected(self):
        sel = list(self.file_listbox.curselection())
        if not sel:
            return
        for i in sorted(sel, reverse=True):
            del self._file_list[i]
        self._refresh_listbox()
        self.status_var.set(f'{len(sel)} file{"s" if len(sel)!=1 else ""} removed.')

    def clear_files(self):
        self._file_list.clear()
        self._refresh_listbox()
        self.status_var.set('File list cleared.')

    # ── Output / GGUF pickers ─────────────────────────────────────────────────
    def pick_out(self):
        p = filedialog.asksaveasfilename(
            title='Save HTML dashboard',
            defaultextension='.html',
            filetypes=[('HTML', '*.html')]
        )
        if p: self.out_path.set(p)

    def pick_gguf(self):
        p = filedialog.askopenfilename(
            title='Select GGUF model file',
            filetypes=[('GGUF model', '*.gguf'), ('All files', '*.*')]
        )
        if not p:
            return
        self.gguf_path.set(p)
        self.gguf_label.config(text=os.path.basename(p), fg='#333')
        def _probe():
            ok, msg = gguf_probe(p)
            def _upd():
                self.gguf_status.config(
                    text=f'{"OK" if ok else "Warning"}: {msg}',
                    fg='#22c55e' if ok else '#f59e0b'
                )
            self.root.after(0, _upd)
        threading.Thread(target=_probe, daemon=True).start()

    def clear_gguf(self):
        self.gguf_path.set('')
        self.gguf_label.config(text='No GGUF file selected', fg='#888')
        self.gguf_status.config(text='', fg='#888')
        global _GGUF_MODEL, _GGUF_MODEL_PATH
        _GGUF_MODEL = None
        _GGUF_MODEL_PATH = None

    # ── Run ───────────────────────────────────────────────────────────────────
    def run(self):
        if not self._file_list:
            messagebox.showerror('No files', 'Please add at least one CSV or Excel file.')
            return
        op = self.out_path.get()
        if not op:
            messagebox.showerror('No output', 'Please select an output HTML path.')
            return
        for p in self._file_list:
            if not os.path.exists(p):
                messagebox.showerror('File missing',
                    f'Cannot find:\n{p}\n\nPlease remove it and re-add.')
                return

        self.btn_gen.config(state='disabled')
        self.progress['value'] = 0
        gguf_path = self.gguf_path.get()
        mname = os.path.basename(gguf_path) if gguf_path else ''
        mode = f'TF-IDF + GGUF ({mname})' if gguf_path else 'TF-IDF only'
        n = len(self._file_list)
        self.status_var.set(f'Starting {n} file{"s" if n!=1 else ""} \u2014 {mode}\u2026')

        def on_progress(msg, pct):
            self.root.after(0, lambda: self._update(msg, pct))

        def on_done(n_rec, n_stores, n_files):
            self.root.after(0, lambda: self._done(n_rec, n_stores, n_files, op))

        def on_error(msg):
            self.root.after(0, lambda: self._error(msg))

        threading.Thread(
            target=generate,
            args=(list(self._file_list), op),
            kwargs={'gguf_path': gguf_path, 'on_progress': on_progress,
                    'on_done': on_done, 'on_error': on_error},
            daemon=True
        ).start()

    def _update(self, msg, val):
        if val is not None:
            self.progress['value'] = val
        self.status_var.set(msg)

    def _done(self, n_rec, n_stores, n_files, op):
        self.progress['value'] = 100
        sidecar = sidecar_path(self._file_list[0])
        self.status_var.set(
            f'Done \u2014 {n_rec:,} conversations \u00b7 {n_stores} stores \u00b7 '
            f'{n_files} source file{"s" if n_files!=1 else ""}'
        )
        self.btn_gen.config(state='normal')
        messagebox.showinfo('Done',
            f'Dashboard v26 generated!\n\n'
            f'Source files:  {n_files}\n'
            f'Conversations: {n_rec:,}\n'
            f'Stores mapped: {n_stores}\n\n'
            f'Cluster sidecar: {sidecar}\n\n'
            f'Dashboard: {op}')

    def _error(self, msg):
        self.progress['value'] = 0
        self.status_var.set('Error \u2014 see dialog.')
        self.btn_gen.config(state='normal')
        messagebox.showerror('Error', msg)

    def mainloop(self):
        self.root.mainloop()

if __name__ == '__main__':
    App().mainloop()
