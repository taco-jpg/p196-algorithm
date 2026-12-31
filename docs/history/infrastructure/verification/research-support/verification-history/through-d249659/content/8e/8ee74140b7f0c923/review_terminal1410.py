"""Independent full4 terminal141049/56514 source/API/carry review; no native action."""
import hashlib,json,re,sys
from pathlib import Path
I=json.loads(Path(sys.argv[1]).read_text())
S,A,P,Q,U,PAR,R=(I[x] for x in ("sources","audits","plan","qualified_union","suppliers","parents","api"))
C=[]
def ck(n,v,e=None):C.append(dict(name=n,ok=bool(v),evidence=e))
def flat(x):return re.sub(r"\s+","",x)
def exact(b,p):return len(b.encode())==p["bytes"] and hashlib.sha256(b.encode()).hexdigest()==p["sha256"]
ck("143 literal accepted rows",P["providers"]==Q["providers"] and len(P["providers"])==143)
ck("five pending parents not accepted",len(P["pending_providers"])==5 and not any(v.get("accepted_object") or v.get("object") for v in P["pending_providers"].values()))
order={k:i for i,k in enumerate(P["topological_order"])}
ck("closed acyclic150-node graph",len(order)==len(P["graph"])==150 and all(not d.startswith("P196.") or d in order and order[d]<order[k] for k,ds in P["graph"].items() for d in ds))
for i,t in enumerate(P["targets"]):
    for role,b in (("source",S[i]),("audit",A[i])):ck("full "+t["module"]+" "+role,exact(b,t[role]))
    ck("exact imports "+t["module"],re.findall(r"^import (.+)$",S[i],re.M)==t["imports"])
    ck("all public declarations counted "+t["module"],len(re.findall(r"^theorem ",S[i],re.M))==t["full_theorem_count"] and not re.search(r"^def ",S[i],re.M))
    ck("no proof escape "+t["module"],not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",S[i]))
    seen=set()
    def visit(k):
        if k in seen:return
        seen.add(k)
        for d in P["graph"].get(k,[]):
            if d.startswith("P196."):visit(d)
    visit(t["module"]);decl=P["per_target_closures"][t["module"]]
    ck("exact reachable closure "+t["module"],seen==set(decl["modules"]) and len(seen)==decl["node_count"] and len(seen&set(P["providers"]))==decl["accepted_provider_count"] and len(seen&set(P["pending_providers"]))==decl["pending_provider_count"])
    for e in t["theorem_endpoints"]:
        h="["+",".join(map(str,e["head"]))+"]"
        typ="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4="+h+") : False"
        ck("exact can/head-only type "+e["local_name"],flat(e["raw_type"])==flat(typ) and e["header"]+" := by" in S[i])
        full="example : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4="+h+" → False := _root_."+e["name"]
        ck("full imported assertion "+e["local_name"],flat(full) in flat(A[i]) and "#print axioms "+e["name"] in A[i] and "#print axioms "+e["name"] in S[i])
for n,b in PAR.items():ck("exact pending parent "+n,exact(b,P["pending_providers"][n]["source"]))
for n,b in U.items():ck("exact consulted accepted source "+n,exact(b,P["providers"][n]["source"]))
ck("all26 API bodies match full original sources",len(R["records"])==26 and all(r["header"] in U[r["module"]] and r["whole_declaration"] in U[r["module"]] and exact(r["whole_declaration"],r) for r in R["records"]))
ck("no copied private helpers",all(not re.search(r"^private (theorem|def) "+re.escape(r["name"])+r"(?:\s|$)",S[0],re.M) for r in R["records"] if r["private"]))
critical={
"3121011 original plus-nine force a1":["accepted141049Last[growing_plus_nine_balance]","have bad := (zero a0).1","growing_source_balance 9 1 1 B b c"],
"3121011 NG same row1616 guard":["three_twelve_nongrowing_prefix 10 _ no","actual_width_four_positive (t-1) R r","actual_one_large_impossible (t-1) R r oldClock"],
"3121011 G same12181 parent":["actual_twelve_eighteen_small_impossible\n      (t-1) R 1 r (by decide) canR source"],
"7524 nongrowing mode uses existing API":["small_second_three_mode\n      7 5 2","actual_three_twelve_ten_eleven_impossible (t-1) R r canR source"],
"141049 nongrowth exact neutral9 cell":["ng_zero_zero_nine_bit] (q 3) _ _ 1","actual_seven_five_two_four_impossible (t-1) R r canR source"]}
for n,ss in critical.items():ck(n,all(s in S[0] for s in ss))
ck("thin caller fixes original selected k1", "previous_five_six_five_selected\n      t n 1 d (by decide) can" in S[1])
ck("thin destructuring matches original whole predicate order", all(x in S[1] for x in ["_bit,_current,_head,_room,_clock,r,R,_f,canR,_adR,_width","_roomR,_oldClock,_wideR,_wideN,_corner,_next,_maps,_one,source,_rest"]) and all(x in PAR["P196.Direct196Overflow.BFiveSixFiveSelectedReturn"] for x in ["(k=1 → 9≤R) ∧ (k=1 → 10≤n) ∧ (R=8 → f=0)","wordPrefix (columnSum r R) 4=[14,10,4,5+4*k]"]))
ck("thin applies terminal to same canonical r/R", "actual_fourteen_ten_four_nine_impossible\n    (t-1) R r canR same" in S[1])
def ca(x,b):return (x+b)//10
def lo(x,b):return (x+b)%10
def cells(v,g=False):
    rows=[dict(q=[v[0]+9] if g else [],l=int(g),h=int(g))]
    for y in v[int(g):]:
        new=[]
        for r in rows:
            for x in range(19):
                for b in range(2):
                    prev=r["q"][-1] if g else x
                    if ca(prev,b)==r["h"] and lo(x,r["l"])+lo(prev,b)==y:new.append(dict(q=r["q"]+[x],l=ca(x,r["l"]),h=b))
        rows=new
    return rows
ng312=cells([3,12,10,11]);g312=cells([3,12,10,11],True)
ck("NG3121011 all sources start1,16",bool(ng312) and all(r["q"][:2]==[1,16] for r in ng312),ng312)
ck("G3121011 all sources start12,18,1",bool(g312) and all(r["q"][:3]==[12,18,1] for r in g312),g312)
n752=cells([7,5,2,4]);n1410=cells([14,10,4,9])
ck("NG7524 unique3121011",len(n752)==1 and n752[0]["q"]==[3,12,10,11],n752)
ck("NG141049 unique7524",len(n1410)==1 and n1410[0]["q"]==[7,5,2,4],n1410)
ck("G7524 empty by original cells",not cells([7,5,2,4],True))
assessments=[
{"topic":"public scope","assessment":"All four public exclusions retain only actual Canonical and exact head4 premises. The core derives width>=5; the thin result uses the whole previously selected history."},
{"topic":"3121011 modes","assessment":"The NG predecessor shares the original canonical row and has head1,16; its own positive clock is derived before the accepted outer-one bound. The G plus-nine equality forces source second18, and the fourth11 prevents source third10, leaving head12,18,1."},
{"topic":"source chain","assessment":"The exact physical inverse chain is141049 ->7524 ->3121011. The neutral output9 uses low0/high0 and source4, not an unrelated nine inverse."},
{"topic":"same selected565 witness","assessment":"The thin k1 specialization preserves the original r/R and canonical witness, including all intervening width/map fields, before selecting head141049. It creates no fresh predecessor."},
{"topic":"dependency status","assessment":"The core needs129 accepted providers plus pending3410. The thin result needs all143 accepted providers and five pending parents plus the core. No pending source is promoted to acceptance."},
{"topic":"verification limit","assessment":"Complete text/API/type and independent scalar cells were checked. Source-only review does not imply successful Lean elaboration, object replay or imported audit."}]
bad=[r for r in C if not r["ok"]]
out=dict(schema="p196.terminal141049.root-peer.v1",status="REVIEW_FAILED" if bad else "SOURCE_API_PASS_NATIVE_PENDING",checks=C,passed=len(C)-len(bad),failed=len(bad),assessments=assessments,source_edits=0,native_actions=0,accepted_rebuilds=0,accepted_replays=0)
Path(sys.argv[2]).write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n")
print(json.dumps(dict(status=out["status"],passed=out["passed"],failed=out["failed"],failures=bad)))
sys.exit(bool(bad))

