"""Independent complete-source review; no Lean/native/accepted-provider execution."""
import hashlib,json,re,sys
from pathlib import Path
I=json.loads(Path(sys.argv[1]).read_text());S,A,P,B,R,U=(I[k] for k in ("source","audit","plan","baseline","api","suppliers"));C=[]
def ck(n,v,e=None):C.append(dict(name=n,ok=bool(v),evidence=e))
def flat(s):return re.sub(r"\s+","",s)
def exact(s,p):return len(s.encode())==p["bytes"] and hashlib.sha256(s.encode()).hexdigest()==p["sha256"]
for role,body in (("source",S),("audit",A)):ck("complete "+role,exact(body,P["target"][role]))
ck("125 literal accepted rows",len(P["providers"])==125 and all(v==B["providers"][k] for k,v in P["providers"].items()))
ck("zero pending parents",P["pending_provider_count"]==0 and not P.get("pending_providers"))
order={k:i for i,k in enumerate(P["topological_order"])}
ck("closed acyclic126 nodes",len(order)==len(P["graph"])==126 and all(not d.startswith("P196.") or d in order and order[d]<order[k] for k,ds in P["graph"].items() for d in ds))
seen=set()
def visit(k):
    if k in seen:return
    seen.add(k)
    for d in P["graph"].get(k,[]):
        if d.startswith("P196."):visit(d)
visit(P["target"]["module"])
ck("all125 providers reachable",len(seen)==126 and all(k in seen for k in P["providers"]))
ck("exact imports",re.findall(r"^import (.+)$",S,re.M)==P["target"]["imports"])
ck("three public theorems zero predicates",len(re.findall(r"^theorem ",S,re.M))==3 and not re.search(r"^def ",S,re.M))
ck("no proof escapes",not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",S))
for e,(w,h,end) in zip(P["target"]["theorem_endpoints"],[(3,"[7,11,10]","columnSum d n 3≤16"),(3,"[15,3,2]","columnSum d n 3≤14"),(4,"[15,3,2,16]","False")]):
    typ="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) "+str(w)+"="+h+") : "+end
    ck("can/head-only "+e["local_name"],flat(e["raw_type"])==flat(typ) and e["header"]+" := by" in S)
    at="example : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) "+str(w)+"="+h+" → "+end+" := _root_."+e["name"]
    ck("full imported assertion "+e["local_name"],flat(at) in flat(A) and "#print axioms "+e["name"] in A and "#print axioms "+e["name"] in S)
for m,b in U.items():ck("full supplier "+m,exact(b,P["providers"][m]["source"]))
ck("18 complete original APIs",len(R["records"])==18 and all(r["header"] in U[r["module"]] and r["whole_declaration"] in U[r["module"]] and exact(r["whole_declaration"],r) for r in R["records"]))
ck("no private helper copies",all(not re.search(r"^private (theorem|def) "+re.escape(r["name"])+r"(?:\s|$)",S,re.M) for r in R["records"] if r["private"]))
ck("correct existing v11 growing mode","actual_seven_high_growing_predecessor\n      t n 11 d room can h0 h1 (Or.inl rfl)" in S and "(hv : v = 11 ∨ v = 16)" in U["P196.Actual196FourteenSourceEighteenOneGrowing"])
ck("original7+4,4+6 balances and boundA6",all(x in S for x in ["growing_source_balance 7 4 1 A a b","growing_source_balance 4 6 a B b c","growing_output_bounds 6 b x C c hb hc hyC hvC"]))
ck("own widths derived",S.count("accepted1532Ten[actual_room_five_of_three]")==2 and "have roomR : 4≤R := by omega" in S)
ck("bound applies to same NG71110 row","actual_seven_eleven_ten_fourth_le_sixteen (t-1) R r canR source" in S)
ck("physical fourth low1/high1","ng_cell] q R 3 1 1" in S and "1=(q 3+carry q (R-4))/10" in S and "columnSum d n 3+10*(carry q 4+1)=" in S)
ck("wrapped D9 not discarded","have sourceLower : 9≤q 3 := by omega" in S and "10≤q 3" not in S)
def ca(x,b):return (x+b)//10
def lo(x,b):return (x+b)%10
g=[]
for a in range(2):
 for b in range(2):
  for c in range(2):
   for D in range(19):
    X,Y=4+9*a,6+9*b
    if ca(16,a)==1 and lo(X,1)+lo(16,a)==11 and ca(X,b)==a and lo(Y,ca(X,1))+lo(X,b)==10 and ca(Y,c)==b:
     g.append(dict(a=a,b=b,c=c,D=D,y=lo(D,ca(Y,ca(X,1)))+lo(Y,c)))
ck("all152 local G71110 rows bounded16",len(g)==152 and all(r["y"]<=16 for r in g),g)
ck("both first and second reflected bits retained",{r["a"] for r in g}=={0,1} and {r["b"] for r in g}=={0,1})
ck("local upper16 with terminal reverse is possible",any(r["y"]==16 and any(ca(r["D"],f)==r["c"] for f in range(2)) for r in g))
rows=[dict(D=D,f=f,low=ca(D,1),y=lo(D,1)+lo(D,f)) for D in range(17) for f in range(2) if ca(D,f)==1]
ck("all15 conditional NG1532 rows bounded14",len(rows)==15 and all(r["y"]<=14 and r["low"]==1 for r in rows),rows)
ck("wrapped D9/f1 emits0",dict(D=9,f=1,low=1,y=0) in rows)
ck("local14 survives",any(r["y"]==14 for r in rows))
bad=[c for c in C if not c["ok"]]
out=dict(schema="p196.bound71110.root-peer.v1",status="REVIEW_FAILED" if bad else "SOURCE_API_PASS_NATIVE_PENDING",checks=C,passed=len(C)-len(bad),failed=len(bad),assessments=[
{"topic":"guard","assessment":"The original seven-high theorem permits11 or16; the exact11 case is used after deriving own width5."},
{"topic":"bound","assessment":"Original balances normalize to4 then6; the output upper bound16 retains both reflected bits. No16,4 exclusion is required."},
{"topic":"same witness","assessment":"1532 uses its SAME NG71110 row with fourth low/high1/1. Wrapped source9 with terminal1 and emitted0 remains."},
{"topic":"scope","assessment":"Two bounds and153216False have canonical/head-only entries. They do not exclude whole1532,6959 or5659."},
{"topic":"review","assessment":"Root independently reached this bound before reading Frontier's Lean text. This distinct full-source/API/cell review is not native acceptance."}],source_edits=0,native_actions=0,accepted_rebuilds=0,accepted_replays=0)
Path(sys.argv[2]).write_text(json.dumps(out,ensure_ascii=False,indent=2)+"\n")
print(json.dumps(dict(status=out["status"],passed=out["passed"],failed=out["failed"],failures=bad)))
sys.exit(bool(bad))

