"""Review frozen full5 source, exact accepted closure, types, APIs and original cells.
No Lean process, native replay or accepted-provider build is performed.
"""
import hashlib,json,re,sys
from pathlib import Path
I=json.loads(Path(sys.argv[1]).read_text())
S,A,P,Q,U,R=(I[x] for x in ("source","audit","plan","qualified_union","suppliers","reuse"))
C=[]
def ck(name,ok,evidence=None): C.append(dict(name=name,ok=bool(ok),evidence=evidence))
def flat(s): return re.sub(r"\s+","",s)
def exact(s,p): return len(s.encode())==p["bytes"] and hashlib.sha256(s.encode()).hexdigest()==p["sha256"]
for role,b in (("source",S),("audit",A)): ck("exact full "+role,exact(b,P["target"][role]))
ck("129 literal accepted provider rows",len(P["providers"])==129 and all(v==Q["providers"][k] for k,v in P["providers"].items()))
ck("zero pending parents",P["pending_provider_count"]==0 and not P.get("pending_providers"))
order={k:i for i,k in enumerate(P["topological_order"])}
ck("closed acyclic130-node graph",len(order)==len(P["graph"])==130 and all(not d.startswith("P196.") or d in order and order[d]<order[k] for k,ds in P["graph"].items() for d in ds))
seen=set()
def visit(k):
    if k in seen:return
    seen.add(k)
    for d in P["graph"].get(k,[]):
        if d.startswith("P196."):visit(d)
visit(P["target"]["module"])
ck("all129 providers reachable",len(seen)==130 and all(k in seen for k in P["providers"]))
ck("exact direct imports",re.findall(r"^import (.+)$",S,re.M)==P["target"]["imports"])
for m,b in U.items():ck("complete accepted source "+m,exact(b,P["providers"][m]["source"]))
ck("five public theorems zero predicates",len(re.findall(r"^theorem ",S,re.M))==P["target"]["full_theorem_count"]==5 and not re.search(r"^def ",S,re.M) and P["target"]["definition_count"]==0)
ck("no proof escape",not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide)\b",S))
specs=[("actual_six_five_nine_fourth_ge_nine","[6,5,9]","9≤columnSum d n 3"),("actual_twelve_ten_eighteen_fourth_eq_eighteen","[12,10,18]","columnSum d n 3=18"),("actual_three_four_ten_fourth_eq_eighteen","[3,4,10]","columnSum d n 3=18"),("actual_six_nine_zero_impossible","[6,9,0]","False"),("actual_twelve_eighteen_small_impossible","[12,18,v]","False")]
for i,(name,head,end) in enumerate(specs):
    family=i==4
    bind="(t n v : Nat) (d : Nat → Nat) (bit : v<2)" if family else "(t n : Nat) (d : Nat → Nat)"
    typ=bind+" (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3="+head+") : "+end
    t=P["target"]["theorem_endpoints"][i]; full="Direct196Overflow.BThreeFourTenSaturated."+name
    ck("full public scope "+name,t["name"]==full and flat(t["raw_type"])==flat(typ) and flat("theorem "+name+typ+" := by") in flat(S))
    bind="(t n v : Nat) (d : Nat → Nat), v<2 →" if family else "(t n : Nat) (d : Nat → Nat),"
    assertion="example : ∀ "+bind+" Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3="+head+" → "+end+" := _root_."+full
    ck("full imported assertion "+name,flat(assertion) in flat(A) and "#print axioms "+full in A and "#print axioms "+full in S)
ck("24 exact supplier declarations",len(R["entries"])==24 and all(r["raw_declaration_header"] in U[r["module"]] and r["name"] in S for r in R["entries"]))
priv=[r for r in R["entries"] if r["private"]]
ck("10 private utilities reused without body copies",len(priv)==10 and all("["+r["name"]+"]" in S and not re.search("^private theorem "+re.escape(r["name"])+r"(?:\s|$)",S,re.M) for r in priv))
critical={
"659 own-width guard":["have center := adN.2.2.2.2 2","have third : columnSum d n 2=9","have roomR : 5≤R := by omega"],
"659 accepted same-row32":["actual196_three_two_impossible\n        (t-1) R r canR roomR q0 q1"],
"659 accepted first-cell and wrapped lower bound":["accepted3410M203[growing_six_five_second]","change v=(C+1)%10+9 at hvC"],
"121018 same-row lower bound":["actual_six_five_nine_fourth_ge_nine (t-1) R r canR source","have q3 : q 3=9 := by omega"],
"3410 width5 boundary":["actual_three_even_growing_predecessor\n        t n 4 10 d","have four : R=4 := by omega","simpa only [four,Nat.reduceSub] using reflected.symm","simpa only [four,Nat.reduceSub] using low2","t n d can room first second"],
"3410 same-row M203 saturation":["actual_twelve_ten_eighteen_fourth_eq_eighteen\n    (t-1) R r canR source","rw [fourth] at reverse","rw [fourth,selected.2,c1] at emit3"],
"690 accepted growing bounds":["growing_source_balance 6 3 1 A a b","growing_output_bounds 3 a 0 B b"],
"690 correct neutral9 and fourth ports":["ng_zero_zero_nine_bit] (q 1) _ _ 1","ng_zero_one_zero] (q 2)","ng_cell] q R 3 1 0","actual_three_four_ten_fourth_eq_eighteen (t-1) R r canR source"],
"small1218 both source inverses":["show v=0 ∨ v=1 by omega","ng_zero_zero_zero] (q 2)","(q 2) 0 0 1 _ _ cell2","exact actual_six_nine_zero_impossible (t-1) R r canR source"]}
for n,parts in critical.items():ck(n,all(p in S for p in parts))
def carry(x,b):return (x+b)//10
def low(x,b):return (x+b)%10
def cells(prefix,grow=False):
    rows=[dict(q=[prefix[0]+9] if grow else [],lo=int(grow),hi=int(grow))]
    for y in prefix[int(grow):]:
        out=[]
        for r in rows:
            for x in range(19):
                for b in range(2):
                    prev=r["q"][-1] if grow else x
                    if carry(prev,b)==r["hi"] and low(x,r["lo"])+low(prev,b)==y:
                        out.append(dict(q=r["q"]+[x],lo=carry(x,r["lo"]),hi=b))
        rows=out
    return rows
ng659=cells([6,5,9]);g659=[dict(r,v=v) for v in range(19) for r in cells([6,5,9,v],True)]
ck("NG659 source32",bool(ng659) and all(r["q"][:2]==[3,2] for r in ng659),ng659)
ck("G659 bound includes wrapped9",len(g659)==19 and all(r["v"]>=9 for r in g659) and any(r["q"][3]==9 and r["v"]==9 for r in g659),g659)
p1210=cells([12,10,18])
last1210=[dict(q=r["q"]+[d],f=f,y=low(d,r["lo"])+low(d,f)) for r in p1210 for d in range(9,19) for f in range(2) if carry(d,f)==r["hi"]]
ck("NG121018 same659 saturated fourth18",len(p1210)==1 and p1210[0]["q"]==[6,5,9] and len(last1210)==1 and last1210[0]["y"]==18,last1210)
g3410=cells([3,4,10],True)
ck("all G3410 R4 profiles fail reflection",bool(g3410) and all(r["q"][1]!=r["q"][2] for r in g3410),g3410)
center=[dict(a=a,third=2*low(1+9*a,a)) for a in range(2)]
ck("R4 coincident cuts emit2",all(r["third"]==2 for r in center),center)
saturated=[dict(e=e,c=carry(18,e),y=low(18,1)+low(18,carry(18,e))) for e in range(2)]
ck("both terminal M203 bits emit18",all(r["c"]==1 and r["y"]==18 for r in saturated),saturated)
g690=cells([6,9,0],True);ng690=cells([6,9,0])
ck("G690 empty",not g690,g690)
ck("NG690 exact3410 low1 far0",ng690==[dict(q=[3,4,10],lo=1,hi=0)],ng690)
last690=[dict(q=r["q"]+[d],f=f) for r in ng690 for d in range(19) for f in range(2) if carry(d,f)==r["hi"]]
ck("NG690 fourth excludes18",len(last690)==19 and all(r["q"][3]<10 for r in last690),last690)
small=[dict(v=v,rows=cells([12,18,v])) for v in range(2)]
ck("both small1218 select690",all(len(r["rows"])==1 and r["rows"][0]["q"]==[6,9,0] for r in small),small)
failed=[c for c in C if not c["ok"]]
result=dict(schema="p196.three-four-ten.root-peer.v1",status="REVIEW_FAILED" if failed else "SOURCE_API_PASS_NATIVE_PENDING",checks=C,passed=len(C)-len(failed),failed=len(failed),source_author="/root/issue_frontier",reviewer="/root",assessments=[
{"topic":"guards","assessment":"659 excludes width5 by central odd9. 3410 separately excludes width5 by an accepted growing predecessor, R4 reflection and coincident cuts; M203's width6 premise remains unchanged."},
{"topic":"same predecessor","assessment":"All new lower bounds and saturation results apply to the exact canonical row selected by the original relation or M203 profile."},
{"topic":"neutral carries","assessment":"Output9 and18 use distinct original cells. Both M203 final bits survive;690 is excluded,691 is not."},
{"topic":"authority","assessment":"The129-provider subset is literal to the qualified143 union; original M202/M203 qualification is reused without new historical gate claims."},
{"topic":"verification","assessment":"Complete text, APIs and original scalar cells were reviewed; Lean elaboration and native acceptance remain pending."}],source_edits=0,native_actions=0,accepted_rebuilds=0,accepted_replays=0)
Path(sys.argv[2]).write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
print(json.dumps(dict(status=result["status"],passed=result["passed"],failed=result["failed"],failures=failed)))
sys.exit(bool(failed))

