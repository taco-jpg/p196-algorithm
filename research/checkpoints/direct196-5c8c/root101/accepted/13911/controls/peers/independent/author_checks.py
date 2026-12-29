#!/usr/bin/env python3
"""Executed author source/API/identity checks. This never calls Lean or a checker."""
import pathlib,json,re,hashlib
BASE=pathlib.Path(__file__).resolve().parent
def read(p):return (BASE/p).read_text()
def obj(p):return json.loads(read(p))
def pin(text):
 b=text.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
rows=[]
def check(name,ok,detail=None):
 rows.append({"name":name,"passed":bool(ok),**({"detail":detail} if detail is not None else {})})
source=read("source/BThirteenNineElevenReturn.lean");audit=read("audit/BThirteenNineElevenReturn.full1.audit.lean")
plan=obj("dependency_plan.json");api=obj("api_provenance.json")
parents={k:obj("reference/"+k+"/providers.json") for k in ["1399","61414"]}
def header(body,name):
 m=re.search(r"(?m)^(?:private\s+)?(?:theorem|def)\s+"+re.escape(name)+r"\b",body)
 return body[m.start():body.index(":=",m.start())].strip() if m else None
check("source exact frozen primary",pin(source)=={"bytes":10112,"sha256":"7352f991b8c7f58778cb566b47aec70067465bf001a1a00c5bb77852d251ec22","git_blob":"708540db8700e5bac91f6710784e57a43afbf39b"})
check("audit exact frozen primary",pin(audit)=={"bytes":2468,"sha256":"a4a877a23b1b97ce1ce08f0a7224d84a2d774af76133493dbeb329e21ba692e5","git_blob":"6c656c7beac0dcc984bc21acacbeae8549956efe"})
check("exact full1 public theorem",re.findall(r"(?m)^theorem\s+(\w+)",source)==["previous_thirteen_nine_eleven"])
check("exact one predicate",re.findall(r"(?m)^def\s+(\w+)",source)==["ThirteenNineElevenEarlierAt"])
check("only one new private classifier",re.findall(r"(?m)^private theorem\s+(\w+)",source)==["nongrowing_thirteen_nine_eleven_ports"])
for token in [r"\bsorry\b",r"\badmit\b",r"(?m)^axiom\b",r"\bby_contra\b",r"\bnative_decide\b",r"set_option\s+(?:warningAsError|linter\.unusedVariables)\s+false"]:
 check("no prohibited source token "+token,re.search(token,source) is None)
imports=re.findall(r"(?m)^import\s+(.+)$",source)
check("exact direct imports",imports==["Lean","P196.Direct196Overflow.BThirteenNineNineReturn","P196.Direct196Overflow.BSixFourteenFourteenReturn"])
check("exact proposed graph imports",imports==plan["target"]["imports"])
theorem=header(source,"previous_thirteen_nine_eleven")
expected="theorem previous_thirteen_nine_eleven\n    (t n : Nat) (d : Nat → Nat) (room : 4≤n)\n    (can : Canonical (orbit 196 t) d n)\n    (head : wordPrefix (columnSum d n) 3=[13,9,11]) :\n    ThirteenNineElevenEarlierAt t n d"
check("complete entrance scope literal",theorem==expected)
audit_type=audit[audit.index("\nexample")+len("\nexample"):audit.index(" :=",audit.index("\nexample"))].strip()
check("full1 audit type literal",audit_type==theorem[len("theorem previous_thirteen_nine_eleven"):].strip())
check("full theorem application exact","previous_thirteen_nine_eleven t n d room can head" in audit)
check("anonymous predicate signature","#check (ThirteenNineElevenEarlierAt : Nat → Nat → (Nat → Nat) → Prop)" in audit)
pstart=source.index("def ThirteenNineElevenEarlierAt")
pend=source.index("\n/-- A width-four",pstart)
pbody=source[source.index(":=",pstart)+2:pend].strip()
astart=audit.index("ThirteenNineElevenEarlierAt t n d =\n  (")+len("ThirteenNineElevenEarlierAt t n d =\n  (")
abody=audit[astart:audit.index(") := rfl",astart)].strip()
check("entire expanded predicate body literal",pbody==abody)
for endpoint in ["previous_thirteen_nine_eleven","ThirteenNineElevenEarlierAt"]:
 text="#print axioms Direct196Overflow.BThirteenNineElevenReturn."+endpoint
 check("source print "+endpoint,source.count(text)==1)
 check("audit print "+endpoint,audit.count(text)==1)
fragments=["header","aliases","raw","predicate","theorem","footer"]
check("full source fragment assembly","".join(read("fragments/"+x+".txt") for x in fragments)==source)
check("five direct aliases",len(api["private_aliases"])==5 and source.count("mkPrivateNameCore")==5)
for item in api["private_aliases"]:
 key="1399" if item["module"].endswith("BThirteenNineNineReturn") else "61414"
 donor=read("reference/"+key+"/source.lean")
 name=item["private_name"]
 check("accepted private header "+name,header(donor,name)==item["exact_header"])
 macro='macro "'+item["alias"]+'" : term =>\n  pure (mkIdent (mkPrivateNameCore\n    '+chr(96)+item["module"]+'\n    '+chr(96)+item["namespace"]+"."+name+"))"
 check("exact alias names "+name,macro in source)
 check("no generic helper declaration copied "+name,re.search(r"(?m)^(?:private )?(?:def|theorem)\s+"+re.escape(name)+r"\b",source) is None)
for item in api["public_apis"]:
 body=read("reference/api/"+item["module"].split(".")[-1]+".lean")
 check("exact public header "+item["name"],header(body,item["name"])==item["exact_header"])
 check("public declaration qualification "+item["name"],item["exact_header"].startswith("theorem "))
 check("existing public source identity "+item["name"],pin(body)["sha256"]==plan["providers"][item["module"]]["source"]["sha256"])
check("actual predecessor selected exactly once",source.count("\n    actual_nongrowing_four_relation t n")==1)
check("accepted69 applied exactly once on same r",source.count("BSixNineThirdBound.actual_six_nine_third_le_thirteen")==1 and "(t-1) R r (by omega) canR pair" in source)
check("no alternate predecessor API",not re.search(r"\b(?:previous_columns|previous_row|canonical_previous)\b",source))
check("both original raw branches",all(x in source for x in ["wordPrefix q 3=[6,9,15]","wordPrefix q 3=[6,14,15]","Or.inl ⟨source,low2,low3,far3⟩","Or.inr ⟨source,low2,low3,far3⟩"]))
check("unique nonnine inverse applies three times",source.count(":= accepted13911InverseAt")==3)
check("neutral9 API applies once",source.count("rcases accepted13911NineFork")==1)
check("current width4 and5 both treated","show n=4 ∨ n=5 by omega" in source and "ad.2.2.2.1 1" in source and "ad.2.2.2.2 2" in source)
check("retained width6 exact physical clash","have index : R-3=3" in source and "rw [index,low3] at clash" in source)
check("clock on same predecessor","actual_width_five_three (t-1) R r (by omega) canR" in source)
for part in [
"Canonical (orbit 196 t) d n","wordPrefix (columnSum d n) 3=[13,9,11] ∧ 7≤n ∧ 4≤t",
"∃ (r : Nat → Nat) (R l c : Nat)","Canonical (orbit 196 (t-1)) r R",
"Admissible R (columnSum r R)","R=n ∧ 7≤R ∧ 3≤t-1",
"nextWidth (columnSum r R) R=n","(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)",
"carry (columnSum r R) R=0","NoOverflow [13,9,11,columnSum d n 3] (wordPrefix (columnSum r R) 4) 0 0",
"wordPrefix (columnSum r R) 3=[6,14,15]",
"carry (columnSum r R) 1=0","carry (columnSum r R) (R-1)=1",
"carry (columnSum r R) 2=1","carry (columnSum r R) (R-2)=1",
"carry (columnSum r R) 3=1","carry (columnSum r R) (R-3)=0",
"actualState R (columnSum r R) 1=⟨0,0,1,-1,true⟩",
"actualState R (columnSum r R) 2=⟨0,1,1,-1,true⟩",
"actualState R (columnSum r R) 3=⟨0,1,0,-1,true⟩",
"l<2 ∧ c<2","carry (columnSum r R) 4=l","carry (columnSum r R) (R-4)=c",
"l=SevenColumn.carry (columnSum r R 3) 1","SevenColumn.carry (columnSum r R 3) c=0",
"columnSum d n 3=(columnSum r R 3+1)%10+(columnSum r R 3+c)%10",
"actualState R (columnSum r R) 4=⟨0,l,c,-1,true⟩"]:
 check("retained predicate field "+part,part in pbody)
check("no false source-fourth upper8 bound","columnSum r R 3≤8" not in pbody and "q 3≤8" not in source)
check("reverse0 sourced from same far3","reverseRaw.trans far3" in source)
check("fourth complete map and no fourth hypothesis","mapR 3 (by omega)" in source and "columnSum d n 3" not in theorem)
for m,row in parents["1399"]["providers"].items():
 check("literal base provider "+m,plan["providers"].get(m)==row)
for m,row in parents["61414"]["providers"].items():
 check("literal overlap provider "+m,parents["1399"]["providers"].get(m)==row)
for key,name in [("1399","BThirteenNineNineReturn"),("61414","BSixFourteenFourteenReturn")]:
 m="P196.Direct196Overflow."+name;r=obj("reference/"+key+"/accepted.json")[m];out=obj("reference/"+key+"/outcome.json");comp=obj("reference/"+key+"/completion.json")
 check("whole existing accepted record "+name,plan["providers"][m]["original_accepted_record"]==r)
 check("existing original four gates "+name,len(out["actions"])==4 and all(x["exit_code"]==0 and x["status"]=="passed" for x in out["actions"]))
 check("existing completion registry "+name,comp["successful_proof_actions"]==4 and comp["status"]=="SCOPED_RESEARCH_ACCEPTANCE")
 for label in ["source","audit"]:
  check("accepted parent "+label+" "+name,pin(read("reference/"+key+"/"+label+".lean"))=={k:r[label][k] for k in ["bytes","sha256","git_blob"]})
 check("object pin inherited only "+name,plan["providers"][m]["object"]==r["object"] and out["object"]["sha256"]==r["object"]["sha256"])
check("124 provider records",len(plan["providers"])==124 and plan["provider_count"]==124)
check("125 target graph nodes",len(plan["graph"])==125 and plan["graph_count"]==125)
check("Lean Std only standard roots",plan["standard_imports"]==["Lean","Std"])
seen=set();visiting=set();external=set();order=[]
def visit(m):
 if not m.startswith("P196."):external.add(m);return
 if m in seen:return
 assert m in plan["graph"] and m not in visiting
 visiting.add(m)
 for d in plan["graph"][m]:visit(d)
 visiting.remove(m);seen.add(m);order.append(m)
visit("P196.Direct196Overflow.BThirteenNineElevenReturn")
check("exact reachable acyclic closure",seen==set(plan["graph"]) and external=={"Lean","Std"})
check("topological order exact",order==plan["topological_order"])
for m,row in plan["providers"].items():
 check("provider import graph literal "+m,plan["graph"][m]==row["imports"])
check("old historical qualifications preserved",plan["merge"]["historical_rows_modified"]==0)
check("no proof or object action",all(plan[k]==0 for k in ["new_native_actions","provider_replays","provider_object_reads","provider_restorations","transition_queries"]))
result={"schema":"p196-13911-author-static-checks-v1","status":"AUTHOR_SOURCE_CHECKS_ONLY_NATIVE_PENDING",
"passed":sum(x["passed"] for x in rows),"failed":sum(not x["passed"] for x in rows),"checks":rows,
"qualification":"Executed source/API/identity inspection, not Lean elaboration, an independent peer or native acceptance.",
"native_actions":0,"provider_replays":0,"transition_queries":0,"object_reads":0}
(BASE/"author_checks.json").write_text(json.dumps(result,ensure_ascii=False,indent=2)+"\n")
print(json.dumps({k:result[k] for k in ["status","passed","failed","native_actions","provider_replays","transition_queries","object_reads"]}))
if result["failed"]:
 print(json.dumps([x for x in rows if not x["passed"]],ensure_ascii=False,indent=2))
 raise SystemExit(1)

