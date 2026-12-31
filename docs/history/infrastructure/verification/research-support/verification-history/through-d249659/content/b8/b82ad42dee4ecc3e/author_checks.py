from pathlib import Path
import json,re,hashlib
BASE=Path("/workspace/library-files/p196-root98-six-fourteen-fifteen-boundary-source-5c8c105226cc")
checks=[]
def check(name,condition,detail=""):
 checks.append({"name":name,"pass":bool(condition),"detail":detail})
def text(rel):return (BASE/rel).read_text()
def header(source,name):
 start=source.index("theorem "+name)+len("theorem "+name)
 return source[start:source.index(" := by",start)].strip()
def definition(source,name):
 start=source.index("def "+name)
 end=source.index("\n\n",start)
 return source[start:end].strip()
def rhs(decl):return decl.split(":=",1)[1].strip()
def pin(path):
 b=path.read_bytes()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
         "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
core=text("source/BSixFourteenFifteenBoundary.lean")
thin=text("source/BThirteenNineElevenBoundary.lean")
old61415=text("reference/61415/source.lean")
old13911=text("reference/13911/source.lean")
plan=json.loads(text("dependency_plan.json"))
types=json.loads(text("public_types.json"))

core_parts=["header","scalar","width377","width7147","family_predicate","family_refine","main_predicate","main_refine","footer"]
assembled="\n".join(text("fragments/core_"+p+".txt") for p in core_parts).rstrip()+"\n"
check("complete core fragment assembly",assembled==core)
assembled="\n".join(text("fragments/"+p+".txt") for p in ["thin_header","thin_predicate","thin_proof","thin_footer"]).rstrip()+"\n"
check("complete thin fragment assembly",assembled==thin)

for target in plan["targets"]:
 src=text(target["source"]["path"]);audit=text(target["audit"]["path"])
 for label in ["source","audit"]:
  check(target["module"]+" "+label+" identity",all(pin(BASE/target[label]["path"])[k]==target[label][k] for k in ["bytes","sha256","git_blob"]))
 check(target["module"]+" imports",re.findall(r"^import\s+(\S+)",src,re.M)==target["imports"])
 metadata=next(m for m in types["modules"] if m["module"]==target["module"])
 ns=target["module"].removeprefix("P196.")
 names=[]
 for declaration in metadata["theorems"]:
  name=declaration["name"].rsplit(".",1)[1];names.append(name)
  h=header(src,name)
  check(name+" complete original header",h==declaration["header"])
  args=re.sub(r"\((history|room|low|far|can|head)\s*:",r"(_\1 :",declaration["arguments"])
  expected="example : ∀ "+args+",\n    "+declaration["result"]+" :=\n  "+declaration["name"]
  check(name+" complete full type audit",expected in audit)
 for declaration in metadata["predicates"]:
  name=declaration["name"].rsplit(".",1)[1];names.append(name)
  d=definition(src,name)
  check(name+" entire definition literal",d==declaration["definition"].strip())
  check(name+" expanded rfl body",rhs(d) in audit and ") := rfl" in audit)
  check(name+" anonymous full signature",("#check ("+declaration["name"]+" : "+declaration["signature"]+")") in audit)
 check(target["module"]+" source all endpoint prints",set(re.findall(r"^#print axioms (\S+)",src,re.M))=={ns+"."+n for n in names})
 check(target["module"]+" audit all endpoint prints",set(re.findall(r"^#print axioms (\S+)",audit,re.M))=={ns+"."+n for n in names})
 check(target["module"]+" exact theorem count",len(re.findall(r"^theorem ",src,re.M))==target["public_theorems"])
 check(target["module"]+" exact predicate count",len(re.findall(r"^def ",src,re.M))==target["predicates"])
 for word in ["sorry","admit","native_decide","by_contra","unsafe"]:
  check(target["module"]+" absent forbidden source token "+word,re.search(r"\b"+word+r"\b",src) is None)
 check(target["module"]+" audit namespace opened","open "+ns in audit)
 check(target["module"]+" all generic helper imports inherited","mkPrivateNameCore" not in src)
 check(target["module"]+" no predecessor selection","previous_columns" not in src)

new_main=definition(core,"SixFourteenFifteenBoundaryAt")
old_main=definition(old61415,"SixFourteenFifteenEarlierAt")
old_main_body=old_main[old_main.index("    Canonical",old_main.index("∃")):]
inserted=new_main.split("    (\n",1)[1].rsplit("\n    ) ∧ 8≤R",1)[0]
check("main entire selected body inverse",inserted==old_main_body)
check("main original current bounds retained","7≤n ∧ 5≤t ∧ 8≤n ∧ 10≤t" in new_main)
check("main growing strict bound appended","carry (columnSum r R) R=1 → 9≤R ∧ 10≤n ∧ 13≤t" in new_main)
check("main whole old body returned unchanged","body,bounds.1,bounds.2.2.2" in core)
check("family whole supplied history retained","exact ⟨history,by omega,by omega,by omega⟩" in core)
check("main old return called once",core.count("BSixFourteenFifteenReturn.previous_six_fourteen_fifteen ")==1)

new_outer=definition(thin,"ThirteenNineElevenBoundaryAt")
old_outer=definition(old13911,"ThirteenNineElevenEarlierAt")
old_outer_body=old_outer[old_outer.index("    Canonical",old_outer.index("∃")):]
inserted_outer=new_outer.split("    (\n",1)[1].rsplit("\n    ) ∧ BSixFourteenFifteenBoundary",1)[0]
check("13911 entire selected body inverse",inserted_outer==old_outer_body)
check("13911 original current bounds retained","7≤n ∧ 4≤t ∧ 8≤n ∧ 11≤t" in new_outer)
check("13911 exact SAME r/R boundary application","(t-1) R r (by omega) canR source" in thin)
check("13911 new return called once",thin.count("BSixFourteenFifteenBoundary.previous_six_fourteen_fifteen_boundary")==1)
check("13911 old return called once",thin.count("BThirteenNineElevenReturn.previous_thirteen_nine_eleven ")==1)
check("13911 original fourth9 corner equation retained","SevenColumn.carry (columnSum r R 3) c=0" in new_outer)
check("13911 complete old body returned","r,R,l,c,body,boundary" in thin)
check("accepted numeric width API used directly",core.count("DecimalWidthGrowth.numeric196_width_bounds")==2)
check("closed new scalar only",re.findall(r"^private theorem (\S+)",core,re.M)==["seven_middle_lt_ten"])
check("coefficient bound matches Admissible","(bound : E≤18)" in core)
check("all explicit bit alternatives retained","show v=0 ∨ v=1" in core and "show w=0 ∨ w=1" in core and "order : v≤w" in core)
check("both rejected7147 widths considered","show n=7 ∨ n=8" in core)
check("width8 same-current reflection used","have reflected := ad.2.2.2.1 3" in core)
check("width8 source actual carry link retained","_=(columnSum s K 3+v)/10 := rfl" in core)
check("current carry5 contradiction retained","show n-3=5 by omega,ownLow5" in core)
check("no generic subst ambiguity",re.search(r"^\s*subst\b",core,re.M) is None)

old_plan0=json.loads(text("reference/61415/dependency_plan.json"))
old_plan1=json.loads(text("reference/13911/dependency_plan.json"))
for name,row in old_plan1["providers"].items():
 check("literal13911 provider record "+name,plan["accepted_providers"][name]==row)
for name,row in old_plan0["providers"].items():
 for part in ["source","object"]:
  check("61415 shared identity "+name+" "+part,plan["accepted_providers"][name][part]["sha256"]==row[part]["sha256"])
for name,row in plan["pending_parents"].items():
 check("pending parent not accepted "+name,name not in plan["accepted_providers"] and row["status"]=="SOURCE_ONLY_PARENT_NATIVE_PENDING_AT_FREEZE")
 check("pending parent source exact "+name,all(pin(BASE/row["source"]["path"])[k]==row["source"][k] for k in ["bytes","sha256","git_blob"]))
 check("pending parent audit exact "+name,all(pin(BASE/row["audit"]["path"])[k]==row["audit"][k] for k in ["bytes","sha256","git_blob"]))
check("complete graph129",len(plan["graph"])==129)
check("accepted125 pending2 new2 separate",plan["accepted_provider_count"]==125 and plan["pending_parent_count"]==2 and plan["new_target_count"]==2)
check("core exact99+1pending+1new",[(c["accepted_provider_count"],c["pending_parent_count"],c["new_target_count"],c["p196_nodes"]) for c in plan["contexts"]]==[(99,1,1,101),(125,2,2,129)])
check("standard roots exact",all(c["standard_imports"]==["Lean","Std"] for c in plan["contexts"]))
for row in json.loads(text("reference_manifest.json")):
 check("reference exact "+row["path"],all(pin(BASE/row["path"])[k]==row[k] for k in ["bytes","sha256","git_blob"]))
passed=sum(x["pass"] for x in checks);failed=len(checks)-passed
report={"schema":"p196-boundary-author-checks-v1","status":"AUTHOR_SOURCE_CHECKS_ONLY_NATIVE_PENDING",
 "passed":passed,"failed":failed,"checks":checks,
 "qualification":"Executed static identity/API/body/scope checks. No independent review, Lean, native, checker, finite transition query, object read, provider rebuild or replay.",
 "actions":{"native":0,"checker":0,"transition_queries":0,"object_reads":0,"provider_replays":0,"restorations":0}}
(BASE/"author_checks.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"passed":passed,"failed":failed,"findings":[x for x in checks if not x["pass"]]},ensure_ascii=False))
assert failed==0
