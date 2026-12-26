"""Read-only source/data verification. No Lean, model, provider, or ref action."""
from pathlib import Path
import hashlib, json, re, sys

ROOT = Path(__file__).resolve().parents[1]
checks = []
def check(label, condition, detail=None):
    checks.append({"check": label, "passed": bool(condition), "detail": detail})
def read(path):
    return (ROOT/path).read_text()
def js(path):
    return json.loads(read(path))
def pin_bytes(b):
    return {"bytes":len(b), "sha256":hashlib.sha256(b).hexdigest(),
            "git_blob_sha1":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def pin(s):
    return pin_bytes(s.encode())
def norm(s):
    return re.sub(r"\s+", "", s)
def imports(s):
    return [v for line in s.splitlines() if line.startswith("import ")
            for v in line[7:].split()]

source = read("draft/OuterElevenFiveNineEighthSecondSupport.lean.txt")
audit = read("draft/FullTypeAudit.lean.txt")
types = js("PUBLIC_TYPES.json")
design = js("PROOF_STRUCTURE.json")
inputs = js("INPUT_BINDINGS38.json")
closure = js("EXACT_SOURCE_CLOSURE.json")
old_inputs = js("reference/prior_first_source/ACCEPTED_INPUTS38.json")
old_manifest = js("reference/prior_first_source/SOURCE_MANIFEST.json")
old_map = {v["path"]:v for v in old_manifest["files"]}
old = read("reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenFiveNineSeventhSupport.lean.txt")
old_name = "actual196_0001000_eleven_five_nine_seventh_support"
name = types["endpoint"].split(".")[-1]
target = types["module"]
old_tel = old.split("theorem "+old_name,1)[1].split(" :\n    FiveNineSeventhSupport",1)[0]
new_suffix = source.split("theorem "+name,1)[1]
new_tel = new_suffix.split(" :\n",1)[0]
audit_tel = audit.split("example",1)[1].split(" :\n",1)[0]
check("original public telescope exact", old_tel == new_tel == audit_tel == types["public_telescope"])
depth=0; binders=[]; start=None
for pos,ch in enumerate(new_tel):
    if ch=="(":
        if depth==0:start=pos
        depth+=1
    elif ch==")":
        depth-=1
        if depth==0:binders.append(new_tel[start:pos+1])
check("19 original binders", len(binders)==19, [b[1:].split(":")[0].strip() for b in binders])
check("16 original premises", sum(b.startswith("(h") for b in binders)==16)
check("one public theorem", re.findall(r"^theorem (\w+)",source,re.M)==[name])
check("17 theorem declarations", len(re.findall(r"^(?:private )?theorem \w+",source,re.M))==17)
check("exact sole accepted import", imports(source)==inputs["direct_imports"]==["P196.Actual196NongrowthAdjacency.OuterElevenFiveNineSeventhSupport"])
check("no First source import", "EighthFirstSupport" not in source)
for option in ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 8000000"]:
    check("unchanged option "+option, "set_option "+option in source and "set_option "+option in old)
check("no untrusted proof shortcuts", not re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|run_tac|run_cmd)\b",source))
check("no Eq.le or Eq.ge projection", not re.search(r"\b\w+\.(le|ge)\b",source.replace("Nat.le","Nat_le")))
check("source pin", pin(source)=={k:types["source"][k] for k in pin(source)})
check("audit pin", pin(audit)=={k:types["audit"][k] for k in pin(audit)})
check("source-only unknown object and axioms", types["current_compiled_object"] is None and types["current_axioms"] is None and types["current_native_acceptance"] is None)
check("branch implication not added premise", "(columnSum d L 6 = 5 →" in source and "hUsix" not in new_tel)

pair = source.split("def SecondEighthPairs (p x q : Nat) : Prop :=\n",1)[1].split("\n\ndef ",1)[0].strip()
port = source.split("def SecondEighthPorts (p a b c v d : Nat) : Prop :=\n",1)[1].split("\n\nprivate theorem",1)[0].strip()
def substitute(s, args):
    return re.sub(r"\b[a-z]\b", lambda m:args.get(m.group(),m.group()),s)
pair_literal=substitute(pair,{"p":"Q (columnSum d L) L 6","x":"columnSum d L 7","q":"Q (columnSum d L) L 7"})
port_literal=substitute(port,{"p":"Q (columnSum d L) L 6","a":"carry (columnSum d L) (L - 7)",
    "b":"carry (T (columnSum d L) L) (L - 7)","c":"carry (R (columnSum d L) L) (L - 7)",
    "v":"nextColumns (Q (columnSum d L) L) L 6","d":"carry (Q (columnSum d L) L) (L - 7)"})
conclusion=new_suffix.split(" :\n",1)[1].split(" := by\n",1)[0]
expanded=conclusion.replace(
    "SecondEighthPorts (Q (columnSum d L) L 6)\n"
    "        (carry (columnSum d L) (L - 7)) (carry (T (columnSum d L) L) (L - 7))\n"
    "        (carry (R (columnSum d L) L) (L - 7))\n"
    "        (nextColumns (Q (columnSum d L) L) L 6)\n"
    "        (carry (Q (columnSum d L) L) (L - 7))","("+port_literal+")").replace(
    "SecondEighthPairs (Q (columnSum d L) L 6)\n"
    "        (columnSum d L 7) (Q (columnSum d L) L 7)","("+pair_literal+")")
audit_conclusion=audit.split("example",1)[1].split(" :\n",1)[1].split(" :=\n",1)[0]
check("literal audit independently expands both predicates", norm(expanded)==norm(audit_conclusion))
check("literal audit contains no named predicate", not re.search(r"SecondEighth(Pairs|Ports)",audit))
check("full source type projection", types["full_type"]==new_tel+" :\n"+conclusion)
check("full literal type projection", norm(types["full_literal_type"])==norm(audit_tel+" :\n"+audit_conclusion))

# Parse only the published equality/and/or predicates. This does not evaluate
# any carry transition or rerun the model.
def parse(s):
    tokens=re.findall(r"[A-Za-z_]\w*|\d+|[()=∧∨]",s)
    assert "".join(tokens)==norm(s)
    i=0
    def atom():
        nonlocal i
        if tokens[i]=="(":
            i+=1; x=disj(); assert tokens[i]==")"; i+=1; return x
        v=tokens[i]; assert tokens[i+1]=="="; n=int(tokens[i+2]); i+=3
        return ("eq",v,n)
    def conj():
        nonlocal i
        x=atom()
        while i<len(tokens) and tokens[i]=="∧":
            i+=1;x=("and",x,atom())
        return x
    def disj():
        nonlocal i
        x=conj()
        while i<len(tokens) and tokens[i]=="∨":
            i+=1;x=("or",x,conj())
        return x
    result=disj();assert i==len(tokens);return result
def dnf(a):
    if a[0]=="eq":return [{a[1]:a[2]}]
    if a[0]=="or":return dnf(a[1])+dnf(a[2])
    result=[]
    for x in dnf(a[1]):
        for y in dnf(a[2]):
            assert all(k not in x or x[k]==v for k,v in y.items())
            result.append({**x,**y})
    return result
def eval_pred(a, env):
    if a[0]=="eq":return env[a[1]]==a[2]
    if a[0]=="and":return eval_pred(a[1],env) and eval_pred(a[2],env)
    return eval_pred(a[1],env) or eval_pred(a[2],env)
pa,po=parse(pair),parse(port)
result=js("calculation/RESULT.json")
outcome=js("calculation/OUTCOME.json")
check("one successful bounded Python run", outcome["attempt"]==1 and outcome["returncode"]==0)
check("exact complete result bytes", pin(read("calculation/RESULT.json"))["sha256"]==outcome["stdout_sha256"])
check("exact frozen calculation source", pin(read("calculation/second_port_scalar.py"))["sha256"]==outcome["source_sha256"])
check("all304 rows retained", len(result["rows"])==result["assignment_count"]==304)
row_keys={(r["U7"],*r["cuts_L_minus_8"]) for r in result["rows"]}
check("304 unique bounded independent coordinates", len(row_keys)==304 and all(0<=x<=18 and all(v in (0,1) for v in bits) for x,*bits in row_keys))
survivors=[r for r in result["rows"] if r["survives"]]
check("retained117 survivors", len(survivors)==result["survivor_count"]==117)
triples=sorted({(r["Q6"],r["U7"],r["Q7"]) for r in survivors})
literal_triples=sorted((d["p"],d["x"],d["q"]) for d in dnf(pa))
check("all61 literal triples exact", triples==[tuple(t) for t in result["triples"]]==literal_triples and len(triples)==61)
check("five literal port alternatives",len(dnf(po))==5)
for n,r in enumerate(survivors):
    a,b,c=r["cuts_L_minus_7_UTR"]
    env={"p":r["Q6"],"x":r["U7"],"q":r["Q7"],"a":a,"b":b,"c":c,"v":r["B6"],"d":r["Q_high7"]}
    check("retained survivor support "+str(n),eval_pred(pa,env) and eval_pred(po,env))
check("no old model rerun", result["old96_reexecuted"] is False and result["old14592_reexecuted"] is False and outcome["old96_reruns"]==outcome["old14592_reruns"]==0)
check("no proof or provider execution", outcome["Lean_compiler_checker_processes"]==0 and outcome["provider_or_ref_operations"]==0)
check("both same-row compatibility hypotheses in scalar proof", "(hCompatible5 : Compatible 14 v)" in source and "(hCompatible6 : Compatible v w)" in source)
check("four bits and19 x branches",source.count("all_goals rcases bit_cases")==6 and "rcases digit_cases x hx with "+" | ".join(["rfl"]*19) in source)
physical=source.split("private theorem physical_second_eighth",1)[1].split("theorem "+name,1)[0]
public=new_suffix.split(" := by\n",1)[1]
check("no omega in physical or public proof", not re.search(r"\bomega\b",physical+public))
check("ground scalar leaf simp", "all_goals simp_all [SecondEighthPorts, SecondEighthPairs, Compatible, labelClass]" in source)

reuse=js("EXACT_CANONICAL_REUSE.json")
cur=reuse["old_body"]
check("canonical original exact accepted substring",cur in old)
for n,r in enumerate(reuse["ordered_replacements"]):
    check("unique canonical edit "+str(n),cur.count(r["before"])==1)
    cur=cur.replace(r["before"],r["after"],1)
check("canonical exact forward",cur==reuse["new_body"] and cur in source)
inv=cur
for r in reversed(reuse["ordered_replacements"]):
    if r["after"]:inv=inv.replace(r["after"],r["before"],1)
    else:inv=inv.replace("  have hcompat :=",r["before"]+"  have hcompat :=",1)
check("canonical exact inverse",inv==reuse["old_body"])
check("same canonical transport called at5and6", "hpal 5 hi5" in source and "hpal 6 hi6" in source)

for key in ["original37_manifest","original37_records","original37_providers","additional_accepted_component","accepted_graph","original_runtime_inventory","original_runtime"]:
    check("accepted38 authority unchanged "+key,inputs[key]==old_inputs[key])
old37=js("reference/original37/accepted_imports.json")
rows=old37["imports"]+[inputs["additional_accepted_component"]]
check("38 unique accepted records",len(rows)==len({r["module"] for r in rows})==38)
for row in rows:
    module=row["module"];path="reference/accepted_sources/"+module.replace(".","/")+".lean.txt"
    text=read(path)
    check("accepted source identity "+module,pin(text)["bytes"]==row["source"]["bytes"] and pin(text)["sha256"]==row["source"]["sha256"])
    check("accepted actual imports "+module,imports(text)==inputs["accepted_graph"][module]==row["imports"])
    check("accepted object identity specified "+module,isinstance(row["object"]["sha256"],str) and len(row["object"]["sha256"])==64 and row["object"]["bytes"]>0)
check("new graph39/68/5",closure["project_nodes"]==39 and closure["project_edges"]==68 and closure["Std_edges"]==5)
check("no missing cycle unreachable",not closure["missing"] and not closure["cycles"] and not closure["unreachable"])
check("new target graph exact import",closure["graph"][target]==imports(source))
check("source-only restoration pending",inputs["pending_current_restoration"] is True and not inputs["enabled"])
for path in sorted(p.relative_to(ROOT).as_posix() for p in (ROOT/"reference").rglob("*") if p.is_file() and "prior_first_source" not in p.parts):
    p=pin(read(path));e=old_map[path]
    check("complete immutable reference "+path,all(p[k]==e[k] for k in p))
for provider in js("API_BINDINGS.json")["apis"]:
    body=read(provider["file"])
    check("API full source pin "+provider["module"],pin(body)==provider["source_pin"])
    for h in provider["headers"]:
        check("API exact header "+provider["module"]+"."+h["name"],h["header"] in body)
o=js("reference/accepted_seventh/OUTCOME.json");r=js("reference/accepted_seventh/run.json")
check("genuine Seventh original acceptance",o["status"]=="ACCEPTED_EXACT_ONE_ENDPOINT" and r["status"]=="passed")
check("all3 original Seventh stages",len(r["stages"])==3 and all(x["returncode"]==0 and x["status"]=="passed" for x in r["stages"]))
check("new additional source/object equal actual target",r["targets"][0]["source_sha256"]==rows[-1]["source"]["sha256"] and r["targets"][0]["object_sha256"]==rows[-1]["object"]["sha256"])
check("trace/key nulls preserved",rows[-1]["trace"] is None and rows[-1]["canonical_replay_key"] is None and r["targets"][0]["trace_sha256"] is None and r["targets"][0]["canonical_replay_key"] is None)
check("old full runtime5151 preserved as data",inputs["original_runtime_inventory"]["actual_entries"]==5151)
lost=js("reference/prior_first_source/MODEL_OBSERVATIONS.json")
check("old lost extension remains unknown",lost["original_complete_body_retained"] is False and lost["original_sha256"] is None and lost["computation_reruns_by_author"]==0)

file_rows=[]
for p in sorted(ROOT.rglob("*")):
    if p.is_file() and p.name not in ("AUTHOR_CHECKS.json","SOURCE_MANIFEST.json"):
        b=p.read_bytes();file_rows.append({"path":p.relative_to(ROOT).as_posix(),**pin_bytes(b),"mode":oct(p.stat().st_mode&0o777)})
report={"schema":1,"status":"AUTHOR_STATIC_SOURCE_DATA_CHECKS_ONLY","independent_review":False,
        "checks":checks,"passed":sum(x["passed"] for x in checks),
        "failed":[x for x in checks if not x["passed"]],"files":file_rows,
        "Lean_or_checker_execution":0,"model_reexecution":0,"provider_or_ref_actions":0,
        "qualification":"This validates text, retained data and closure. It is not a Lean elaboration, kernel check, independent source review, current input restoration or native acceptance."}
(ROOT/"AUTHOR_CHECKS.json").write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps({"passed":report["passed"],"failed":report["failed"],"files":len(file_rows),"source":pin(source),"audit":pin(audit)},ensure_ascii=False))
sys.exit(1 if report["failed"] else 0)
