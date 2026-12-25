#!/usr/bin/env python3
"""Static author checks plus one fixed local arithmetic witness; no Lean execution."""
import ast, hashlib, json, re, shutil, subprocess, sys, tempfile
from pathlib import Path
root = Path(__file__).resolve().parent
files = {p.name: p.read_text(encoding="utf-8") for p in root.iterdir() if p.is_file()}
construction = json.loads(files["CONSTRUCTION.json"])
metadata = json.loads(files["ENDPOINTS.json"])
provenance = json.loads(files["PROVENANCE.json"])
source = files["ElevenSixFourteenUniformNineRun.lean.txt"]
audit = files["ImportedAudit.lean.txt"]
parts = construction["source_parts"]
checks = []
def check(name, condition):
    checks.append({"name": name, "pass": bool(condition)})
    if not condition:
        raise AssertionError(name)
def pin(raw):
    data = raw.encode("utf-8")
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}
module = construction["module"]
check("source reproduces from every exact construction part", "".join(parts) == source)
check("metadata is exactly the construction metadata", construction["metadata"] == metadata)
check("sole project import is ReflectedExitTransport", re.findall(r"^import (.+)$", source, re.M) == ["P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport"])
check("module is uniform generic family", module == "P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun")
check("public endpoint order is full3", metadata["endpoints"] == [module+"."+n for n in ["same_rows_nine_run_step","same_rows_nine_run_or_first_four","local_four_exit_diagram"]])
check("exactly three public theorem declarations", re.findall(r"^theorem (\w+)", source, re.M) == ["same_rows_nine_run_step","same_rows_nine_run_or_first_four","local_four_exit_diagram"])
check("exactly three explicit type examples", len(metadata["type_examples"]) == 3 and all(x.startswith("example") for x in metadata["type_examples"]))
check("every example has its terminal LF", all(x.endswith("\n") for x in metadata["type_examples"]))
check("batched executable audit enum", metadata["audit_layout"] == "batched")
prints = ["#print axioms "+e for e in metadata["endpoints"]]
native = metadata["audit_header"] + "\n".join(metadata["type_examples"]) + "\n" + "\n".join(prints) + "\n"
canonical = metadata["audit_header"] + "\n\n".join(x.rstrip() for x in metadata["type_examples"]) + "\n\n" + "\n".join(prints) + "\n"
check("native batched audit renderer is exact", native == audit)
check("canonical two-LF audit renderer is exact", canonical == audit)
check("three source axiom-print commands remain exact", re.findall(r"^#print axioms (.+)$", source, re.M) == metadata["endpoints"])
check("three audit axiom-print commands remain exact", re.findall(r"^#print axioms (.+)$", audit, re.M) == metadata["endpoints"])
check("full audit expands NineRunState", "NineRunState" not in audit)
check("full audit expands OutgoingNineProfile", "OutgoingNineProfile" not in audit)
check("full audit expands LocalFourExitDiagram", "LocalFourExitDiagram" not in audit)
check("arithmetic phase name is explicitly qualified in audit", module+".alternatingPhase k j" in audit and module+".alternatingPhase k n" in audit)
for key, raw in [("source",source),("audit",audit),("metadata",files["ENDPOINTS.json"])]:
    check(key+" frozen pin matches provenance", pin(raw) == provenance["source_pins"][key])
for name, index in [("back_equation",2),("growth_identity",3),("physical_right_one_nine",4)]:
    expected = next(x for x in provenance["copied_helpers"] if x["name"] == name)
    check(name+" copied helper bytes match their retained identity", pin(parts[index]) == expected["pin"])
    check(name+" occurs exactly once as a private declaration", source.count("private theorem "+name+"\n") + source.count("private theorem "+name+" ") == 1)
check("no unresolved or unchecked proof escape", not re.search(r"\b(sorry|admit|sorryAx|native_decide|unsafe)\b", source))
check("no new axiom declarations", not re.search(r"^\s*axiom\s", source, re.M))
check("no additional tactic import", not re.search(r"^import (Mathlib|Lean)", source, re.M))
check("pinned deterministic options", all(x in source for x in ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]))
check("no new actual196 or orbit premise in generic public API", "Canonical" not in parts[6]+parts[8] and "orbit" not in parts[6]+parts[8])
check("same supplied functions survive finite induction", "(a e u : Nat → Nat)" in parts[6] and "(a e u : Nat → Nat)" in parts[8] and "∃ a" not in parts[8] and "∃ e" not in parts[8])
check("both exact pointwise growth agreements retained", all(x in parts[6] and x in parts[8] for x in ["(hae : ∀ j, j < E → nextColumns a A j = e j)","(heu : ∀ j, j < L → nextColumns e E j = u j)"]))
check("both exact growth terminal bits retained", all(x in parts[6] and x in parts[8] for x in ["(hag : carry a A = 1)","(heg : carry e E = 1)"]))
check("three same outgoing nongrowth bits retained", all(x in parts[6] and x in parts[8] for x in ["(hU0 : carry u L = 0)","(hT0 : carry (nextColumns u L) L = 0)","(hR0 : carry (nextColumns (nextColumns u L) L) L = 0)"]))
check("strict room premise is in A rather than a replacement width", "(hroom : i+1 < A)" in parts[6] and "i+n < A →" in parts[8])
check("one-step result retains the entire outgoing profile", "OutgoingNineProfile u L (i+1) ∧" in parts[6])
check("state closure is conditional on the same next U nine", "(u (i+1) = 9 → NineRunState a e u A E L (i+1) (9-k))" in parts[6])
check("phase scalar keeps actual reflected quotient", "(hback : b = (x+c)/10)" in parts[5])
check("phase scalar keeps exact column-growth balance", "(hbalance : x+b = (9-k)+10*l)" in parts[5])
check("phase scalar splits the actual binary bit only", "have hbCases : b = 0 ∨ b = 1 := by omega" in parts[5])
check("successor previous index is explicitly normalized", "have hprev : (i+1)-1 = i := by omega" in parts[7])
check("incoming interval is explicit before transport", "have heUpper : e (i+1) ≤ 15" in parts[7] and "have heLower : 9 ≤ e (i+1)" in parts[7])
check("same E output identifies U", "have huOutput : u (i+1) = output e (i+1)" in parts[7])
check("nine case closes E value and both next cuts", all(x in parts[7] for x in ["have heNine : e (i+1) = 9","have heLowNext : carry e ((i+1)+1) = 0","have heBackNextOne : carry e (E-((i+1)+1)) = 1"]))
check("finite theorem retains first-exit state", "NineRunState a e u A E L (i+j) (alternatingPhase k j)" in parts[8])
check("finite theorem retains every preceding nine", "(∀ r, r < j → u (i+r+1) = 9)" in parts[8])
check("finite theorem retains profiles through the exit", "(∀ r, r ≤ j → OutgoingNineProfile u L (i+r+1))" in parts[8])
check("no-exit branch retains whole final state", "NineRunState a e u A E L (i+n) (alternatingPhase k n)" in parts[8])
check("finite proof is ordinary Nat induction", "induction n with" in parts[9] and "same_rows_nine_run_step a e u" in parts[9])
check("local witness quantifies only four scalar coefficients", "∃ u13 u14 q13 q14 : Nat" in parts[11])
check("local witness displays U14 seven and Q14 zero", "u13 = 4 ∧ u14 = 7 ∧ q13 = 9 ∧ q14 = 0" in parts[11])
check("local witness unfolds its finite Prop before decide", "unfold LocalFourExitDiagram\n  decide" in parts[12])
check("local witness contains no Admissible realization", "Admissible" not in parts[11] and "Canonical" not in parts[11] and "orbit" not in parts[11])
groups = json.loads(files["LOCAL_WITNESS_GROUPS.json"])
check("exactly 84 displayed local formula groups", len(groups) == 84)
check("every local group occurs verbatim in source", all("("+g["formula"]+")" in parts[10] for g in groups))
check("every local group occurs verbatim in full witness audit", all("("+g["formula"]+")" in metadata["type_examples"][2] for g in groups))
allowed = (ast.Expression,ast.BoolOp,ast.BinOp,ast.Compare,ast.Name,ast.Load,ast.Constant,ast.Add,ast.Mult,ast.FloorDiv,ast.Mod,ast.And,ast.Or,ast.Eq,ast.LtE)
witness = []
for group in groups:
    expression = re.sub(r":\s*Nat", "", group["formula"]).replace("≤","<=").replace("∧"," and ").replace("∨"," or ").replace("/","//")
    expression = re.sub(r"(?<![<>=])=(?!=)", "==", expression)
    tree = ast.parse(expression, mode="eval")
    if not all(isinstance(node, allowed) for node in ast.walk(tree)):
        raise AssertionError("non-arithmetic witness expression")
    result = eval(compile(tree,"<fixed-local-formula>","eval"), {"__builtins__":{}}, {"u13":4,"u14":7,"q13":9,"q14":0})
    witness.append({"name":group["name"],"pass":result is True})
check("all 84 fixed local equations hold without search", all(row["pass"] for row in witness))
before = {name: pin(files[name]) for name in ["ElevenSixFourteenUniformNineRun.lean.txt","ImportedAudit.lean.txt","ENDPOINTS.json"]}
with tempfile.TemporaryDirectory(prefix="uniform-nine-run-reproducer-",dir=str(root)) as temporary:
    destination = Path(temporary)
    for name in ["CONSTRUCTION.json","build_source.py"]:
        shutil.copyfile(root/name,destination/name)
    run = subprocess.run([sys.executable,str(destination/"build_source.py")],capture_output=True,text=True,check=True)
    for name in before:
        check("isolated text generator exact "+name,(destination/name).read_bytes() == (root/name).read_bytes())
    check("text generator emitted no unrelated output", run.stdout == "" and run.stderr == "")
check("original three target artifacts remain unchanged", all(pin((root/name).read_text(encoding="utf-8")) == value for name,value in before.items()))
report = {"schema":"p196-uniform-nine-run-author-checks-v1","status":"PASS_STATIC_SOURCE_ONLY_NOT_NATIVE","checks":checks,"check_count":len(checks),"fixed_local_witness":witness,"fixed_local_witness_count":len(witness),"scope":"Exactly one supplied scalar assignment; no global word, orbit, or enumeration.","native":0,"queries":0,"finite_state_enumeration":0,"isolated_text_reproducer":True}
(root/"AUTHOR_CHECKS.json").write_text(json.dumps(report,ensure_ascii=False,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"check_count":len(checks),"fixed_local_witness_count":len(witness),"status":report["status"],"report_pin":pin((root/"AUTHOR_CHECKS.json").read_text(encoding="utf-8"))}))
