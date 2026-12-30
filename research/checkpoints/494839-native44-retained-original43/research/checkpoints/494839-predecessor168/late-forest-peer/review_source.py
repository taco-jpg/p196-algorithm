#!/usr/bin/env python3
"""Independent complete-source/API comparison; no Lean or finite evaluation."""
from pathlib import Path
import json
import hashlib
import re

HERE = Path(__file__).resolve().parent
A = HERE / "author"
H = A / "history/31b"
checks = []


def pin(b):
    if isinstance(b, str): b = b.encode()
    return {"git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest(),
            "bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}


def check(name, value):
    if not value: raise AssertionError(name)
    checks.append({"check": name, "pass": True})


def save(n, value):
    (HERE / n).write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def decl(text, name):
    m = re.search(r"(?m)^theorem " + re.escape(name) + r"\b", text)
    check("full declaration present " + name, m is not None)
    tail = text[m.end():]
    n = re.search(r"(?m)^(?:/--|theorem |def |#print |end )", tail)
    end = m.end() + (n.start() if n else len(tail))
    return text[m.start():end].rstrip() + "\n"


index = json.loads((A / "INDEX.json").read_text())
for r in index["files"]:
    check("whole current packet file " + r["path"], pin((A / r["path"]).read_bytes()) ==
          {k: r[k] for k in ("git_blob", "bytes", "sha256")})
old_index = json.loads((H / "INDEX.json").read_text())
for r in old_index["files"]:
    check("whole preserved old packet file " + r["path"], pin((H / r["path"]).read_bytes()) ==
          {k: r[k] for k in ("git_blob", "bytes", "sha256")})

source_path = "source/P196/W20ScalarT240/Terminal53Stronger79ForestConsumer.lean.txt"
source = (A / source_path).read_text()
old_source = (H / source_path).read_text()
check("current source exact", pin(source) == {"git_blob": "d61c982b003c8807c2896e6b47460eea72e40b19", "bytes": 8515,
      "sha256": "3363c249df4c1d8c0a2fcaee570dfecb80dd6360d22f6eae9d6322bd00be13c8"})
check("original source exact", pin(old_source)["git_blob"] == "31bdebfe33a041174334b566c0afcb7940822e0e")
repair = json.loads((A / "NAMESPACE_REPAIR.json").read_text())
check("one source repair operation", len(repair["operations"]) == 1)
op = repair["operations"][0]
check("repair exact original occurrence", old_source.count(op["before"]) == op["occurrences"] == 1)
check("repair whole forward equality", old_source.replace(op["before"], op["after"]) == source)
check("repair whole inverse equality", source.replace(op["after"], op["before"]) == old_source)
check("no source-wide scope edit", source.count("ActualPrefixForward.partial_edge_forward") == 1)

api = json.loads((A / "COMPLETE_API.json").read_text())
old_api = json.loads((H / "COMPLETE_API.json").read_text())
check("three complete own declarations", len(api["own"]) == 3)
check("eighteen complete called declarations", len(api["called"]) == 18)
check("all prior called API records exact", api["called"] == old_api["called"])
comparison_records = []
for section in ["own", "called"]:
    for r in api[section]:
        if section == "own": path = A / source_path
        else: path = H / "called_sources" / (r["module"].replace(".", "/") + ".lean.txt")
        raw = path.read_bytes()
        check("whole API source " + r["name"], pin(raw) == r["source"])
        full = raw[r["start_byte"]:r["end_byte"]].decode()
        check("whole API byte interval " + r["name"], full == r["full"])
        for k in ["full", "type", "body"]:
            check("full " + k + " pin " + r["name"], pin(r[k]) == r[k + "_pin"])
        check("full type prefix " + r["name"], full.startswith(r["type"]))
        check("full body suffix " + r["name"], full.endswith(r["body"]))
        sep = full[len(r["type"]):len(full)-len(r["body"])]
        check("delimiter with exact retained separator " + r["name"], sep.strip() == r["delimiter"].strip())
        check("whole source function assembly " + r["name"], r["type"] + sep + r["body"] == full)
        comparison_records.append({"section": section, **r, "exact_separator": sep,
                                   "type_separator_body_assemble_full": True})
old_own = {r["name"]:r for r in old_api["own"]}
for r in api["own"]:
    check("public type unchanged " + r["name"], r["type"] == old_own[r["name"]]["type"])
    before = old_own[r["name"]]["full"]
    if r["name"] == "caps_forest_forward_mem78":
        check("only full-function qualification edit", before.replace(op["before"], op["after"]) == r["full"])
    else: check("unchanged full declaration " + r["name"], before == r["full"])

imports = re.findall(r"(?m)^import (\S+)$", source)
check("two exact direct imports", imports == ["P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer", "P196.W20ScalarT240.PrefixTreeForest"])
check("exact shared namespace", "namespace W20ScalarT240.Terminal53Stronger79\n" in source)
check("three exact print names", re.findall(r"(?m)^#print axioms (\S+)$", source) ==
      ["forest_step_strengthen_guard", "caps_forest_forward_mem78", "caps_late_negative_forest_excluded"])
check("forbidden source forms absent", re.search(r"\b(?:sorry|admit|axiom|native_decide|run_tac|eval)\b", source) is None)
check("no finite decision replay", "decide +kernel" not in source and "native_decide" not in source)
check("no extra middle-profile premise", all(s not in source for s in ["h55", "h56", "h57", "preimage", "c22", "c23", "c24"]))

called_by_name = {r["name"]:r for r in api["called"]}
forward_raw = (H / "called_sources/P196/W20ScalarT240/ActualPrefixForward.lean.txt").read_text()
check("resolved helper defining namespace", "namespace W20ScalarT240.ActualPrefixForward\n" in forward_raw)
check("no global helper alias in opened complete suppliers", all("export " not in (H / "called_sources" / (m.replace('.', '/')+'.lean.txt')).read_text()
    for m in ["P196.W20ScalarT240.PrefixTreeForest", "P196.W20ScalarT240.Terminal53Stronger79CertificateConsumer", "P196.W20ScalarT240.ActualPrefixLateForward"]))
check("actual carry is same dropped suffix", source.count("let inward := (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2") == 1)
check("late edge supplier exact call", "ActualPrefixLateForward.caps_window_partial_edge78 width rows hc b hb s hs k hk0 hkw" in source)
check("same actual carry builds finite bit", "let c : Fin 2 := ⟨inward,Nat.lt_succ_of_le hf.1⟩" in source)
check("certificate applied to actual source", "(List.all_eq_true.mp (hstep c) src hsrc)" in source)
check("same actual target substituted", "rw [←hf.2] at certificate" in source)
check("forest membership conversion exact", "exact forest_contains_mem target dst (certificate he hguard)" in source)
check("guard-strengthening correct implication", "(hguard : ∀ q, strong q=true → weak q=true)" in source and "exact certificate he (hguard _ hg)" in source)
check("finite full edge and target guard retained", "partialEdgeB s q ((partialRaw s q c.val).drop (advance s)) c.val = true →" in called_by_name['forestStepClaim']['full'] and "guard ((partialRaw s q c.val).drop (advance s)) = true →" in called_by_name['forestStepClaim']['full'])

late_raw = (H / "called_sources/P196/W20ScalarT240/ActualPrefixLateForward.lean.txt").read_text()
old_bridge = decl(late_raw, "caps_tree_forward_mem78")
new_bridge = decl(source, "caps_forest_forward_mem78")
transformed = old_bridge
for before,after in [
    ("caps_tree_forward_mem78", "caps_forest_forward_mem78"),
    ("dst : PrefixTree", "dst : Forest"), ("treeStepClaim", "forestStepClaim"),
    ("members dst", "forestMembers dst"), ("contains_mem", "forest_contains_mem"),
    ("contains ((partialRaw", "forestContains ((partialRaw"),
    ("caps_window_partial_edge78 width", "ActualPrefixLateForward.caps_window_partial_edge78 width"),
    ("partial_edge_forward s", "ActualPrefixForward.partial_edge_forward s")]:
    transformed = transformed.replace(before, after)
check("entire late bridge preserves prior token sequence after named tree-to-forest changes",
      re.sub(r"\s", "", transformed) == re.sub(r"\s", "", new_bridge))

old_consumer = (H / "called_sources/P196/W20ScalarT240/Terminal53Stronger79CertificateConsumer.lean.txt").read_text()
old_decl = decl(old_consumer, "caps_late_negative_certificate_excluded")
new_decl = decl(source, "caps_late_negative_forest_excluded")
assembly = json.loads((H / "SOURCE_ASSEMBLY.json").read_text())
rebuilt = old_decl
for op2 in assembly["conditional_proof_exact_inverse"]:
    check("whole consumer exact operation count " + op2["before"], rebuilt.count(op2["before"]) == op2["occurrences"])
    rebuilt = rebuilt.replace(op2["before"], op2["after"])
check("whole twelve-step consumer equals retained transformation", rebuilt == new_decl)
inverse = new_decl
for op2 in reversed(assembly["conditional_proof_exact_inverse"]):
    inverse = inverse.replace(op2["after"],op2["before"])
check("whole twelve-step consumer inverse", inverse == old_decl)

depths = {53:7,54:7,55:7,56:7,57:6,58:6,59:6,60:6,61:5,62:5,63:5,64:5,65:4}
stages = []
for s in range(53,65):
    dst=s+1;k=depths[s];nk=depths[dst]
    begin = source.index("  have at" + str(dst) + "_actual")
    stop = source.find("  have at", begin+8)
    block = source[begin: stop if stop>=0 else source.index("  simpa only [hempty65",begin)]
    check("depth formula " + str(s), nk == k-(1 if s%4==0 else 0))
    check("actual target membership " + str(s), f"(Q {dst}).take {nk} ∈ forestMembers (forests {dst})" in block)
    check("source phase and retained depth " + str(s), f"{s} (by decide) (by decide) {k} (by decide) (by omega)" in block)
    check("same source-membership hypothesis " + str(s), f"at{s}_actual" in block)
    check("same destination forest and actual guard " + str(s), f"(forestMembers (forests {s})) (forests {dst}) (terminalGuard {dst})" in block)
    check("actual guard supplier exact " + str(s), f"caps_terminal_guard width rows hc b hb hw15 {dst} (by decide) {nk}" in block)
    check("same finite step premise " + str(s), f"(hsteps {s} (by decide) (by decide))" in block)
    stages.append({"source_phase":s,"target_phase":dst,"source_depth":k,"target_depth":nk,"full_block":block})
check("all twelve actual transports and no extras", source.count("exact caps_forest_forward_mem78 width rows hc b hb") == 12)
check("all twelve steps remain quantified", "(hsteps : ∀ s : Nat, 53≤s → s≤64 →" in new_decl)
check("terminal emptiness remains a premise", "(hempty65 : forestMembers (forests 65)=[])" in new_decl)
check("explicit width15 retained", "(hw15 : 15≤width)" in new_decl)
check("same initial actual prefix", "(rows.getD (b+53) []).take 7 ∉ forestMembers (forests 53)" in new_decl)
check("only true endpoint predicate reused", "if s=65 then decide (q ∈ Terminal65FourPrefixThrough79.live65) else true" in called_by_name['terminalGuard']['full'])
check("old guard source has actual cap endpoint supplier", "caps_phase65_retained_four_prefix" in called_by_name['caps_terminal_guard']['full'])

prior_forest=json.loads((HERE/'prior/FOREST_PEER.json').read_text())
prior_consumer=json.loads((HERE/'prior/TREE_CONSUMER_PEER.json').read_text())
check("existing forest peer exact source", prior_forest['subject']==called_by_name['Forest']['source'])
check("existing conditional-consumer peer exact source", prior_consumer['source']==called_by_name['terminalGuard']['source'])
check("prior source qualification retained", prior_forest['qualification'].startswith('NOT_INVOKED') and prior_consumer['Lean_status']=='SOURCE_ONLY_NOT_INVOKED')

save('COMPARISON.json',{'schema':'p196-late-forest-consumer-independent-comparison-v1','status':'PASS_FULL_SOURCE_MATH_API_AFTER_EXACT_NAMESPACE_REPAIR',
    'checks':checks,'count':len(checks),'source':pin(source),'historical_source':pin(old_source),'repair':repair,
    'all_api_records':comparison_records,'complete_bridge_comparison':{'old_full':old_bridge,'new_full':new_bridge,'named_transformation_full':transformed,'token_equality':True},
    'complete_consumer_comparison':{'old_full':old_decl,'new_full':new_decl,'forward_full':rebuilt,'inverse_full':inverse,'whole_equalities':True},
    'actual_stage_blocks':stages,'native_calls':0,'finite_evaluations':0,'query_calls':0})
print(json.dumps({'checks':len(checks),'source':pin(source),'comparison':pin((HERE/'COMPARISON.json').read_bytes()),'declarations':3,'apis':18,'actual_steps':12}))
