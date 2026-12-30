"""Static source/API binding only. Does not load Lean or run a transition model."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
FINITE = Path("/workspace/scratch/494839441414/frontier_terminal65_negative_certificate")
NS = "W20ScalarT240.Terminal53PersistentThreeColumnLateCut"
MODULE = "P196." + NS
ACTUAL_MODULE = "P196.W20ScalarT240.Terminal53PersistentThreeColumnLateActual"
checks = []

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode("utf-8")
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
    }

def check(name, actual, expected=True):
    ok = actual == expected
    checks.append({"name": name, "pass": ok, "actual": actual, "expected": expected})
    if not ok:
        raise AssertionError(name)

def read_json(name, expected):
    raw = (HERE / name).read_bytes()
    check("exact input " + name, pin(raw), expected)
    return json.loads(raw)

def three_fields(record):
    return {k: record[k] for k in ("git_blob", "bytes", "sha256")}

PREPARATION_PIN = {
    "git_blob": "3ab45c6c07ff21204e26a27861d1855695869577",
    "bytes": 128434,
    "sha256": "2f7ad9694c052496209956b5d3226daa6c8720c7b895ef2f8fe0e6cfd9b9767c",
}
INDEX_PIN = {
    "git_blob": "b297dc0fe7f796a124c0614f6a3ce4c0d2b9bb9e",
    "bytes": 74123,
    "sha256": "f19d97d892874ef46c9445ec0b1c3660d428ae328950a14a928456f6862770f3",
}
API_PIN = {
    "git_blob": "2ed22f1979ab9806146bb72fe01da1ff025fdf17",
    "bytes": 566564,
    "sha256": "cc92d15d68b0ecef2dbd7169ab8a37cdcc203c7f2e7e2e3721e4b06706554050",
}
DATA_REVIEW_PIN = {
    "git_blob": "3e6ae1619b8d853c664c9fad27fff23832345cd1",
    "bytes": 4409,
    "sha256": "aed0ef34db8df5cafd74fd2888f43411ee20b46a66abed951dc1f5974a33ccfc",
}
prep = read_json("PREPARATION.json", PREPARATION_PIN)
idx = read_json("FINITE_SOURCE_INDEX.json", INDEX_PIN)
api = read_json("FINITE_PUBLIC_API.json", API_PIN)
saved_peer = read_json("SAVED_DATA_PEER.json", DATA_REVIEW_PIN)
check("preparation exact prior check count", prep["check_count"], 125)
check("preparation all checks passed", all(c["pass"] for c in prep["checks"]))
check("preparation status preserved", prep["status"],
      "CURRENT_SOURCE_PRIOR_API_CHECKS_PASS_FINITE_API_PENDING")
check("finite namespace", idx["namespace"], NS)
check("finite source count", idx["source_count"], 63)
check("finite API namespace", api["namespace"], NS)
check("finite API source index", api["source_index"], INDEX_PIN)
check("finite API wrapper source", api["actual_wrapper"]["git_blob"],
      "69ca53f63f50809a7be0f81b7fe116e26b5a51b2")
check("saved data peer status", saved_peer["status"], "CLOSED_PASS_SAVED_DATA_ONLY")
check("saved data negative keys", saved_peer["outcome"]["negative_keys"], 218)
check("saved data positive keys", saved_peer["outcome"]["positive_keys"], 1)
check("saved data unknown keys", saved_peer["outcome"]["unknown_keys"], 0)

sources = {}
imports = {}
source_checks = []
for item in idx["files"]:
    raw = (FINITE / item["path"]).read_bytes()
    text = raw.decode("utf-8")
    module = item["module"]
    check("finite whole source identity " + module, pin(raw), three_fields(item))
    check("finite unique module " + module, module not in sources)
    check("finite source status " + module, item["status"], "NOT_INVOKED")
    exact_imports = re.findall(r"^import\s+(\S+)\s*$", text, flags=re.M)
    check("finite import header " + module, exact_imports, item["imports"])
    check("finite namespace header " + module,
          re.search(r"^namespace " + re.escape(NS) + r"\s*$", text, re.M) is not None)
    check("finite no admitted declaration " + module,
          re.search(r"(?m)^\s*(?:axiom|opaque|unsafe\s+def)\b|\b(?:sorry|admit|sorryAx)\b", text) is None)
    sources[module] = {"module": module, "pin": pin(raw), "text": text}
    imports[module] = exact_imports
    source_checks.append({"module": module, "source": pin(raw), "imports": exact_imports})

check("finite exact source byte total", sum(s["pin"]["bytes"] for s in sources.values()),
      idx["source_bytes"])
check("finite source order covers exact modules",
      sorted(idx["build_order"]), sorted(sources))
positions = {m: n for n, m in enumerate(idx["build_order"])}
for module, dependencies in imports.items():
    for dep in dependencies:
        if dep in sources:
            check("finite dependency precedes " + module + " -> " + dep,
                  positions[dep] < positions[module])

full_records = []
for record in prep["complete_records"]:
    current_record = dict(record)
    if current_record["module"] == MODULE:
        current_record["module"] = ACTUAL_MODULE
    full_records.append(current_record)

finite_records = []
names = []
for r in api["declarations"]:
    name = r["name"]
    module = r["module"]
    names.append(name)
    check("finite API source exists " + name, module in sources)
    text = sources[module]["text"]
    check("finite full unique source interval " + name, text.count(r["full"]), 1)
    pos = text.index(r["full"])
    check("finite full begins at line start " + name, pos == 0 or text[pos - 1] == "\n")
    suffix = text[pos + len(r["full"]):].lstrip()
    check("finite full ends before next command " + name,
          not suffix or re.match(r"(?:def|theorem|lemma|abbrev|#print|end|/--|/-)\b", suffix) is not None)
    for field in ("full", "type", "body"):
        check("finite exact " + field + " pin " + name,
              pin(r[field]), r[field + "_pin"])
    check("finite type is full prefix " + name, r["full"].startswith(r["type"]))
    check("finite body is full suffix " + name, r["full"].endswith(r["body"]))
    separator = r["full"][len(r["type"]):len(r["full"]) - len(r["body"])]
    check("finite type/body separator " + name, re.fullmatch(r"\s*:=\s*", separator) is not None)
    check("finite qualified name " + name, r["qualified_name"], NS + "." + name)
    independent = dict(r)
    independent["source"] = sources[module]["pin"]
    independent["source_offset"] = pos
    independent["separator"] = separator
    independent["type_body_boundary"] = "Exact full declaration interval; lossless source split."
    finite_records.append(independent)
    full_records.append(independent)

expected_names = ["headGuard"]
for phase in range(53, 66):
    expected_names.extend(["tree" + str(phase), "at" + str(phase)])
expected_names.extend("step" + str(phase) for phase in range(53, 65))
expected_names.append("empty65")
check("complete finite API names and order", names, expected_names)
check("finite complete API count", len(finite_records), 40)
by_name = {r["name"]: r for r in finite_records}
check("exact head guard type", by_name["headGuard"]["type"],
      "def headGuard (s : Nat) (q : List Nat) : Bool")
check("exact head guard body", by_name["headGuard"]["body"],
      "decide (q.getD 0 0 ∈ headDomain s)")
for phase in range(53, 66):
    check("tree type " + str(phase), by_name["tree" + str(phase)]["type"],
          "def tree" + str(phase) + " : PrefixTree")
    check("row-list type " + str(phase), by_name["at" + str(phase)]["type"],
          "def at" + str(phase) + " : List (List Nat)")
    check("row-list exact tree members " + str(phase), by_name["at" + str(phase)]["body"],
          "members tree" + str(phase))
for phase in range(53, 65):
    expected = ("theorem step" + str(phase) + " :\n    treeStepClaim " +
                str(phase) + " at" + str(phase) + " tree" + str(phase + 1) +
                " (headGuard " + str(phase + 1) + ")")
    check("full physical step signature " + str(phase),
          by_name["step" + str(phase)]["type"], expected)
check("terminal tree is empty", by_name["tree65"]["body"], ".empty")
check("terminal empty statement", by_name["empty65"]["type"], "theorem empty65 : at65=[]")
check("terminal empty proof", by_name["empty65"]["body"], "by\n  rfl")

actual_path = HERE / "Terminal53PersistentThreeColumnLateActual.lean.txt"
actual = actual_path.read_text()
check("current actual source exact", pin(actual), prep["subject"])
check("actual API source pin", api["actual_wrapper"]["git_blob"], pin(actual)["git_blob"])
actual_imports = re.findall(r"^import\s+(\S+)\s*$", actual, re.M)
check("actual exact imports", actual_imports, [
    MODULE + "Finite",
    "P196.W20ScalarT240.ActualPrefixLateForward",
    "P196.W20ScalarT240.HeadDomains",
])
check("actual aggregate available", MODULE + "Finite" in sources)
seen = set()
def visit(module):
    if module in seen:
        return
    seen.add(module)
    for dep in imports.get(module, []):
        visit(dep)
visit(MODULE + "Finite")
for module in set(r["module"] for r in finite_records):
    check("actual called finite API imported " + module, module in seen)
check("actual public declarations", re.findall(r"(?m)^theorem\s+(\w+)", actual),
      ["caps_actual_head_guard65", "caps_phase53_seven_prefix_excluded"])
check("actual exactly two planned prints", re.findall(r"(?m)^#print axioms\s+(\w+)", actual),
      ["caps_actual_head_guard65", "caps_phase53_seven_prefix_excluded"])
check("actual no assumption escape",
      re.search(r"(?m)^\s*(?:axiom|opaque|unsafe\s+def)\b|\b(?:sorry|admit|sorryAx|native_decide)\b",
                actual) is None)
check("actual no assumed middle-profile/carry proof names",
      re.search(r"\((?:h27|h36|h55|h56|h57|mask|survivor|carry)\s*:", actual) is None)
check("actual final empty-list contradiction",
      "simpa only [empty65,List.not_mem_nil] using at65_actual" in actual)
check("actual exact guard simplification",
      "simpa only [headGuard,decide_eq_true_eq,List.getD_eq_getElem?_getD,\n"
      "    List.getElem?_take_of_lt hk] using hd" in actual)
check("actual exact physical domain shift",
      "simp only [headDomain,leftRow,h80,h8,hcut]" in actual)
check("actual only physical head port shifted", "rw [hoff] at hd" in actual)

api_out = {
    "schema": "p196-terminal65-actual-independent-complete-api-v1",
    "status": "SOURCE_API_CLOSED_NO_INVOCATION",
    "actual": prep["subject"],
    "own_declarations": 2,
    "existing_called_declarations": 10,
    "finite_public_declarations": 40,
    "records": full_records,
}
api_text = json.dumps(api_out, ensure_ascii=False, indent=2) + "\n"
(HERE / "COMPLETE_API.json").write_text(api_text)
comparison = {
    "schema": "p196-terminal65-actual-independent-comparison-v1",
    "status": "PASS_SOURCE_MATH_API_NO_INVOCATION",
    "subject": prep["subject"],
    "preparation": PREPARATION_PIN,
    "finite_source_index": INDEX_PIN,
    "finite_public_api": API_PIN,
    "saved_data_peer": DATA_REVIEW_PIN,
    "retained_preparation_check_count": 125,
    "new_check_count": len(checks),
    "total_independent_checks": 125 + len(checks),
    "checks": checks,
    "complete_api": pin(api_text),
    "finite_source_reads": source_checks,
    "actual_imports": actual_imports,
    "finite_reachable_modules": sorted(m for m in seen if m in sources),
    "external_finite_import_boundary": sorted(m for m in seen if m not in sources),
    "transport_calls": prep["transport_calls"],
    "qualification": [
        "The subject is the two-theorem actual wrapper, not a repeated finite-data or model audit.",
        "All 63 finite bodies were byte-bound and their headers checked; all 40 called/public finite declarations were compared completely.",
        "The 125 earlier complete actual/prior-API source checks remain immutable and are counted once.",
        "The saved-data peer is reused as provenance; its 108022 checks are not counted here.",
        "No Lean, native_decide, controller, recurrence, query, object or original-log action occurred.",
        "Native elaboration and finite proof reduction remain unobserved.",
    ],
}
comparison_text = json.dumps(comparison, ensure_ascii=False, indent=2) + "\n"
(HERE / "COMPARISON.json").write_text(comparison_text)
print(json.dumps({
    "status": comparison["status"],
    "new_checks": len(checks),
    "total_checks": comparison["total_independent_checks"],
    "finite_sources_read": len(sources),
    "complete_records": len(full_records),
    "comparison": pin(comparison_text),
    "complete_api": pin(api_text),
}, indent=2))
