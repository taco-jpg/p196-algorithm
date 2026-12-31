"""Bind the exact sealed 13011 source/API peer without executing it.

The original observed result is 402/0. Its unsealed checker working text and raw
check array were lost. They are not reconstructed here. This read-only adapter
authenticates the report, 20 assessments, all inputs and literal source/audit
joins. It executes neither the original review nor the new metadata verifier.
"""
import json
from pathlib import Path, PurePosixPath

PINS = json.loads(r'''{
  "map": {
    "bytes": 74052,
    "sha256": "8c64d4052f9445edd5105264980b50989ae1f873b5c8274e0991f946a7a20b91",
    "blob": "81e849ac7745d146eb3a2b7d75434cef8e4a3975"
  },
  "report": {
    "bytes": 10866,
    "sha256": "f5c2ad0c7dea4e5f92800062eadd09c9932ddfb69a3e9d936b747e2ac971f4fc",
    "blob": "3d081204b79592aa3fd2a8e1fbc997439162ea41"
  },
  "metadata": {
    "bytes": 39262,
    "sha256": "75ee86ebe7b801c8e85243ec36ae61260f5c74bf903128c41b8c49713497e7fa",
    "blob": "76225828e8c2e476b02e2a12cfec251327a33bbb"
  },
  "metadata_verifier": {
    "bytes": 1869,
    "sha256": "2c6d035aba37bb10ba37b1de2cc445b9ad024c37a87d7eb5f04db996c5b06c94",
    "blob": "5fcfa719dafe08c076bcb1beef0e1edb4c33f7d1"
  },
  "source": {
    "bytes": 20357,
    "sha256": "6493de733b430270ef55b0d706e61967027bd76ab4a7da97d38e9c4aa1bc6b13",
    "blob": "39832642d54129ab881f45151842b8b66add0966"
  },
  "audit": {
    "bytes": 5283,
    "sha256": "0edccf8a08b931566e41a9211d5fa632b833d920243b612f1856d70fc96b6840",
    "blob": "6e51455f69bd65cc9e2f2cabc6110f644b31652d"
  },
  "plan": {
    "bytes": 769545,
    "sha256": "b1ee3b0bac5bab0fc422a6eff41d5bc067324d49f0fd42c0216c6d56deb15755",
    "blob": "d695ac1c85f1a1aa4a213227d663648227f8fcb6"
  },
  "public_types": {
    "bytes": 430,
    "sha256": "87e2d92e4fb8983cf6e5df11b799d23db48ce4554546f34bdb17fe38bc7405fe",
    "blob": "145dcdde4869ffddc2ab82cd724f6ccd184bce37"
  },
  "expanded_predicates": {
    "bytes": 3744,
    "sha256": "46ed4a02ce041c9afdec33662d821a5b6e4bfa51d8dd5241779f29240e8a184c",
    "blob": "4b2abffdfd6a0c14c1fa8da38e9c99c464c3563b"
  }
}''')
MODULE = "P196.Direct196Overflow.BThirteenZeroElevenReturn"
NS = "Direct196Overflow.BThirteenZeroElevenReturn"
THEOREMS = ["previous_six_ten_five", "previous_thirteen_zero_eleven"]
PREDICATES = ["SixTenFiveEarlierAt", "ThirteenZeroElevenEarlierAt"]
TE = [NS + "." + n for n in THEOREMS]
DE = [NS + "." + n for n in PREDICATES]
ENDPOINTS = TE + DE


def normal(p):
    return {"bytes": p["bytes"], "sha256": p["sha256"],
            "git_blob": p.get("git_blob", p.get("blob"))}


def verify_source_peers(C, W, exact, need):
    W = Path(W)
    D = W / "peers/independent"
    cache = {}

    def require(condition, message):
        need(bool(condition), "13011 source peer: " + message)
        if not condition:
            raise ValueError("13011 source peer: " + message)

    def read(name):
        require(isinstance(name, str) and bool(name), "payload path missing")
        rel = PurePosixPath(name)
        require(not rel.is_absolute() and ".." not in rel.parts
                and "\\" not in name and str(rel) == name, "invalid relative payload path")
        p = D
        require(not p.is_symlink(), "peer root symlink")
        for part in rel.parts:
            p = p / part
            require(not p.is_symlink(), "peer payload symlink")
        if name not in cache:
            cache[name] = p.read_bytes()
        return cache[name]

    def anchored(name, key):
        b = read(name)
        exact(b, normal(PINS[key]))
        value = json.loads(b)
        require(isinstance(value, dict), name + " must be an object")
        return value

    m = anchored("path_map.json", "map")
    r = anchored("review.json", "report")
    require(m["schema"] == "p196.13011.independent-source-api-peer-map.v1"
            and r["schema"] == "p196.13011.independent-source-api-peer.v1", "peer schemas")
    require(m["status"] == r["status"] == "PASS_SOURCE_API_SCOPE", "original status")
    require(m["source_author"] == r["source_author"] == "/root"
            and m["reviewer"] == r["reviewer"] == "/root/lean_environment/retained169_scope_check"
            and r["independent"] is True and r["module"] == MODULE, "independent roles/module")
    require(m["observed_checks"] == {
        "passed": 402, "failed": 0, "raw_array": "LOST_UNSEALED_NOT_RECONSTRUCTED"
    } and type(r["passed"]) is int and r["passed"] == 402
      and type(r["failed"]) is int and r["failed"] == 0, "observed result/qualification")
    require(isinstance(m["findings"], list) and m["findings"] == []
            and isinstance(r["source_findings"], list) and r["source_findings"] == [],
            "findings must be the actual empty lists")
    require("checks" not in r and "check_results" not in r, "no reconstructed raw check array")
    require(type(m["assessments"]) is int and m["assessments"] == 20
            and type(r["assessment_count"]) is int and r["assessment_count"] == 20
            and isinstance(r["assessments"], list) and len(r["assessments"]) == 20,
            "20 complete assessments")
    for number, a in enumerate(r["assessments"], 1):
        require(isinstance(a, dict) and set(a) == {"number", "topic", "status", "assessment"},
                "assessment schema")
        require(type(a["number"]) is int and a["number"] == number
                and a["status"] == "PASS_SOURCE_API_ASSESSMENT"
                and all(isinstance(a[k], str) and a[k].strip()
                        for k in ("topic", "assessment")), "complete numbered assessment")
    observed = r["observed_static_execution"]
    require(observed["environment"] == "functions V8"
            and observed["passed"] == 402 and observed["failed"] == 0
            and observed["raw_check_array_status"]
            == "LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT; NOT_RECONSTRUCTED"
            and observed["original_checker_working_text_status"]
            == "LOST_UNSEALED_DURING_FUNCTIONS_RUNTIME_REPLACEMENT", "lost raw array/checker")
    require("not fabricated per-check arrays" in observed["evidence"]
            and "selected source/audit never changed" in observed["checker_development"],
            "original result and extractor-correction disclosure")
    require(m["local_materialization"] is False and r["transport"]["local_materialization"] is False
            and r["transport"]["local_write_result"]
            == "No execution environment is selected for this turn.", "historical transport")
    require("new, unexecuted metadata/literal-audit verifier" in m["qualification"]
            and "does not fabricate lost arrays" in m["qualification"]
            and "Lost raw checker arrays are neither fabricated nor labeled as recovered."
            in r["transport"]["qualification"], "original limitation statements")
    zero = {"native_actions", "lean_invocations", "kernel_checker_invocations",
            "provider_compilations", "provider_replays", "provider_object_reads",
            "restorations", "transition_queries"}
    require(set(r["execution"]) == zero and all(type(r["execution"][k]) is int
            and r["execution"][k] == 0 for k in zero), "original action boundary")

    require(m["payload_count"] == 165 and isinstance(m["files"], list)
            and len(m["files"]) == 165, "complete peer payload count")
    new_roles = {"review.json": "independent_whole_source_api_report",
                 "input_metadata.json": "exact_input_pins",
                 "verify_metadata.mjs": "new_unexecuted_metadata_verifier"}
    rows, roles = {}, {}
    for p in m["files"]:
        require(isinstance(p, dict) and isinstance(p.get("path"), str), "payload row schema")
        name = p["path"]
        require(name not in rows and p.get("blob") == p.get("git_blob"), "distinct path/Git aliases")
        exact(read(name), normal(p))
        rows[name] = p
        roles[p["role"]] = roles.get(p["role"], 0) + 1
        if name in new_roles:
            require(p["role"] == new_roles[name] and p["custody"] == "PHYSICALLY_CREATED_WHOLE_READBACK",
                    "new peer artifact role/custody")
        else:
            require(p["custody"] == "EXISTING_COMPLETE_BODY_FETCHED_AND_HASHED_BEFORE_RUNTIME_REPLACEMENT",
                    "original input custody")
    require(roles == {"original_author_packet": 31, "provider_source": 130,
                     "official_private_name_source": 1,
                     "independent_whole_source_api_report": 1, "exact_input_pins": 1,
                     "new_unexecuted_metadata_verifier": 1}, "complete input roles")
    require(normal(m["report"]) == normal(rows["review.json"]) == normal(PINS["report"]),
            "map/report exact join")
    meta = anchored("input_metadata.json", "metadata")
    require(meta["schema"] == "p196.13011.independent-input-metadata.v1"
            and meta["input_count"] == 162 and meta["distinct_bodies"] == 159, "input metadata scope")
    require(meta["whole_readbacks"]
            == "All listed complete bodies were actually fetched/hash-checked before the functions runtime replacement; no body is reconstructed.",
            "original complete-readback qualification")
    expected = meta["expected"]
    require(isinstance(expected, dict) and len(expected) == 162
            and set(expected) == set(rows) - set(new_roles), "all162 original inputs")
    require(len({normal(p)["git_blob"] for p in expected.values()}) == 159, "159 distinct bodies")
    for name, p in expected.items():
        require(normal(p) == normal(rows[name]), "metadata/map input join: " + name)
    verifier = read("verify_metadata.mjs")
    exact(verifier, normal(PINS["metadata_verifier"]))
    require(verifier.startswith(
        b"// Newly written metadata verifier. This is NOT the lost 402-check review program.\n"
        b"// Not executed by its author; running it does not reproduce or replace that review.\n"),
        "new, unexecuted verifier disclaimer")
    # Authenticated as historical metadata only; no verifier is imported or run.
    require((m["providers"], m["nodes"], m["provider_import_edges"]) == (130, 131, 202)
            and (r["provider_count"], r["node_count"], r["provider_import_edges"]) == (130, 131, 202),
            "reviewed graph counts")
    require((m["full_theorems"], m["predicates"], m["axiom_endpoints"]) == (2, 2, 4)
            and (r["full_theorems"], r["predicate_signatures"], r["predicate_bodies"]) == (2, 2, 2)
            and r["axiom_endpoints"] == ENDPOINTS, "reviewed full2+2 scope")
    require(r["actual_input_readbacks"] == {"author_payloads": 30, "provider_source_paths": 130,
            "official_private_name_source": 1, "author_map": 1, "total_paths": 162,
            "distinct_bodies": 159, "bytes_across_paths": 4478146}, "original input accounting")

    require(isinstance(C["targets"], list) and len(C["targets"]) == 1, "one fresh target")
    t = C["targets"][0]
    require(t["module"] == MODULE, "fresh module")
    for key in ("source", "audit"):
        require(normal(t[key]) == normal(r[key]) == normal(PINS[key])
                and m[key + "_git"] == normal(PINS[key])["git_blob"], "complete " + key + " identity")
    require(normal(r["dependency_plan"]) == normal(PINS["plan"])
            and m["plan_git"] == normal(PINS["plan"])["git_blob"], "reviewed plan identity")
    plan_bytes = (W / "input/source_packet/dependency_plan.json").read_bytes()
    exact(plan_bytes, normal(PINS["plan"]))
    require(plan_bytes == read("inputs/author/dependency_plan.json"), "whole plan body")
    plan = json.loads(plan_bytes)
    pt = plan["target"]
    require(pt["module"] == MODULE and plan["provider_count"] == 130
            and plan["graph_count"] == 131, "frozen plan scope")
    for key in ("source", "audit"):
        require(normal(pt[key]) == normal(t[key]), "plan/target " + key)
    for key in ("full_theorem_assertions", "definition_signatures", "definition_body_assertions"):
        require(type(t[key]) is int and t[key] == pt[key] == 2, "full2+2 target field " + key)
    require(pt["axiom_endpoint_count"] == 4 and t["theorem_endpoints"] == pt["theorem_endpoints"] == TE
            and t["definition_endpoints"] == pt["definition_endpoints"] == DE
            and t["endpoints"] == ENDPOINTS, "four complete endpoint lists")
    if "source_endpoints" in t:
        require(t["source_endpoints"] == ENDPOINTS, "source endpoint list")
    require(t["imports"] == pt["imports"], "target imports")
    selected = {}
    for key, filename in (("source", "BThirteenZeroElevenReturn.lean"),
                          ("audit", "BThirteenZeroElevenReturn.full2.audit.lean")):
        require(isinstance(t[key + "_path"], str), "fresh selected " + key + " path")
        p = Path(t[key + "_path"])
        if not p.is_absolute():
            p = W / p
        require(p.resolve().is_relative_to(W.resolve()) and not p.is_symlink(),
                "fresh selected path outside context or symlink")
        b = p.read_bytes()
        exact(b, normal(PINS[key]))
        require(b == read("inputs/author/" + filename), "whole reviewed/fresh " + key + " body")
        selected[key] = b.decode("utf-8")
    source, audit = selected["source"], selected["audit"]
    types_bytes = read("inputs/author/public_types.json")
    bodies_bytes = read("inputs/author/expanded_predicates.json")
    exact(types_bytes, normal(PINS["public_types"]))
    exact(bodies_bytes, normal(PINS["expanded_predicates"]))
    types, bodies = json.loads(types_bytes), json.loads(bodies_bytes)
    require(set(types) == set(THEOREMS) and set(bodies) == set(PREDICATES), "complete declaration names")
    for name in THEOREMS:
        require(isinstance(types[name], str) and bool(types[name]), "complete theorem type")
        declaration = "theorem " + name + "\n" + types[name] + " := by\n"
        assertion = "example\n" + types[name] + " :=\n  " + name + " t n d room can head"
        require(source.count(declaration) == 1 and audit.count(assertion) == 1,
                "literal complete theorem type/audit: " + name)
    for name in PREDICATES:
        require(isinstance(bodies[name], str) and bool(bodies[name]), "complete predicate body")
        marker = "def " + name + " (t n : Nat) (d : Nat → Nat) : Prop :=\n"
        require(source.count(marker) == 1, "complete predicate signature")
        start = source.index(marker) + len(marker)
        end = source.find("\ntheorem ", start)
        require(end > start and source[start:end].strip() == bodies[name], "whole predicate body")
        assertion = name + " t n d =\n  (" + bodies[name] + ") := rfl"
        signature = "#check (" + name + " : Nat → Nat → (Nat → Nat) → Prop)"
        require(audit.count(assertion) == 1 and audit.count(signature) == 1,
                "literal complete predicate equality/signature: " + name)
    for text, label in ((source, "source"), (audit, "audit")):
        printed = [line[len("#print axioms "):] for line in text.splitlines()
                   if line.startswith("#print axioms ")]
        require(printed == ENDPOINTS, label + " axiom endpoints")
    require([line[len("import "):] for line in source.splitlines() if line.startswith("import ")]
            == pt["imports"], "source import text")
    require(sum(line.startswith("example") for line in audit.splitlines()) == 4
            and sum(line.startswith("#check ") for line in audit.splitlines()) == 2
            and audit.count(" := rfl") == 2, "complete full2+2 audit structure")
    return {"status": "BOUND_EXACT_13011_SOURCE_PEER",
            "original_observed_checks": {"passed": 402, "failed": 0},
            "assessments_bound": 20, "peer_payloads_bound": 165,
            "original_raw_check_array_reconstructed": False,
            "original_mathematical_peer_reexecuted": False,
            "metadata_verifier_executed": False, "native_actions": 0}
