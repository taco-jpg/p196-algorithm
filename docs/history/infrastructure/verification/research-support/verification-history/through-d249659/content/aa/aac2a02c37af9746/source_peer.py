"""Read-only completed214126/10150 peer binding; no mathematical or native execution."""
import json
import re
from pathlib import Path, PurePosixPath

SPECS = json.loads(r'''[
  {
    "short": "214126",
    "module": "P196.Direct196Overflow.BTwoFourteenTwelveSixReturn",
    "map": {
      "bytes": 9169,
      "sha256": "9c5885cc651a9ef04a3af97206c1c33b2512078189026b8b41deadd8bc27d3f1",
      "blob": "a300f7a4d6873db7c7ad2d0af530067beb3be3f4"
    },
    "report": {
      "bytes": 13943,
      "sha256": "412ba87fe18484e2dadaaaec34e7429317207e2a4f86b843a7c3a062d5e9f7e4",
      "blob": "6fd2f39cc696672a1f2147f73a19052b2e40aaaf"
    },
    "source": {
      "bytes": 13296,
      "sha256": "18b59fabbf3278cf59d924d0f123720375fa58603e813d726eaebb22f7d30522",
      "blob": "7dd73de081bf608591a00154b26892dc5bf5a8b7"
    },
    "audit": {
      "bytes": 4392,
      "sha256": "937485183e67821cdf70d096c1554bc307e7ed92e1d4b5c29efe380fd8c17431",
      "blob": "be15980f1ab0cdb9995fd16726e2fe9e930eecc7"
    },
    "plan": {
      "bytes": 190609,
      "sha256": "841f21f6395a6351742562eefa7580d438d39f6b9565c7be805d602d9445f078",
      "blob": "704170e1c925a21a7b540ae89b34d42c52c742fe"
    },
    "full": 2,
    "predicates": 2,
    "endpoints": [
      "Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_one_seven_six_three",
      "Direct196Overflow.BTwoFourteenTwelveSixReturn.previous_two_fourteen_twelve_six",
      "Direct196Overflow.BTwoFourteenTwelveSixReturn.OneSevenSixThreeEarlierAt",
      "Direct196Overflow.BTwoFourteenTwelveSixReturn.TwoFourteenTwelveSixEarlierAt"
    ],
    "peer_files": 20
  },
  {
    "short": "10150",
    "module": "P196.Direct196Overflow.BTenFifteenZeroFourth",
    "map": {
      "bytes": 15721,
      "sha256": "f85c6790263c79a1c15032b16bce8d421022073f5baf3ac5f8707a2ffca89eb4",
      "blob": "ffeced6e7b89b618fb5ec0c45c7a7a91f2f3b653"
    },
    "report": {
      "bytes": 98457,
      "sha256": "7926180d44a66d223cc7b454522fa1920303660ea361a2aa93b69fdad5485c29",
      "blob": "38a767e234549c102b3be6ad722d576cd96749cc"
    },
    "source": {
      "bytes": 8841,
      "sha256": "9b9ea7e5d4e20fcbf20572681d5808f0cf71960c4a1027e119405a700c90274e",
      "blob": "84e795f844560c4a20881f6337787d6c19d6d458"
    },
    "audit": {
      "bytes": 1855,
      "sha256": "003557ba2e3067d307bbb7a7302588e1a213f6f910bbcebc53e0db5d32bb10a6",
      "blob": "e725e6cf97fd529864fa5f4dd348400e43339bda"
    },
    "plan": {
      "bytes": 190528,
      "sha256": "60980d8522648e1bc6e73f8b10f5c6679811a4e100d0f869b4b6d4138915372d",
      "blob": "9c26e4d33364e6bac6c926b457ce0699dbc08c39"
    },
    "full": 3,
    "predicates": 0,
    "endpoints": [
      "Direct196Overflow.BTenFifteenZeroFourth.actual_five_seven_ten_fourth_lower",
      "Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_fourth_profile",
      "Direct196Overflow.BTenFifteenZeroFourth.actual_ten_fifteen_zero_three_family_impossible"
    ],
    "peer_files": 36
  }
]''')

def _normal(p):
    return {"bytes": p["bytes"], "sha256": p["sha256"],
            "git_blob": p.get("git_blob", p.get("blob"))}

def _owned(root, relative, need):
    p = PurePosixPath(relative)
    need(not p.is_absolute() and ".." not in p.parts, "relative owned metadata path")
    path = root.joinpath(*p.parts)
    need(path.resolve().is_relative_to(root.resolve()), "metadata resolves inside assigned root")
    return path

def _read(root, relative, expected, exact, need):
    b = _owned(root, relative, need).read_bytes()
    exact(b, expected)
    return b

def _target(W, row, expected, exact, need):
    need(_normal(row) == _normal(expected), "target tuple equals exact reviewed tuple")
    relative = row.get("relative_path")
    if relative is None:
        p = Path(row["path"])
        if p.is_absolute():
            need(p.resolve().is_relative_to(W.resolve()), "target lies in owned context")
            relative = p.resolve().relative_to(W.resolve()).as_posix()
        else:
            relative = p.as_posix()
    return _read(W, relative, expected, exact, need).decode("utf-8")

def _delta(old, new, edits, need, label):
    forward = old
    for e in edits:
        need(forward.count(e["old"]) == 1, label + " exact forward occurrence")
        forward = forward.replace(e["old"], e["new"], 1)
    need(forward == new, label + " complete forward transform")
    inverse = new
    for e in reversed(edits):
        need(inverse.count(e["new"]) == 1, label + " exact inverse occurrence")
        inverse = inverse.replace(e["new"], e["old"], 1)
    need(inverse == old, label + " complete inverse transform")

def verify_source_peers(C, W, exact, need):
    """Authenticate completed peers and exact source contracts; execute no peer script."""
    W = Path(W)
    need(len(C["targets"]) == 2, "exact fixed2 count")
    need([t["module"] for t in C["targets"]] == [s["module"] for s in SPECS],
         "order is BTwoFourteenTwelveSixReturn then BTenFifteenZeroFourth")
    tables = []
    for s, t in zip(SPECS, C["targets"]):
        tag = s["short"]
        D = W / "peers" / tag
        m = json.loads(_read(D, "path_map.json", s["map"], exact, need))
        need(isinstance(m["files"], list) and len(m["files"]) == s["peer_files"],
             tag + " complete original peer payload count")
        files = {}
        for row in m["files"]:
            name = row["relative_path"]
            need(name not in files, tag + " unique peer path " + name)
            files[name] = _read(D, name, row, exact, need)
        exact(files["review.json"], s["report"])
        r = json.loads(files["review.json"])
        p = json.loads(_read(W, "input/source_plans/" + tag + ".json", s["plan"], exact, need))
        source = _target(W, t["source"], s["source"], exact, need)
        audit = _target(W, t["audit"], s["audit"], exact, need)
        need(t["endpoints"] == p["target"]["axiom_endpoints"] == s["endpoints"],
             tag + " exact full endpoint sequence")
        need(p["target"]["module"] == s["module"], tag + " reviewed module")
        for k in ("source", "audit"):
            need(_normal(p["target"][k]) == _normal(s[k]), tag + " own plan tuple " + k)
        need((p["target"]["full_theorem_assertions"], p["target"]["definition_signatures"],
              p["target"]["definition_body_assertions"]) == (s["full"], s["predicates"], s["predicates"]),
             tag + " complete frozen full-type/body accounting")
        need(len(p["providers"]) == p["accepted_provider_count"] == 124
             and p["pending_provider_count"] == 0 and p["node_count"] == 125,
             tag + " old124-only125-node graph")
        tables.append(p["providers"])
        graph, order = p["graph"], p["topological_order"]
        need(set(graph) == set(p["providers"]) | {s["module"]}
             and len(order) == 125 and set(order) == set(graph), tag + " exact graph nodes")
        pos = {name: i for i, name in enumerate(order)}
        need(all(graph[name] == row["imports"] for name, row in p["providers"].items()),
             tag + " all accepted import records literal")
        need(re.findall(r"^import\s+(\S+)", source, re.M) == p["target"]["imports"]
             == graph[s["module"]], tag + " exact direct imports")
        for name, parents in graph.items():
            for parent in parents:
                if parent.startswith("P196."):
                    need(parent in pos and pos[parent] < pos[name], tag + " topological edge")
                else:
                    need(parent in ("Lean", "Std") or parent.startswith(("Lean.", "Std.")),
                         tag + " only Lean/Std runtime roots")
        seen = set()
        def visit(name):
            if not name.startswith("P196.") or name in seen:
                return
            seen.add(name)
            for parent in graph[name]:
                visit(parent)
        visit(s["module"])
        need(seen == set(graph), tag + " exact transitive closure")
        need(sum(q.startswith("P196.") for row in p["providers"].values() for q in row["imports"]) == 192
             and sum(q.startswith("P196.") for row in graph.values() for q in row) == 193,
             tag + "192 provider edges and193 total project edges")

        if tag == "214126":
            need(m["schema"] == "p196.independent-source-review.path-map.v1"
                 and r["schema"] == "p196.214126.independent-source-api-review.v1",
                 "214126 exact peer schemas")
            need(m["status"] == r["status"] == "PASS_SOURCE_ONLY_NATIVE_PENDING",
                 "214126 historical source-only status")
            need(r["reviewer"] == "/root/lean_environment" and r["author"] == "/root",
                 "214126 source/reviewer roles")
            need((m["passed"], m["failed"], r["passed"], r["failed"]) == (749, 0, 749, 0),
                 "214126 original749/0")
            need(m["unresolved_findings"] == 0 and isinstance(r["unresolved_findings"], list)
                 and r["unresolved_findings"] == [], "214126 exact findings list/count schemas")
            raw = json.loads(files["checks.json"])
            need(raw["passed"] == 749 and raw["failed"] == 0 and len(raw["checks"]) == 749
                 and all(x["passed"] is True for x in raw["checks"]), "214126 recorded whole checks")
            assessments = json.loads(files["assessments.json"])
            need(assessments == r["assessments"] and len(assessments) == 24
                 and m["substantive_assessments"] == r["substantive_assessments"] == 24
                 and all(x["verdict"] == "PASS" and x["assessment"] for x in assessments),
                 "214126 complete24 assessments")
            contract = json.loads(files["contracts.json"])
            need(contract == r["exact_public_contracts"], "214126 exact complete contract")
            headers, bodies, signatures = (contract["headers"], contract["predicate_bodies"],
                                           contract["predicate_signatures"])
            for field, key in (("candidate_source", "source"), ("candidate_audit", "audit"),
                               ("candidate_plan", "plan")):
                need(_normal(r[field]) == _normal(s[key]), "214126 report identity " + key)
            need(r["source_graph"] == {"accepted_providers": 124, "pending_providers": 0,
                 "nodes": 125, "provider_P196_edges": 192, "external_runtime_roots": ["Lean", "Std"]},
                 "214126 recorded graph qualification")
            need((r["full_theorem_assertions"], r["predicate_signatures"],
                  r["predicate_body_assertions"], r["axiom_endpoints"]) == (2, 2, 2, 4),
                 "214126 complete full2 and two predicates")
            need(r["roles"]["candidate_authorship"] == "Root"
                 and r["roles"]["candidate_edits_by_reviewer"] == 0
                 and bool(r["roles"]["historical_participation"]),
                 "214126 original ancestor authorship disclosure retained")
            for key in ("native_actions", "candidate_edits", "accepted_provider_rebuilds",
                        "accepted_provider_replays", "provider_object_byte_reads"):
                need(r[key] == 0, "214126 original zero action " + key)
        else:
            need(m["schema"] == "p196.10150-independent-review-publication.v1",
                 "10150 exact peer-map schema")
            need(m["status"] == r["status"] == "PASS_SOURCE_API_NATIVE_PENDING",
                 "10150 original source-only status")
            need(m["reviewer"] == r["reviewer"] == "/root/lean_environment/retained169_scope_check"
                 and m["source_author"] == r["source_author"] == "/root",
                 "10150 exact source/reviewer roles")
            need((m["check_count"], m["failure_count"], r["check_count"], r["failure_count"])
                 == (659, 0, 659, 0), "10150 original659/0")
            raw = json.loads(files["checks.json"])
            need(raw["passed"] == 659 and raw["failed"] == 0
                 and raw["checks"] == r["checks"] and len(r["checks"]) == 659
                 and all(x["pass"] is True for x in r["checks"]), "10150 complete recorded check array")
            assessments = json.loads(files["mathematical_assessments.json"])
            need(assessments["assessments"] == r["mathematical_api_assessments"]
                 and len(assessments["assessments"]) == assessments["count"] ==
                 r["assessment_count"] == m["assessment_count"] == 22, "10150 complete22 assessments")
            need(isinstance(r["findings"], list) and r["findings"] == []
                 and r["unresolved_findings"] == m["unresolved_findings"] == 0
                 and len(r["resolved_findings"]) == 2, "10150 original resolved findings preserved")
            contract = json.loads(files["public_contracts.json"])
            need(contract == r["public_contracts"] and contract["predicate_count"] == 0,
                 "10150 whole reviewed public types")
            headers, bodies, signatures = contract["full_public_headers"], {}, {}
            for field, key in (("source", "source"), ("audit", "audit"), ("dependency_plan", "plan")):
                need(_normal(r[field]) == _normal(s[key]), "10150 report identity " + key)
            need(r["graph"]["providers"] == 124 and r["graph"]["nodes"] == 125
                 and r["graph"]["project_edges"] == 193
                 and r["graph"]["literal_original124_records"] is True, "10150 recorded literal124 graph")
            delta, findings = json.loads(files["exact_delta.json"]), json.loads(files["original_findings.json"])
            need(len(delta["edits"]) == 5 and len(delta["audit_edits"]) == 2
                 and len(findings["findings"]) == 2 and delta["source_net_bytes"] == 92
                 and delta["audit_net_bytes"] == 0, "10150 exact original and corrected payload scope")
            need(delta["public_headers_literal"] is True and delta["audit_example_types_literal"] is True,
                 "10150 complete public contracts unchanged in original correction")
            need(delta["native_failure_imputed"] is False and findings["native_failure_imputed"] is False
                 and m["original_native_failure_imputed"] is False, "10150 no invented native failure")
            _delta(files["original/source.lean.txt"].decode("utf-8"), source, delta["edits"], need, "10150 source")
            _delta(files["original/full3.audit.lean.txt"].decode("utf-8"), audit, delta["audit_edits"], need, "10150 audit")
            for key in ("native_actions", "accepted_provider_rebuilds", "accepted_provider_replays"):
                need(r[key] == m[key] == 0, "10150 original zero action " + key)
            need(r["compiler_or_checker_invoked"] is False and r["old_peer_script_executed"] is False,
                 "10150 original no native or old-checker replay")
        need(len(headers) == s["full"] and len(bodies) == len(signatures) == s["predicates"],
             tag + " complete contract counts")
        for name, header in headers.items():
            need("theorem " + name + header + " := by" in source, tag + " complete source type " + name)
            need("example" + header + " :=" in audit, tag + " complete imported type " + name)
        for name, definition in bodies.items():
            need(definition in source, tag + " complete source predicate " + name)
            need(name + " t n d = (\n" + definition + ") := rfl" in audit,
                 tag + " complete body assertion " + name)
            need("#check (" + name + " : " + signatures[name] + ")" in audit,
                 tag + " full predicate signature " + name)
        need(len(re.findall(r"^example\b", audit, re.M)) == s["full"] + s["predicates"]
             and len(re.findall(r"^#check\b", audit, re.M)) == s["predicates"],
             tag + " exact full audit assertion count")
        for label, text in (("source", source), ("audit", audit)):
            need(re.findall(r"^#print axioms (\S+)\s*$", text, re.M) == s["endpoints"],
                 tag + " exact " + label + " endpoint list")
        if "theorem_endpoints" in t:
            need(t["theorem_endpoints"] == s["endpoints"][:s["full"]],
                 tag + " theorem-only endpoint field")
    need(tables[0] == tables[1], "both selected plans retain exactly the same124 accepted records")
    return {"status": "COMPLETED_PEERS_BOUND_WITHOUT_REEXECUTION",
            "modules": [s["module"] for s in SPECS], "full_theorems": 5,
            "predicate_signatures": 2, "predicate_body_assertions": 2, "axiom_endpoints": 7}
