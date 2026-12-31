"""Read-only binding of Frontier's completed1242 peer; no proof execution."""
import json
import re
from pathlib import PurePosixPath

PINS = {
  "peer_map": {
    "bytes": 2898,
    "sha256": "e1ddc0b8a271a9c3d66042c174cd3304f5b485574916f1d163129c5d7680444e",
    "git_blob": "09aa27d8520ff3a66bb45b304b6cdf73680b4b88"
  },
  "report": {
    "bytes": 14289,
    "sha256": "cb2cacdee121e10e4b75f0db7abb23b1a59deeef2a1583a20b91f5e12aab66d3",
    "git_blob": "e0945b2b437d858da3ebe47ea61b613c386bd39d"
  },
  "source": {
    "bytes": 3526,
    "sha256": "1882d3b0d5a23c43409691f1e1d71555c4d2c047f4700dbe26e886ec939c29ae",
    "git_blob": "474571e2bfd8f6bd14b962d79bafd75a857a1533"
  },
  "audit": {
    "bytes": 544,
    "sha256": "81ba51daea88266771c2e6d29d8eff747f8b1d491908dbb4d823deacd34d3f10",
    "git_blob": "aae3d89586b72410feeec21e691a37c9aa4aa34f"
  },
  "plan": {
    "bytes": 194516,
    "sha256": "7bff3b36295d8b52ac33cf756e234dd2ec2c6eca31297ce4b2a5325b9aee743b",
    "git_blob": "325b16e6d63fa848f6ca333eee223c05c7e2191c"
  },
  "source_packet": {
    "bytes": 1895,
    "sha256": "7df4faeb2f2afa0e2135ba7f0df20f488a930019ae6b2695f080b6e1e094ca61",
    "git_blob": "0b0d94ec32711df950556ed1122102e3d61905fa"
  }
}
MODULE = "P196.Direct196Overflow.BTwelveFourTwoObstruction"
ENDPOINT = "Direct196Overflow.BTwelveFourTwoObstruction.actual_twelve_four_two_impossible"
STATUS = "PASS_SOURCE_REVIEW_PENDING_TARGET_NATIVE"

def normal(p):
    return dict(bytes=p["bytes"], sha256=p["sha256"],
                git_blob=p.get("git_blob", p.get("blob", p.get("sha"))))

def space(s):
    return " ".join(s.split())

def verify_source_peers(C, W, exact, need):
    root = W / "peers/independent"
    def read(rel, expected):
        q = PurePosixPath(rel)
        need(not q.is_absolute() and ".." not in q.parts, "owned peer path " + rel)
        b = (root / rel).read_bytes()
        exact(b, expected)
        return b
    mp = json.loads(read("path_map.json", PINS["peer_map"]))
    need(mp["schema"] == "p196.1242.independent-source-review.transport.v1",
         "exact1242 peer map schema")
    rows = mp["files"]
    names = [r["relative_path"] for r in rows]
    need(len(rows) == 5 and len(set(names)) == 5 and set(names) ==
         {"review.json", "checks.json", "review_inputs.json", "check_review.js", "README.md"},
         "all five original peer payloads")
    bodies = {r["relative_path"]: read(r["relative_path"], r) for r in rows}
    need(all(r["created"] is True and r["whole_readback_exact"] is True for r in rows),
         "original whole-readback qualification")
    exact(bodies["review.json"], PINS["report"])
    report = json.loads(bodies["review.json"])
    checks = json.loads(bodies["checks.json"])
    inputs = json.loads(bodies["review_inputs.json"])
    need(report["schema"] == "p196.1242.independent-source-api-review.v1" and
         checks["schema"] == "p196.1242.executed-source-review-checks.v1",
         "actual report/check schemas")
    need(mp["status"] == report["status"] == STATUS, "original source-only peer status")
    need(mp["passed"] == report["passed"] == checks["check_count"] ==
         len(checks["checks"]) == 348, "complete original348 checks")
    need(mp["failed"] == report["failed"] == checks["failure_count"] == 0 and
         all(r["passed"] is True for r in checks["checks"]), "all original checks passed")
    need(mp["unresolved_findings"] == 0 and report["findings"] == [],
         "actual findings list empty")
    maths = report["mathematical_api_assessments"]
    need(mp["assessment_count"] == report["assessment_count"] == len(maths) == 15,
         "complete15 mathematical/API assessments")
    need(all(r["status"] == "PASS_SOURCE_REVIEW" and isinstance(r["assessment"], str)
             and r["assessment"] for r in maths), "complete assessment bodies")
    need(mp["source_author"] == report["source_author"] == "Root" and
         mp["reviewer"] == report["reviewer"] == "issue_frontier",
         "candidate and distinct reviewer identities")
    need(mp["prior_donor_authorship_disclosed"] is True and
         report["reviewer_disclosure"].startswith("Prior BTen donor authorship"),
         "prior donor authorship disclosure retained")
    for k in ("native_actions", "kernel_checker_actions", "accepted_provider_rebuilds",
              "accepted_provider_replays", "object_bytes_read", "FwdW3_certificate_replays"):
        need(mp[k] == report[k] == 0, "original zero action field " + k)
    for k in ("native_actions", "provider_rebuilds", "provider_replays",
              "graph_certificate_replays", "object_bytes_read"):
        need(checks[k] == 0, "original check-array zero field " + k)
    need(mp["candidate_edits"] == report["source_edits"] == report["audit_edits"] == 0 and
         report["graph_membership_queries"] == 0, "no edits or duplicate graph query")
    need(mp["accepted621_authority_map"] == "90244f2327ff187b8a9b657c18820572d800dc44",
         "retained actual621 authority reference")
    need(len(C["targets"]) == 1, "singleton1242 target")
    t = C["targets"][0]
    need(t["module"] == mp["module"] == report["module"] == MODULE, "exact target module")
    source = (W / t["source_path"]).read_bytes()
    audit = (W / t["audit_path"]).read_bytes()
    plan_bytes = (W / "input/source_plan.selected.json").read_bytes()
    packet_bytes = (W / "input/source_packet.json").read_bytes()
    for k, b in (("source", source), ("audit", audit), ("plan", plan_bytes),
                 ("source_packet", packet_bytes)):
        exact(b, PINS[k])
    for k in ("source", "audit"):
        need(normal(t[k]) == normal(mp[k]) == normal(report[k]) == PINS[k],
             "selected whole " + k + " matches completed peer")
    need(normal(mp["source_plan"]) == normal(report["source_plan"]) == PINS["plan"],
         "complete original source-plan identity")
    need(source.decode("utf-8") == inputs["candidate"]["source"] and
         audit.decode("utf-8") == inputs["candidate"]["audit"] and
         plan_bytes.decode("utf-8") == inputs["candidate"]["plan"],
         "whole reviewed source/audit/plan bodies literal")
    packet = json.loads(packet_bytes)
    for name, k in (("BTwelveFourTwoObstruction.lean", "source"),
                    ("BTwelveFourTwoObstruction.full1.audit.lean", "audit"),
                    ("dependency_plan.json", "plan")):
        rr = [r for r in packet["paths"] if r["path"] == name]
        need(len(rr) == 1 and normal(rr[0]) == PINS[k], "author packet identity " + k)
    need(packet["status"] == "SOURCE_ONLY_UNCOMPILED" and
         packet["independent_peer"] == "PENDING" and packet["native_gates"] == "NOT_RUN",
         "original author-packet pending labels retained additively")
    plan = json.loads(plan_bytes)
    need(mp["provider_count"] == report["provider_count"] ==
         plan["accepted_provider_count"] == len(plan["providers"]) == 125,
         "exact original125-provider plan")
    need(mp["pending_provider_count"] == report["pending_provider_count"] ==
         plan["pending_provider_count"] == 0, "no pending supplier inferred")
    need(mp["node_count"] == report["node_count"] == plan["node_count"] ==
         len(plan["graph"]) == 126, "exact original126-node graph")
    need(plan["target"]["module"] == MODULE and
         plan["target"]["axiom_endpoints"] == t["theorem_endpoints"] == [ENDPOINT],
         "one exact target endpoint")
    for k, v in (("full_theorem_assertions", 1), ("definition_signatures", 0),
                 ("definition_body_assertions", 0)):
        need(mp[k] == report[k] == plan["target"][k] == v, "full1/no predicates " + k)
    need(mp["axiom_endpoints"] == report["axiom_endpoints"] == 1, "one axiom endpoint")
    s, a = source.decode("utf-8"), audit.decode("utf-8")
    local = ENDPOINT.rsplit(".", 1)[1]
    header = re.search(r"^theorem " + re.escape(local) + r"(.*?) := by", s, re.M | re.S)
    example = re.search(r"^example(.*?) :=\n\s*(.*?)\n#print axioms", a, re.M | re.S)
    need(header is not None and example is not None, "complete source/audit type parser")
    need(space(header.group(1)) == space(report["complete_contracts"]["full_type"]) ==
         space(example.group(1)), "entire reviewed public type equals entire audit type")
    need(example.group(2).strip() ==
         "BTwelveFourTwoObstruction." + local + " t n d can head",
         "full audited public application")
    need(re.findall(r"^#print axioms (.+)$", s, re.M) ==
         re.findall(r"^#print axioms (.+)$", a, re.M) == [ENDPOINT],
         "complete source/audit print lists")
    need(len(re.findall(r"^example\b", a, re.M)) == 1, "one full-type assertion")
    # The separate provider helper authenticates provider/object authority.
    # No original checker, Lean source, or native controller is executed here.
