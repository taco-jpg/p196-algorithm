"""Pure binding for the completed 110111 source peer. No native/provider action."""
from pathlib import Path
import json
import re

PEER_MAP = {"bytes": 3398, "sha256": "40dc4ca3c70107afaffdc53b8261ac2d3f2bedb730a8d421c188a7f8c4077904", "git_blob": "1c09865f0eaf7d161e5d224f6b47d7c32d48eed6"}
SOURCE = {"bytes": 8886, "sha256": "2959405b18ed970a4a633dff8d403ccb80aa50c197762bfec808272d3db3726f", "git_blob": "040ccadd66c2341e5af5aad599f56813406b9e3d"}
AUDIT = {"bytes": 2587, "sha256": "9c066f69d8d6824203b60894944fa4f121b4964a9eb61843cf4602488a6c8925", "git_blob": "4bdecddd67ac918c1ccd59ef0fcfa8975a2e19df"}
PLAN = {"bytes": 190036, "sha256": "3a8b534c19429e43059a2120050a3feacaf22831a0c3692c21f625db4c815a95", "git_blob": "fe17959bbaf61901cb75f7839114f9f5546fa30b"}
MODULE = "P196.Direct196Overflow.BOneTenElevenOneReturn"
NAMESPACE = "Direct196Overflow.BOneTenElevenOneReturn"
THEOREMS = [NAMESPACE + ".previous_one_ten_eleven_one", NAMESPACE + ".actual_one_ten_eleven_one_width"]
DEFINITIONS = [NAMESPACE + ".OneTenElevenOneEarlierAt"]

def verify_source_peers(C, W, exact, need):
    W = Path(W).resolve()
    seen = []
    def owned(relative):
        p = (W / relative).resolve()
        need(p.is_relative_to(W), "110111 peer path escapes owned context")
        need(p.is_file(), "110111 peer body missing: " + str(relative))
        return p
    def read(relative, expected=None):
        p = owned(relative)
        b = p.read_bytes()
        if expected is not None:
            exact(b, expected)
        seen.append(str(p.relative_to(W)))
        return b

    root = "peers/independent"
    peer_map_bytes = read(root + "/path_map.json", PEER_MAP)
    M = json.loads(peer_map_bytes)
    need(M["schema"] == "p196.110111.independent-review.transport.v1", "110111 wrong peer map")
    need(M["status"] == "PASS_SOURCE_REVIEW_PENDING_TARGET_NATIVE", "110111 peer status changed")
    need((M["passed"], M["failed"], M["assessment_count"], M["unresolved_findings"]) == (350, 0, 24, 0), "110111 peer totals changed")
    need((M["provider_count"], M["pending_provider_count"], M["graph_count"]) == (124, 0, 125), "110111 peer graph changed")
    need((M["full_theorem_assertions"], M["definition_signatures"], M["definition_body_assertions"], M["axiom_print_endpoints"]) == (2, 1, 1, 3), "110111 full audit scope changed")
    files = {}
    need(len(M["files"]) == 7, "110111 incomplete peer packet")
    for row in M["files"]:
        rel = row["relative_path"]
        need(rel not in files, "110111 duplicate peer payload")
        files[rel] = read(root + "/" + rel, row)
    need(set(files) == {"README.md", "review.json", "checks.json", "mathematical_assessments.json", "check_review.js", "review_inputs.json", "supplier_contracts.json"}, "110111 peer payload set changed")

    R = json.loads(files["review.json"])
    K = json.loads(files["checks.json"])
    A = json.loads(files["mathematical_assessments.json"])
    I = json.loads(files["review_inputs.json"])
    need((R["static_checks"]["passed"], R["static_checks"]["failed"], R["mathematical_assessments"], R["unresolved_findings"]) == (350, 0, 24, 0), "110111 report totals changed")
    need((K["passed"], K["failed"], len(K["checks"])) == (350, 0, 350) and all(x["pass"] is True for x in K["checks"]), "110111 executed static results differ")
    need(A["count"] == len(A["assessments"]) == 24 and all(x["result"] == "PASS" for x in A["assessments"]), "110111 mathematical assessments differ")
    need(R["pending_parent_count"] == 0 and R["pending_621_imported"] is False and R["pending_335_imported"] is False, "110111 acquired pending parent")
    need(R["source_mutation"] is False and not R["findings"], "110111 source finding/mutation changed")
    for key in ["native_actions", "candidate_edits", "accepted_provider_rebuilds", "accepted_provider_replays"]:
        need(M[key] == 0, "110111 source peer claims unexpected execution")
    need(R["operation_counts"]["native_actions"] == 0, "110111 review is not a native receipt")
    need("BTenEighteenZeroNineReturn" in R["role_disclosure"], "110111 donor authorship disclosure lost")

    targets = C["targets"]
    need(isinstance(targets, list) and len(targets) == 1, "110111 requires one target")
    target = targets[0]
    need(target["module"] == MODULE, "110111 target module changed")
    need(target["theorem_endpoints"] == THEOREMS, "110111 theorem endpoints changed")
    need(target["definition_endpoints"] == DEFINITIONS, "110111 definition endpoints changed")
    source_bytes = read(target["source_path"], SOURCE)
    audit_bytes = read(target["audit_path"], AUDIT)
    plan_bytes = read("input/source_plan.selected.json", PLAN)
    need(source_bytes.decode("utf-8") == I["candidate"]["source"], "110111 source differs from whole reviewed body")
    need(audit_bytes.decode("utf-8") == I["candidate"]["audit"], "110111 audit differs from whole reviewed body")
    need(plan_bytes.decode("utf-8") == I["candidate"]["plan"], "110111 plan differs from whole reviewed body")
    P = json.loads(plan_bytes)
    need((P["accepted_provider_count"], P["pending_provider_count"], P["node_count"]) == (124, 0, 125), "110111 selected graph scope changed")
    need(P["status"] == "SOURCE_ONLY_UNCOMPILED", "110111 historical freeze label changed")
    need(P["target"]["module"] == MODULE, "110111 source-plan target changed")
    need((P["target"]["full_theorem_assertions"], P["target"]["definition_signatures"], P["target"]["definition_body_assertions"]) == (2, 1, 1), "110111 selected audit counts changed")
    need(P["target"]["imports"] == ["Lean", "P196.Direct196Overflow.BTenEighteenZeroNineReturn"], "110111 source imports changed")
    need("P196.Direct196Overflow.BSixTwoOneObstruction" not in P["graph"], "110111 imports pending621")

    source = source_bytes.decode("utf-8")
    audit = audit_bytes.decode("utf-8")
    contracts = json.loads(I["candidate"]["types"])
    headers = {m.group(1): "theorem " + m.group(1) + m.group(2) for m in re.finditer(r"^theorem (\w+)([\s\S]*?) := by", source, re.M)}
    need(headers == contracts["full_public_headers"] and len(headers) == 2, "110111 complete public types changed")
    need(contracts["public_extra_width_premises"] == 0 and contracts["public_extra_time_premises"] == 0, "110111 extra entrance guard")
    for short, header in headers.items():
        assertion = header.replace("theorem " + short, "example", 1) + " :=\n  " + short + " t n d can head"
        need(assertion in audit, "110111 missing complete theorem audit")
    marker = "def OneTenElevenOneEarlierAt (t n : Nat) (d : Nat → Nat) : Prop :=\n"
    need(source.count(marker) == 1, "110111 predicate declaration changed")
    body = source.split(marker, 1)[1].split("\n\ntheorem ", 1)[0]
    need(body == contracts["complete_predicate_body"], "110111 whole predicate differs")
    body_audit = "example (t n : Nat) (d : Nat → Nat) :\n    OneTenElevenOneEarlierAt t n d = (\n" + body + ") := rfl"
    need(body_audit in audit, "110111 complete expanded predicate audit missing")
    need("#check (OneTenElevenOneEarlierAt : Nat → Nat → (Nat → Nat) → Prop)" in audit, "110111 predicate signature audit missing")
    for endpoint in THEOREMS + DEFINITIONS:
        line = "#print axioms " + endpoint
        need(source.splitlines().count(line) == 1 and audit.splitlines().count(line) == 1, "110111 axiom print coverage differs")
    need(not re.search(r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b", source + audit), "110111 unexpected proof escape")
    need("SOURCE_ONLY" in I["candidate"]["readme"], "110111 freeze status lost")

    return {
        "schema": "p196.110111.source-peer-binding.v1",
        "status": "PASS_EXACT_COMPLETED_SOURCE_PEER_BOUND",
        "module": MODULE,
        "peer_map": PEER_MAP,
        "source": SOURCE,
        "audit": AUDIT,
        "source_plan": PLAN,
        "prior_executed_checks": 350,
        "prior_mathematical_assessments": 24,
        "full_theorem_assertions": 2,
        "definition_signatures": 1,
        "definition_body_assertions": 1,
        "axiom_print_endpoints": 3,
        "source_peer_reexecuted": False,
        "native_acceptance_imputed": False,
        "provider_bytes_read": 0,
        "owned_files_read": sorted(set(seen)),
    }

