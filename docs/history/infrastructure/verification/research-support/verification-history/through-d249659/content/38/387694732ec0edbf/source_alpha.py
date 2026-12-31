"""Read-only binding of the three687 alpha-only source repair and its peer.

This helper reads only owned source/audit/plan and peer metadata. It does not
traverse provider records, touch provider binaries, run Lean, or mutate files.
The accepted generic15915 is deliberately outside this target list.
"""
from pathlib import Path
import hashlib
import json
import re

_REPAIR = "b291b24417a09c397a57387ff6d60c391ff5bfcc"
_PEER_MAP = "de27213810023a7f88bc6be35af17ddf04c5e8ee"
_ORDER = (
    "P196.Direct196Overflow.BSixEightSevenSelectedGrowing",
    "P196.Direct196Overflow.BSixEightSevenHighGrowing",
    "P196.Direct196Overflow.BSixEightSevenFifteenHistory",
)


def verify_alpha_peers(C, W, exact, need):
    W = Path(W).resolve()
    checks = []
    consumed = []

    def check(ok, message):
        need(bool(ok), message)
        checks.append({"check": message, "pass": True})

    def identity(pin):
        return (pin.get("bytes"), pin.get("sha256"), pin.get("git_blob"))

    def descriptor_path(d):
        if isinstance(d, str):
            return d
        check(isinstance(d, dict), "alpha descriptor is a mapping")
        value = d.get("relative_path", d.get("path"))
        check(isinstance(value, str) and value, "alpha descriptor has an owned path")
        return value

    def pin_of(d):
        check(isinstance(d, dict), "alpha pin descriptor is a mapping")
        p = d.get("pin", d)
        check(isinstance(p, dict) and isinstance(p.get("bytes"), int)
              and isinstance(p.get("sha256"), str), "alpha pin has byte and SHA fields")
        return p

    authority = C.get("authority_inputs")
    check(isinstance(authority, (list, dict)), "authority_inputs inventories owned metadata")
    entries = list(authority.values()) if isinstance(authority, dict) else authority
    authority_by_path = {}
    for item in entries:
        check(isinstance(item, dict), "authority input is a pinned descriptor")
        rel = descriptor_path(item)
        check(rel not in authority_by_path, "authority input path is unique: " + rel)
        authority_by_path[rel] = pin_of(item)

    def owned(rel, pin, *, target=False):
        p = (W / rel).resolve()
        check(p.is_relative_to(W), "alpha input remains inside owned root: " + rel)
        check(p.is_file(), "alpha input exists: " + rel)
        if not target:
            check(rel in authority_by_path, "alpha metadata is in authority_inputs: " + rel)
            check(identity(authority_by_path[rel]) == identity(pin),
                  "authority pin matches alpha descriptor: " + rel)
        b = p.read_bytes()
        exact(b, pin)
        if pin.get("git_blob"):
            git = hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()
            check(git == pin["git_blob"], "alpha Git identity: " + rel)
        consumed.append({"relative_path": rel, "bytes": len(b),
                         "sha256": hashlib.sha256(b).hexdigest(),
                         "git_blob": pin.get("git_blob")})
        return b

    alpha = C.get("alpha_repair")
    check(isinstance(alpha, dict), "alpha_repair is present")
    rd, md = alpha["record"], alpha["peer_map"]
    rp, mp = pin_of(rd), pin_of(md)
    check(rp.get("git_blob") == _REPAIR, "exact original alpha repair record")
    check(mp.get("git_blob") == _PEER_MAP, "exact completed alpha peer map")
    raw_record = owned(descriptor_path(rd), rp)
    raw_map = owned(descriptor_path(md), mp)
    R, M = json.loads(raw_record), json.loads(raw_map)
    check(R.get("schema") == "p196.next687.three-binder-alpha-repairs.v1",
          "repair record schema")
    check(R.get("original_session") == 51536, "measured selected failure session")
    check(R.get("accepted_generic_replay") is False and R.get("native_actions") == 0,
          "repair record excludes accepted generic replay")
    rows = R.get("rows")
    check(isinstance(rows, list) and len(rows) == 3, "exactly three repair subjects")
    check(tuple(r["module"] for r in rows) == _ORDER, "original selected/high/saturated order")
    check(M.get("status") == "PASS_SOURCE_DELTA_NATIVE_PENDING", "completed source-only peer")
    check(M.get("checks") == {"passed": 78, "failed": 0, "assessments": 4},
          "completed peer78/0 plus4 assessments")
    check(M.get("repair_record") == _REPAIR, "peer binds exact repair record")

    peer_root = Path(descriptor_path(md)).parent
    payloads = {}
    check(len(M.get("files", [])) == 4, "four complete peer payloads")
    for item in M["files"]:
        rel = (peer_root / item["relative_path"]).as_posix()
        payloads[item["relative_path"]] = owned(rel, item)
    check(set(payloads) == {"check.js", "inputs.json", "report.json", "README.md"},
          "complete reproducible peer payload set")
    report = json.loads(payloads["report.json"])
    inputs = json.loads(payloads["inputs.json"])
    check(report.get("status") == "PASS_SOURCE_DELTA_NATIVE_PENDING"
          and report.get("passed") == 78 and report.get("failed") == 0,
          "exact executed passing report")
    check(len(report.get("checks", [])) == 78
          and all(x.get("pass") is True for x in report["checks"]),
          "all78 actual report checks passed")
    check(len(report.get("assessments", [])) == 4, "four complete peer assessments")
    check(inputs.get("repair_record").encode("utf-8") == raw_record,
          "peer embedded repair record is literal")
    check(report.get("native_actions") == 0 and report.get("provider_replays") == 0,
          "peer has no native or provider replay claim")

    targets = C.get("targets")
    check(isinstance(targets, list) and len(targets) == 3, "fresh context has remaining3 only")
    check(tuple(t.get("module") for t in targets) == _ORDER,
          "fresh targets exclude accepted generic15915")

    def target_pin(target, primary, alternate=None):
        d = target.get(primary)
        if d is None and alternate is not None:
            d = target.get(alternate)
        return pin_of(d)

    def contracts(s):
        matches = list(re.finditer(r"^(theorem|def) ([A-Za-z0-9_]+)", s, re.M))
        out = []
        for i, match in enumerate(matches):
            end = matches[i + 1].start() if i + 1 < len(matches) else len(s)
            body = s[match.start():end]
            if match.group(1) == "theorem":
                at = body.find(":= by")
                check(at >= 0, "public theorem has a complete proof boundary")
                body = body[:at].rstrip()
            else:
                body = re.split(r"^#print|^end ", body, flags=re.M)[0].rstrip()
            out.append({"name": match.group(2), "body": body})
        return out

    def frozen_target(plan, module):
        collection = plan.get("targets")
        if isinstance(collection, dict):
            row = collection.get(module)
            if row is None:
                candidates = [r for r in collection.values()
                              if isinstance(r, dict) and r.get("module") == module]
                check(len(candidates) == 1, "one frozen target matches module")
                row = candidates[0]
        elif isinstance(collection, list):
            candidates = [r for r in collection if r.get("module") == module]
            check(len(candidates) == 1, "one frozen target matches module")
            row = candidates[0]
        else:
            row = plan.get("target")
            check(isinstance(row, dict) and row.get("module") == module,
                  "recognized single frozen target schema")
        check(isinstance(row, dict), "frozen target row is present")
        return row

    for target, row in zip(targets, rows):
        short = row["short"]
        expected_count = {"selected": 3, "high": 3, "saturated": 4}[short]
        old_rel = "input/alpha/original/" + short + ".lean.txt"
        original = owned(old_rel, row["original_source"]).decode("utf-8")
        source_pin = target_pin(target, "source", "source_pin")
        audit_pin = target_pin(target, "audit", "audit_pin")
        plan_pin = target.get("source_plan", target.get("plan", target.get("source_plan_pin")))
        plan_pin = pin_of(plan_pin)
        check(identity(source_pin) == identity(row["selected_source"]),
              short + ": exact selected source pin")
        check(identity(audit_pin) == identity(row["unchanged_audit"]),
              short + ": exact unchanged audit pin")
        source = owned(target["source_path"], source_pin, target=True).decode("utf-8")
        audit = owned(target["audit_path"], audit_pin, target=True).decode("utf-8")
        raw_plan = owned(target["source_plan_path"], plan_pin, target=True)
        plan_target = frozen_target(json.loads(raw_plan), target["module"])
        check(identity(plan_target["source"]) == identity(row["original_source"]),
              short + ": frozen original plan source remains literal")
        check(identity(plan_target["audit"]) == identity(row["unchanged_audit"]),
              short + ": frozen original plan audit remains literal")
        check(row["old_token"] == "prefix" and row["new_token"] == "sourcePrefix"
              and row["replacements"] == expected_count, short + ": exact alpha replacement record")
        check(len(re.findall(r"\bprefix\b", original)) == expected_count,
              short + ": exact original whole-token count")
        check(not re.search(r"\bsourcePrefix\b", original), short + ": no new-name capture")
        check(re.sub(r"\bprefix\b", "sourcePrefix", original) == source,
              short + ": complete source forward equality")
        check(re.sub(r"\bsourcePrefix\b", "prefix", source) == original,
              short + ": complete source inverse equality")
        check(not re.search(r"\bprefix\b", source), short + ": reserved bare token removed")
        old_contracts, new_contracts = contracts(original), contracts(source)
        check(old_contracts == new_contracts, short + ": full public contracts are literal")
        check(len(new_contracts) == 2
              and sum(x["body"].startswith("def ") for x in new_contracts) == 1
              and sum(x["body"].startswith("theorem ") for x in new_contracts) == 1,
              short + ": complete full1/predicate1 scope")
        check(all(not re.search(r"\b(prefix|sourcePrefix)\b", x["body"])
                  for x in new_contracts), short + ": alpha sites occur only in proofs")
        check(re.findall(r"^import .+$", original, re.M)
              == re.findall(r"^import .+$", source, re.M), short + ": imports literal")
        check(re.findall(r"^#print axioms .+$", original, re.M)
              == re.findall(r"^#print axioms .+$", source, re.M), short + ": axiom prints literal")
        peer_subject = inputs["subjects"][short]
        check(peer_subject["original"] == original and peer_subject["selected"] == source
              and peer_subject["audit"] == audit, short + ": completed peer binds exact full bodies")
        check(report["contracts"][short] == new_contracts,
              short + ": complete peer public contracts match")
        expected_status = "STRICT_BUILD_FAILED_IN_51536" if short == "selected" else "NOT_RUN"
        check(row["original_status"] == expected_status,
              short + ": original failure versus unattempted boundary preserved")
        check(row["native_actions"] == 0, short + ": repair has no native claim")

    return {
        "schema": "p196.next687.source-alpha-helper-report.v1",
        "status": "PASS_SOURCE_ALPHA_PEER_BINDING",
        "passed": len(checks), "failed": 0, "checks": checks,
        "consumed": consumed,
        "peer_map": _PEER_MAP, "repair_record": _REPAIR,
        "qualified_original": "Selected failed in51536; high/saturated NOT_RUN; accepted generic15915 excluded.",
        "native_actions": 0, "provider_reads": 0, "provider_replays": 0,
        "file_mutations": 0,
    }

