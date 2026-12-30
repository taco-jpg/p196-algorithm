#!/usr/bin/env python3
"""Copy the two exact accepted Geometry and DeletingHead objects; never invoke Lean or its checker."""
from pathlib import PurePosixPath
import hashlib, urllib.error, urllib.parse, urllib.request, zipfile

def restore(root, control, token, shared):
    need, parse, check = shared.need, shared.parse, shared.check
    write, save, pin = shared.write, shared.save, shared.pin
    raw = (root / "controls/GEOMETRY_DELETING_PROVIDER.json").read_bytes()
    check(raw, control["files"]["GEOMETRY_DELETING_PROVIDER.json"])
    p = parse(raw)
    need(p["schema"] == "p196.root197.compact-geometry-deleting-accepted.provider.v1" and
         p["status"] == "ACCEPTED_GEOMETRY_DELETING_FROM_EXACT_MATH11" and
         [r["module"] for r in p["modules"]] ==
         ["CompactDonorGeometry", "CompactDeletingHeadMatch"],
         "Wrong accepted supplement")
    result_raw = (root / "controls/GEOMETRY_DELETING_RESULT.json").read_bytes()
    check(result_raw, control["files"]["GEOMETRY_DELETING_RESULT.json"])
    check(result_raw, p["result"])
    result = parse(result_raw)
    need(result["schema"] == "p196.root197.compact-math.original-native.v1" and
         result["status"] == "STOPPED_NO_FURTHER_ENTRY" and result["automatic_resume"] is False and
         result["history"]["head"] == p["head"] and result["history"]["run_id"] == p["run_id"] and
         result["history"]["run_attempt"] == 1 and result["control"] == p["control"] and
         result["source_inputs"] == p["source_inputs"] and
         result["actual_stage_intents"] == p["expected_stage_intents"] and
         result["limits"] == control["stage_limits"], "Wrong original terminal result")
    need([m["module"] for m in result["modules"]] ==
         ["CompactDonorGeometry", "CompactDeletingHeadMatch", "CompactDepth24"] and
         result["modules"][2]["status"] == "STRICT_BUILD_FAILED_NO_ACCEPTANCE" and
         len(result["modules"][2]["stages"]) == 1 and
         result["modules"][2]["stages"][0]["status"] == "FAILED" and
         result["modules"][2]["stages"][0]["exit_code"] == 1 and
         result["modules"][2]["source"] == p["failed_source"],
         "The failed Depth24 attempt is not an exact terminal failure")
    need(abs(result["cumulative_actual_elapsed_seconds"] -
             p["budget"]["prior_actual_seconds"]) < 0.00000001 and
         result["cumulative_debited_seconds"] <= p["budget"]["prior_debit_seconds"] and
         p["budget"]["prior_debit_seconds"] == 1525 and
         control["budget"]["prior_debit_seconds"] >= p["budget"]["prior_debit_seconds"] and
         control["budget"]["prior_debit_seconds"] + control["budget"]["remaining_seconds"] == 19800,
         "Changed provider-lineage or cumulative task debit")
    for key in ("lean", "checker"):
        need(result["runtime"][key]["pin"]["sha256"] == control["runtime"][key + "_sha256"],
             "Original supplement runtime changed")
    common_raw = (root / "controls/PROVIDERS.json").read_bytes()
    check(common_raw, p["common_provider_authority"])
    common = parse(common_raw)
    expected = {r["relative"]: r["pin"] for r in common["objects"]}
    supplement_raw = (root / "controls/SUPPLEMENT.json").read_bytes()
    check(supplement_raw, p["supplement_authority"])
    supplement = parse(supplement_raw)
    need(len(expected) == 77 and len(supplement["modules"]) == 3,
         "Wrong accepted80 source context")
    for row in supplement["modules"]:
        need(row["object"]["relative"] not in expected, "Duplicate existing provider module")
        expected[row["object"]["relative"]] = row["object"]["pin"]
    positive_raw = (root / "controls/POSITIVE_PROVIDER.json").read_bytes()
    check(positive_raw, p["positive_provider_authority"])
    positive = parse(positive_raw)
    need([r["module"] for r in positive["modules"]] == ["CompactPositiveRows"],
         "Wrong accepted PositiveRows context")
    for row in positive["modules"]:
        need(row["object"]["relative"] not in expected, "Duplicate PositiveRows provider")
        expected[row["object"]["relative"]] = row["object"]["pin"]
    boundary_raw = (root / "controls/BOUNDARY_PROVIDER.json").read_bytes()
    check(boundary_raw, p["boundary_provider_authority"])
    boundary = parse(boundary_raw)
    need([r["module"] for r in boundary["modules"]] == ["CompactFiveFlagBoundary"],
         "Wrong accepted Boundary context")
    for row in boundary["modules"]:
        need(row["object"]["relative"] not in expected, "Duplicate Boundary provider")
        expected[row["object"]["relative"]] = row["object"]["pin"]
    windows_raw = (root / "controls/WINDOWS_PROVIDER.json").read_bytes()
    check(windows_raw, p["windows_provider_authority"])
    windows = parse(windows_raw)
    need([r["module"] for r in windows["modules"]] == ["CompactExceptionalFlagWindows"],
         "Wrong accepted Windows context")
    for row in windows["modules"]:
        need(row["object"]["relative"] not in expected, "Duplicate Windows provider")
        expected[row["object"]["relative"]] = row["object"]["pin"]
    for row in p["modules"]:
        need(row["object"]["relative"] not in expected, "Duplicate provider module")
        expected[row["object"]["relative"]] = row["object"]["pin"]
    observed = {r["relative"]: r["pin"] for r in result["objects_observed"]}
    need(len(expected) == len(observed) == 85 and observed == expected,
         "Original85-object import context differs")

    repo = "https://api.github.com/repos/" + p["repository"] + "/"
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "User-Agent": "p196-root197-compact-math-original12"}
    def metadata(path):
        with urllib.request.urlopen(urllib.request.Request(repo + path, headers=headers), timeout=90) as response:
            data = response.read(5000001)
        need(len(data) <= 5000000, "Supplement metadata exceeds bound")
        return parse(data)
    run = metadata("actions/runs/" + str(p["run_id"]))
    need(run["id"] == p["run_id"] and run["head_sha"] == p["head"] and run["run_attempt"] == 1 and
         run["head_branch"] == p["branch"] and run["event"] == "push" and
         run["status"] == "completed" and run["conclusion"] == "failure" and
         run["path"] == p["workflow_path"] and run["repository"]["id"] == p["repository_id"],
         "Supplement run identity or terminal status differs")
    artifact = metadata("actions/artifacts/" + str(p["artifact"]["id"]))
    need(artifact["id"] == p["artifact"]["id"] and artifact["name"] == p["artifact"]["name"] and
         artifact["size_in_bytes"] == p["artifact"]["bytes"] and not artifact["expired"] and
         artifact["digest"] == "sha256:" + p["artifact"]["sha256"] and
         artifact["workflow_run"]["id"] == p["run_id"] and
         artifact["workflow_run"]["head_sha"] == p["head"] and
         artifact["workflow_run"]["head_branch"] == p["branch"] and
         artifact["workflow_run"]["repository_id"] == p["repository_id"] and
         artifact["workflow_run"]["head_repository_id"] == p["repository_id"],
         "Supplement artifact identity differs")
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, response_headers, newurl): return None
    request = urllib.request.Request(repo + "actions/artifacts/" + str(p["artifact"]["id"]) + "/zip",
                                     headers=headers)
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=90)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), "Supplement archive request denied")
        location = error.headers["Location"]
        parts = urllib.parse.urlsplit(location)
        need(parts.scheme == "https" and parts.hostname and not parts.username and not parts.password,
             "Invalid supplement redirect")
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=90)
    archive_path = root / "accepted-geometry-deleting01.zip"
    size, digest = 0, hashlib.sha256()
    with response, archive_path.open("xb") as output:
        while True:
            block = response.read(1048576)
            if not block: break
            size += len(block)
            need(size <= p["artifact"]["bytes"], "Supplement archive exceeds exact size")
            digest.update(block); output.write(block)
    need(size == p["artifact"]["bytes"] and digest.hexdigest() == p["artifact"]["sha256"],
         "Supplement archive digest differs")

    evidence = root / "evidence/geometry_deleting_originals"
    receipts, copied, sources, audits, seen = [], [], [], [], set()
    bindings = {r["path"]: r for r in p["stage_bindings"]}
    need(len(bindings) == len(p["stage_bindings"]) == 7, "Wrong original stage bindings")
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [r.filename for r in infos]
        need(len(names) == len(set(names)), "Duplicate supplement archive member")
        for info in infos:
            path = PurePosixPath(info.filename)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename and
                 ((info.external_attr >> 16) & 0o170000) != 0o120000, "Unsafe supplement member")
        choices = [n for n in names if n in ("evidence/RESULT.json",
                   "root197-compact-math-original11/evidence/RESULT.json")]
        need(len(choices) == 1, "Cannot identify original supplement result")
        prefix = choices[0][:-len("evidence/RESULT.json")]
        by_name = {r.filename: r for r in infos}
        def member(relative, expected_pin, preserve=False):
            path = PurePosixPath(relative)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in relative,
                 "Unsafe selected supplement path")
            name = prefix + relative
            need(name in by_name and not by_name[name].is_dir() and
                 by_name[name].file_size == expected_pin["bytes"], "Missing or wrong-sized supplement member")
            data = archive.read(name)
            check(data, expected_pin)
            if preserve:
                write(evidence / relative, data)
                receipts.append({"path": relative, "pin": pin(data)})
            return data
        need(member("evidence/RESULT.json", p["result"], True) == result_raw, "Original RESULT bytes differ")
        member("controls/CONTROL.json", p["control"], True)
        original_batch = parse(member("controls/BATCH.json", p["source_inputs"], True))
        for pos, module in enumerate(result["modules"]):
            accepted = pos < 2
            row = p["modules"][pos] if accepted else None
            original = original_batch["source_rows"][pos]
            need(module["row"] == pos + 1 and module["module"] == original["module"] and
                 module["source"] == original["source"]["pin"], "Original module/source selection differs")
            expected_names = ["strict-build", "official-same-object-replay", "imported-full-type-axiom-audit"] if accepted else ["strict-build"]
            need([r["stage"] for r in module["stages"]] == expected_names, "Original stage order differs")
            if accepted:
                need(module["status"] == "STRICT_REPLAY_FULL_TYPES_AXIOMS_PASS" and
                     module["source"] == row["source"]["pin"] and module["audit"] == row["audit"]["pin"] and
                     module["object"] == row["object"]["pin"] and
                     set(module["endpoint_axioms"]) == set(row["endpoints"]) and
                     all(set(module["endpoint_axioms"][e]) <= {"propext", "Classical.choice", "Quot.sound"}
                         for e in row["endpoints"]), "Original full acceptance is missing")
            for original_stage in module["stages"]:
                name = original_stage["stage"]
                path = "evidence/modules/%03d-%s/%s.json" % (pos + 1, module["module"], name)
                need(path in bindings and path not in seen, "Unbound original stage")
                seen.add(path)
                binding = bindings[path]
                actual = parse(member(path, binding["pin"], True))
                need(actual == original_stage and actual["limits"] == control["stage_limits"] and
                     actual["credential_variables_forwarded"] == [] and not actual["wall_timeout"] and
                     actual["log"] == binding["log"]["pin"], "Original stage binding differs")
                log = member(binding["log"]["path"], binding["log"]["pin"], True)
                if name == "strict-build":
                    argv = [result["runtime"]["lean"]["path"], "-j1", "-s131072", "-Dprofiler=true",
                            "-Dprofiler.threshold=100", "-DElab.async=false", "-o",
                            p["process_root"] + "/objects/" + module["module"] + ".olean",
                            module["module"] + ".lean"]
                elif name == "official-same-object-replay":
                    argv = [result["runtime"]["checker"]["path"], "-v", module["module"]]
                else:
                    argv = [result["runtime"]["lean"]["path"], "-j1", "-s131072",
                            p["process_root"] + "/" + row["audit"]["relative"]]
                need(actual["argv"] == argv and actual["cwd"] == p["process_root"] + "/sources",
                     "Original command differs")
                need((actual["status"] == "PASS" and actual["exit_code"] == 0 and
                      b"declaration uses 'sorry'" not in log) if accepted else
                     (actual["status"] == "FAILED" and actual["exit_code"] == 1),
                     "Original stage is neither accepted nor the exact known failure")
            if accepted:
                source = member(row["source"]["relative"], row["source"]["pin"])
                audit = member(row["audit"]["relative"], row["audit"]["pin"])
                relative = row["module"] + ".lean"
                write(root / "sources" / relative, source)
                write(root / row["audit"]["relative"], audit)
                obj = row["object"]
                write(root / "objects" / obj["relative"], member("objects/" + obj["relative"], obj["pin"]))
                sources.append({"module": row["module"], "relative": relative, "pin": row["source"]["pin"],
                                "restored_from": p["artifact"]["id"]})
                audits.append({"relative": row["audit"]["relative"], "pin": row["audit"]["pin"]})
                copied.append(obj)
        need(seen == set(bindings) and len(copied) == 2, "Incomplete supplemental restoration")
    archive_path.unlink()
    out = {"status": "EXACT_ACCEPTED_GEOMETRY_DELETING_RESTORED_NO_NATIVE_CALLS",
           "geometry_deleting_manifest": pin(raw), "common_provider_authority": p["common_provider_authority"],
           "supplement_authority": p["supplement_authority"],
           "positive_provider_authority": p["positive_provider_authority"],
           "boundary_provider_authority": p["boundary_provider_authority"],
           "windows_provider_authority": p["windows_provider_authority"],
           "original_result": p["result"], "artifact": p["artifact"], "archive_digest_verified": True,
           "archive_prefix": prefix, "objects": copied, "sources": sources, "audits": audits,
           "original_receipts": receipts, "accepted_stage_receipts": 6, "known_failed_stage_receipts": 1,
           "provider_compilations": 0, "provider_replays": 0, "provider_audit_invocations": 0,
           "failed_products_restored": 0, "unknown_entries_reused": 0, "budget": control["budget"]}
    save(root / "evidence/preentry/GEOMETRY_DELETING_RESTORE.json", out)
    return out
