#!/usr/bin/env python3
"""Copy only77 successful common objects from the two pinned terminal attempts."""
from pathlib import Path, PurePosixPath
import hashlib, json, urllib.error, urllib.parse, urllib.request, zipfile

def need(ok, message):
    if not ok: raise RuntimeError(message)

def unique(items):
    out = {}
    for k, v in items:
        need(k not in out, "Duplicate JSON field")
        out[k] = v
    return out

def parse(raw): return json.loads(raw, object_pairs_hook=unique)

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def check(raw, expected):
    got = pin(raw)
    need(all(got[k] == expected[k] for k in ("bytes", "sha256", "git_blob")), "Original member pin mismatch")
    return got

def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream: stream.write(raw)
    path.chmod(0o444)

def save(path, value):
    write(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())

def restore(root, control, inputs, token):
    prior_raw = (root / "controls/PROVIDERS.json").read_bytes()
    check(prior_raw, control["files"]["PROVIDERS.json"])
    p = parse(prior_raw)
    need(p["schema"] == "p196.root197.compact-common77.providers.v1" and
         p["status"] == "ACCEPTED_COMMON77_FROM_ORIGINAL_AND_CONTINUATION", "Wrong provider manifest")
    need(p["common_source_rows"] == list(range(1, 78)) and len(p["objects"]) == 77,
         "Wrong common provider selection")
    need(p["budget"]["prior_debit_seconds"] == 330 and p["budget"]["original_seconds"] == 19800,
         "Changed original provider-lineage budget")
    need(control["budget"]["prior_debit_seconds"] == 1285 and
         control["budget"]["remaining_seconds"] == 18515 and
         control["budget"]["original_seconds"] == 19800 and
         control["whole_preparation_and_gate_seconds"] == 18515,
         "Changed cumulative task budget after the terminal failed mathematics attempt")
    repo = "https://api.github.com/repos/" + p["repository"] + "/"
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "User-Agent": "p196-root197-compact-math-original01"}
    def metadata(path):
        with urllib.request.urlopen(urllib.request.Request(repo + path, headers=headers), timeout=90) as response:
            raw = response.read(5000001)
        need(len(raw) <= 5000000, "Prior metadata exceeds bound")
        return parse(raw)

    run = metadata("actions/runs/" + str(p["run_id"]))
    need(run["id"] == p["run_id"] and run["head_sha"] == p["head"] and run["run_attempt"] == 1 and
         run["head_branch"] == p["branch"] and run["event"] == "push" and
         run["status"] == "completed" and run["conclusion"] == "failure" and
         run["path"] == p["workflow_path"] and run["repository"]["id"] == p["repository_id"],
         "Prior run is not the exact terminal original attempt")
    artifact = metadata("actions/artifacts/" + str(p["artifact"]["id"]))
    need(artifact["id"] == p["artifact"]["id"] and artifact["name"] == p["artifact"]["name"] and
         artifact["size_in_bytes"] == p["artifact"]["bytes"] and not artifact["expired"] and
         artifact["digest"] == "sha256:" + p["artifact"]["sha256"] and
         artifact["workflow_run"]["id"] == p["run_id"] and
         artifact["workflow_run"]["head_sha"] == p["head"] and
         artifact["workflow_run"]["head_branch"] == p["branch"] and
         artifact["workflow_run"]["repository_id"] == p["repository_id"] and
         artifact["workflow_run"]["head_repository_id"] == p["repository_id"], "Prior artifact identity mismatch")
    # Authenticate only the API request; never forward its token to the signed redirect.
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, response_headers, newurl): return None
    request = urllib.request.Request(repo + "actions/artifacts/" + str(p["artifact"]["id"]) + "/zip",
                                     headers=headers)
    try:
        response = urllib.request.build_opener(NoRedirect).open(request, timeout=90)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308), "Original artifact download was denied")
        location = error.headers["Location"]
        parsed = urllib.parse.urlsplit(location)
        need(parsed.scheme == "https" and parsed.hostname and not parsed.username and not parsed.password,
             "Invalid artifact redirect")
        response = urllib.request.urlopen(urllib.request.Request(location), timeout=90)
    archive_path = root / "prior-common77.zip"
    size, digest = 0, hashlib.sha256()
    with response, archive_path.open("xb") as output:
        while True:
            block = response.read(1048576)
            if not block: break
            size += len(block)
            need(size <= p["artifact"]["bytes"], "Original archive exceeds exact size")
            digest.update(block); output.write(block)
    need(size == p["artifact"]["bytes"] and digest.hexdigest() == p["artifact"]["sha256"],
         "Original archive digest mismatch")
    evidence = root / "evidence/provider_originals"
    rows = inputs["source_rows"]
    expected_objects = {x["relative"]: x["pin"] for x in p["objects"]}
    expected_paths = {rows[i-1][0].replace(".", "/") + ".olean" for i in range(1, 78)}
    need(len(expected_objects) == 77 and set(expected_objects) == expected_paths and
         "CompactHalfShift.olean" not in expected_objects, "Failed target entered provider selection")
    copied, source_records, receipt_records, completed, elapsed = [], [], [], set(), 0.0
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        need(len(names) == len(set(names)), "Duplicate archive member")
        for info in infos:
            path = PurePosixPath(info.filename)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename and
                 ((info.external_attr >> 16) & 0o170000) != 0o120000, "Unsafe archive member")
        choices = [n for n in names if n in ("evidence/RESULT.json",
                   "root197-halfshift-continuation02/evidence/RESULT.json")]
        need(len(choices) == 1, "Cannot identify exact continuation result")
        prefix = choices[0][:-len("evidence/RESULT.json")]
        by_name = {i.filename: i for i in infos}
        def member(relative, expected, preserve=False):
            path = PurePosixPath(relative)
            need(not path.is_absolute() and ".." not in path.parts, "Unsafe selected member")
            name = prefix + relative
            need(name in by_name and not by_name[name].is_dir() and
                 by_name[name].file_size == expected["bytes"], "Missing or wrong-sized original member")
            raw = archive.read(name)
            check(raw, expected)
            if preserve:
                write(evidence / relative, raw)
                receipt_records.append({"path": relative, "pin": pin(raw)})
            return raw

        need(p["source_inputs"] == control["files"]["BASE_INPUTS.json"], "Changed common source authority")
        member("controls/BUILD_INPUTS.json", p["source_inputs"], True)
        for authority in p["results"]:
            result = parse(member(authority["path"], authority["pin"], True))
            need(result["schema"] == authority["schema"] and result["status"] == "STOPPED_NO_FURTHER_ENTRY" and
                 result["history"]["head"] == authority["head"] and
                 result["history"]["run_id"] == authority["run_id"] and
                 result["history"]["run_attempt"] == 1 and result["automatic_resume"] is False,
                 "Wrong terminal lineage or unknown prior attempt")
            need(result["control"] == authority["control"] and result["source_inputs"] == p["source_inputs"] and
                 result["limits"] == control["stage_limits"] and
                 result["actual_stage_intents"] == authority["stage_intents"], "Changed original controls/counts")
            member(authority["prefix"] + "controls/CONTROL.json", authority["control"], True)
            need(abs(result["elapsed_from_preparation_seconds"] - authority["elapsed_seconds"]) < 0.00000001,
                 "Original elapsed debit mismatch")
            elapsed += result["elapsed_from_preparation_seconds"]
            for key in ("lean", "checker"):
                need(result["runtime"][key]["pin"]["sha256"] == control["runtime"][key + "_sha256"],
                     "Original runtime binary mismatch")
            modules = result["modules"]
            need([m["row"] for m in modules] == authority["entered_rows"], "Original entered sequence mismatch")
            seen, bound_stages = set(), {r[0]: r for r in authority["stages"]}
            need(len(bound_stages) == len(authority["stages"]), "Duplicate original stage binding")
            observed = {r["relative"]: r["pin"] for r in result["objects_observed"]}
            for module in modules:
                index = module["row"]
                row = rows[index-1]
                expected_source = {"git_blob": row[2], "bytes": row[3], "sha256": row[4]}
                need(module["module"] == row[0] and module["source"] == expected_source,
                     "Original source/module mismatch")
                passed = index in authority["passed_rows"]
                need(passed or index == authority["failed_row"], "Unqualified prior module")
                stage_names = ["strict-build", "official-same-object-replay"] if passed else ["strict-build"]
                need([z["stage"] for z in module["stages"]] == stage_names and
                     module["status"] == ("BUILD_AND_OFFICIAL_REPLAY_PASS" if passed else
                     "STRICT_BUILD_FAILED_NO_ACCEPTANCE"), "Prior module has no accepted terminal status")
                for stage in module["stages"]:
                    relative = "evidence/modules/%03d-%s/%s.json" % (index, row[0], stage["stage"])
                    need(relative in bound_stages and relative not in seen, "Unbound original receipt")
                    seen.add(relative)
                    bound = bound_stages[relative]
                    stage_pin = {"git_blob": bound[1], "bytes": bound[2], "sha256": bound[3]}
                    actual = parse(member(authority["prefix"] + relative, stage_pin, True))
                    need(actual == stage and actual["limits"] == control["stage_limits"] and
                         actual["credential_variables_forwarded"] == [] and not actual["wall_timeout"],
                         "Original stage/result mismatch")
                    log_pin = {"git_blob": bound[4], "bytes": bound[5], "sha256": bound[6]}
                    need(actual["log"] == log_pin, "Original log binding mismatch")
                    log = member(authority["prefix"] + relative[:-5] + ".log", log_pin, True)
                    if stage["stage"] == "strict-build":
                        argv = [result["runtime"]["lean"]["path"], "-j1", "-s131072", "-Dprofiler=true",
                                "-Dprofiler.threshold=100"] + authority["strict_extra_options"] + [
                                "-o", authority["process_root"] + "/objects/" +
                                row[0].replace(".", "/") + ".olean", row[0].replace(".", "/") + ".lean"]
                    else:
                        argv = [result["runtime"]["checker"]["path"], "-v", row[0]]
                    need(actual["argv"] == argv and actual["cwd"] == authority["process_root"] + "/sources",
                         "Original command mismatch")
                    if passed:
                        need(actual["status"] == "PASS" and actual["exit_code"] == 0 and
                             b"declaration uses 'sorry'" not in log, "Prior provider stage did not pass")
                    else:
                        need(actual["status"] == "FAILED" and actual["exit_code"] == authority["failure"]["exit_code"] and
                             stage_pin == authority["failure"]["stage"] and log_pin == authority["failure"]["log"] and
                             log.decode() == authority["failure"]["text"], "Wrong original failure")
                if passed:
                    relative = row[0].replace(".", "/") + ".olean"
                    need(index not in completed and module["object"] == expected_objects[relative] and
                         observed[relative] == expected_objects[relative], "Duplicate or changed accepted object")
                    completed.add(index)
            need(seen == set(bound_stages), "An original receipt was omitted")
        need(completed == {i for i in range(1, 78) if i != 55}, "The76 successful common modules are incomplete")
        need(abs(elapsed - p["budget"]["prior_actual_seconds"]) < 0.000001 and elapsed <= 330,
             "Cumulative original debit mismatch")
        foundation = inputs["accepted_foundation"]
        need(all(expected_objects[foundation["object"]["module_relative"]][k] == foundation["object"][k]
                 for k in ("git_blob", "bytes", "sha256")), "Changed accepted Foundation object")
        for index in range(1, 78):
            row = rows[index-1]
            relative = row[0].replace(".", "/") + ".lean"
            expected = {"git_blob": row[2], "bytes": row[3], "sha256": row[4]}
            raw = member("sources/" + relative, expected)
            write(root / "sources" / relative, raw)
            source_records.append({"row": index, "module": row[0], "relative": relative, "pin": expected,
                                   "origin_commit": inputs["committed_ref"], "restored_from": p["artifact"]["id"]})
        for relative in sorted(expected_paths):
            raw = member("objects/" + relative, expected_objects[relative])
            write(root / "objects" / relative, raw)
            copied.append({"relative": relative, "pin": pin(raw)})
    archive_path.unlink()
    receipt = {"status": "EXACT_ACCEPTED_COMMON77_RESTORED_NO_NATIVE_CALLS",
               "provider_manifest": pin(prior_raw), "prior_run_id": p["run_id"], "prior_head": p["head"],
               "artifact": p["artifact"], "archive_digest_verified": True, "archive_prefix": prefix,
               "original_receipts": receipt_records, "objects": copied, "sources": source_records,
               "common_source_rows": p["common_source_rows"], "prior_actual_seconds": elapsed,
               "provider_lineage_budget_debit_seconds": 330,
               "task_prior_actual_seconds": control["budget"]["prior_actual_seconds"],
               "prior_budget_debit_seconds": 1285, "remaining_preparation_and_gate_seconds": 18515,
               "provider_compilations": 0, "provider_replays": 0, "unknown_entries_reused": 0,
               "failed_products_restored": 0}
    save(root / "evidence/preentry/PROVIDER_RESTORE.json", receipt)
    return receipt
