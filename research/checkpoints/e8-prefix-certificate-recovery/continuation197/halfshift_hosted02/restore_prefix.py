#!/usr/bin/env python3
"""Copy only the exact terminal original01 prefix; no compiler/checker invocation."""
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
    prior_raw = (root / "controls/PRIOR.json").read_bytes()
    check(prior_raw, control["files"]["PRIOR.json"])
    p = parse(prior_raw)
    need(p["schema"] == "p196.root197.halfshift.exact-terminal-prefix.v1", "Wrong prefix manifest")
    need(p["successful_rows"] == list(range(1, 25)) and p["failed_row"] == 25 and
         p["remaining_compile_rows"] == [i for i in range(25, 79) if i != 55], "Wrong continuation rows")
    need(p["budget_debit_seconds"] == 105 and p["total_original_budget_seconds"] == 19800 and
         control["whole_preparation_and_gate_seconds"] == 19695, "Changed cumulative budget")
    repo = "https://api.github.com/repos/" + p["repository"] + "/"
    headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
               "User-Agent": "p196-root197-halfshift-continuation02"}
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
    archive_path = root / "prior-original01.zip"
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
    evidence = root / "evidence/prior_original01"
    rows = inputs["source_rows"]
    original_objects = {x["relative"]: x["pin"] for x in p["objects"]}
    need(len(original_objects) == len(p["objects"]) == 25, "Wrong original object set")
    expected_paths = {rows[i-1][0].replace(".", "/") + ".olean" for i in range(1, 25)}
    expected_paths.add(inputs["accepted_foundation"]["object"]["module_relative"])
    need(set(original_objects) == expected_paths, "Unexpected original product")
    copied, original_receipts = [], []
    with zipfile.ZipFile(archive_path) as archive:
        infos = archive.infolist()
        names = [i.filename for i in infos]
        need(len(names) == len(set(names)), "Duplicate archive member")
        for info in infos:
            path = PurePosixPath(info.filename)
            need(not path.is_absolute() and ".." not in path.parts and "\\" not in info.filename and
                 ((info.external_attr >> 16) & 0o170000) != 0o120000, "Unsafe archive member")
        choices = [n for n in names if n in ("evidence/RESULT.json",
                   "root197-halfshift-original01/evidence/RESULT.json")]
        need(len(choices) == 1, "Cannot identify the unique original result")
        prefix = choices[0][:-len("evidence/RESULT.json")]
        by_name = {i.filename: i for i in infos}
        def member(relative, expected, preserve=False):
            name = prefix + relative
            need(name in by_name and not by_name[name].is_dir() and
                 by_name[name].file_size == expected["bytes"], "Missing or wrong-sized original member")
            raw = archive.read(name)
            check(raw, expected)
            if preserve:
                write(evidence / relative, raw)
                original_receipts.append({"path": relative, "pin": pin(raw)})
            return raw

        result_raw = member("evidence/RESULT.json", p["result"], True)
        result = parse(result_raw)
        need(result["schema"] == "p196.root197.halfshift.original-native.v1" and
             result["status"] == "STOPPED_NO_FURTHER_ENTRY" and
             result["history"]["head"] == p["head"] and result["history"]["run_id"] == p["run_id"] and
             result["history"]["run_attempt"] == 1 and result["automatic_resume"] is False,
             "Original result is not the terminal recorded attempt")
        need(result["control"] == p["control"] and
             result["source_inputs"] == control["files"]["BUILD_INPUTS.json"] and
             result["limits"] == control["stage_limits"], "Original selection or limit mismatch")
        need(result["actual_stage_intents"] == {"strict-build": 25, "official-same-object-replay": 24,
             "imported-full-type-axiom-audit": 0}, "Original entry count mismatch")
        elapsed = result["elapsed_from_preparation_seconds"]
        need(abs(elapsed - p["original_elapsed_seconds"]) < 0.00000001 and 0 < elapsed <= 105,
             "Original budget debit mismatch")
        need(result["objects_observed"] == p["objects"], "Original result object inventory mismatch")
        old_control = parse(member("controls/CONTROL.json", p["control"], True))
        need(old_control["files"] == p["original_controls"], "Original control dependencies changed")
        for name, expected in p["original_controls"].items():
            member("controls/" + name, expected, True)
        for key in ("lean", "checker"):
            need(result["runtime"][key]["pin"]["sha256"] == control["runtime"][key + "_sha256"],
                 "Original runtime binary mismatch")
        modules = result["modules"]
        need(len(modules) == 25 and [m["row"] for m in modules] == list(range(1, 26)),
             "Original entered row sequence mismatch")
        stage_expected = {r[0]: r for r in p["stages"]}
        need(len(stage_expected) == len(p["stages"]) == 49, "Original receipt set mismatch")
        seen = set()
        for index, module in enumerate(modules, 1):
            row = rows[index-1]
            source_pin = {"git_blob": row[2], "bytes": row[3], "sha256": row[4]}
            need(module["module"] == row[0] and module["source"] == source_pin, "Original module/source mismatch")
            source_relative = row[0].replace(".", "/") + ".lean"
            member("sources/" + source_relative, source_pin)
            wanted = ("strict-build", "official-same-object-replay") if index <= 24 else ("strict-build",)
            need([s["stage"] for s in module["stages"]] == list(wanted), "Unexpected original stage/unknown entry")
            need(module["status"] == ("BUILD_AND_OFFICIAL_REPLAY_PASS" if index <= 24 else
                 "STRICT_BUILD_FAILED_NO_ACCEPTANCE"), "Original module did not have the required terminal status")
            for stage in module["stages"]:
                path = "evidence/modules/%03d-%s/%s.json" % (index, row[0], stage["stage"])
                need(path in stage_expected and path not in seen, "Unexpected original receipt path")
                seen.add(path)
                bound = stage_expected[path]
                expected = {"git_blob": bound[1], "bytes": bound[2], "sha256": bound[3]}
                actual = parse(member(path, expected, True))
                need(actual == stage and actual["limits"] == control["stage_limits"] and
                     actual["credential_variables_forwarded"] == [] and not actual["wall_timeout"],
                     "Original stage/result disagreement")
                log_pin = {"git_blob": bound[4], "bytes": bound[5], "sha256": bound[6]}
                need(actual["log"] == log_pin, "Original log binding mismatch")
                log = member(path[:-5] + ".log", log_pin, True)
                original_root = "/home/runner/work/_temp/root197-halfshift-original01"
                if stage["stage"] == "strict-build":
                    argv = [result["runtime"]["lean"]["path"], "-j1", "-s131072", "-Dprofiler=true",
                            "-Dprofiler.threshold=100", "-o", original_root + "/objects/" +
                            row[0].replace(".", "/") + ".olean", source_relative]
                else:
                    argv = [result["runtime"]["checker"]["path"], "-v", row[0]]
                need(actual["argv"] == argv and actual["cwd"] == original_root + "/sources",
                     "Original command binding mismatch")
                if index <= 24:
                    need(actual["status"] == "PASS" and actual["exit_code"] == 0 and
                         b"declaration uses 'sorry'" not in log, "Original prefix stage is not accepted")
                else:
                    need(actual["status"] == "FAILED" and actual["exit_code"] == -6 and
                         expected == p["failure"]["stage"] and log_pin == p["failure"]["log"] and
                         log.decode() == p["failure"]["exact_log"], "Original row25 failure mismatch")
            if index <= 24:
                relative = row[0].replace(".", "/") + ".olean"
                need(module["object"] == original_objects[relative], "Original compiled object differs")
        need(seen == set(stage_expected), "An original receipt was omitted")
        foundation = inputs["accepted_foundation"]
        member("sources/" + foundation["module"].replace(".", "/") + ".lean", foundation["source"])
        need(all(original_objects[foundation["object"]["module_relative"]][k] == foundation["object"][k]
                 for k in ("git_blob", "bytes", "sha256")), "Changed accepted Foundation object")
        # Copy only successful objects and Foundation; no failed row25 product.
        for relative in sorted(expected_paths):
            raw = member("objects/" + relative, original_objects[relative])
            write(root / "objects" / relative, raw)
            copied.append({"relative": relative, "pin": pin(raw)})
    archive_path.unlink()
    receipt = {"status": "EXACT_TERMINAL_PREFIX_RESTORED_NO_NATIVE_CALLS",
               "prior_run": {"id": p["run_id"], "head": p["head"], "attempt": 1,
                             "status": run["status"], "conclusion": run["conclusion"]},
               "artifact": p["artifact"], "archive_digest_verified": True, "archive_prefix": prefix,
               "result": p["result"], "original_receipts": original_receipts, "objects": copied,
               "successful_rows": p["successful_rows"], "remaining_rows": p["remaining_compile_rows"],
               "original_elapsed_seconds": elapsed, "budget_debit_seconds": 105,
               "remaining_preparation_and_gate_seconds": 19695,
               "dependency_compilations": 0, "dependency_replays": 0, "foundation_compilations": 0,
               "foundation_replays": 0, "unknown_entries_reused": 0, "failed_products_restored": 0}
    save(root / "evidence/preentry/PREFIX_RESTORE.json", receipt)
    save(root / "evidence/preentry/FOUNDATION_RESTORE.json",
         {"status": "EXACT_EXISTING_ACCEPTED_PAIR_RESTORED_FROM_ORIGINAL_ARTIFACT",
          "source": foundation["source"], "object": foundation["object"], "authority": foundation["authority"],
          "compilations": 0, "replays": 0, "module_relabeling": False})
    return receipt
