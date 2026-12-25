#!/usr/bin/env python3
"""Confined real-Git diagnostic of the reviewed committed-byte reader."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import runpy
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
HELPER = ROOT / "helper.py"
EXPECTED_SHA256 = "f03216ee69cbc4ff9b317ba0d90a9f46d6a4f476bdf5fe2ea27df611a8bb5d5f"
EXPECTED_BYTES = 63372
SOURCE_BLOB = "e8ae96253822c92bdaf253161235788173dac557"

def main():
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CPU, (90, 90))
    signal.alarm(110)
    started = time.monotonic()
    raw = HELPER.read_bytes()
    assert len(raw) == EXPECTED_BYTES and hashlib.sha256(raw).hexdigest() == EXPECTED_SHA256
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == SOURCE_BLOB
    assert not (ROOT / "RESULT.json").exists()
    repo = ROOT / "synthetic-packed-repository"
    assert not repo.exists()
    repo.mkdir()
    env = dict(os.environ, GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null",
               GIT_TERMINAL_PROMPT="0", GIT_AUTHOR_NAME="P196 synthetic fixture",
               GIT_AUTHOR_EMAIL="p196-fixture@example.invalid",
               GIT_COMMITTER_NAME="P196 synthetic fixture",
               GIT_COMMITTER_EMAIL="p196-fixture@example.invalid",
               GIT_AUTHOR_DATE="2000-01-01T00:00:00+0000",
               GIT_COMMITTER_DATE="2000-01-01T00:00:00+0000")
    commands = []
    def git(*args, data=None, check=True):
        result = subprocess.run(["git", *args], cwd=repo, env=env, input=data,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=20)
        commands.append(dict(argv=["git", *args], returncode=result.returncode,
                             stdout_bytes=len(result.stdout), stderr_bytes=len(result.stderr)))
        if check and result.returncode:
            raise RuntimeError(result.stderr.decode("utf-8", "replace"))
        return result
    def sha(result):
        value = result.stdout.decode().strip()
        assert re.fullmatch("[0-9a-f]{40}", value)
        return value
    git("init", "--bare", "--quiet")
    fixture_bytes = b"synthetic committed helper bytes\n"
    blob = sha(git("hash-object", "-w", "--stdin", data=fixture_bytes))
    inner = sha(git("mktree", data=("100644 blob " + blob + "\tpartial_retry.py\n").encode()))
    middle = sha(git("mktree", data=("040000 tree " + inner + "\tgate\n").encode()))
    tree = sha(git("mktree", data=("040000 tree " + middle + "\tfixture-gate\n").encode()))
    commit = sha(git("commit-tree", tree, "-m", "Synthetic packed-read diagnostic"))
    objects = [blob, inner, middle, tree, commit]
    pack = sha(git("pack-objects", "--threads=1", "--window=0",
                   str(repo / "objects/pack/pack"),
                   data=("\n".join(objects) + "\n").encode()))
    pack_path = repo / ("objects/pack/pack-" + pack + ".pack")
    index_path = repo / ("objects/pack/pack-" + pack + ".idx")
    assert pack_path.is_file() and index_path.is_file()
    assert pack_path.stat().st_size < 1048576
    for object_sha in objects:
        loose = repo / "objects" / object_sha[:2] / object_sha[2:]
        assert loose.is_file() and not loose.is_symlink()
        loose.unlink()
    os.environ["GITHUB_SHA"] = commit
    os.environ["GATE_ROOT"] = "fixture-gate"
    helper = runpy.run_path(str(HELPER))
    read = helper["check_current_committed"]
    gate = {"git": lambda *args, check=True: git(*args, check=check)}
    path = "fixture-gate/gate/partial_retry.py"
    cases = []
    read(gate, path, fixture_bytes, "synthetic byte mismatch")
    cases.append({"case": "matching packed bytes with rc0", "passed": True})
    try:
        read(gate, path, b"changed synthetic bytes\n", "synthetic byte mismatch")
        raise AssertionError("different bytes accepted")
    except RuntimeError as exc:
        evidence = json.loads(str(exc)[str(exc).index("{"):])
        assert evidence["returncode"] == 0
        assert evidence["stdout_sha256"] == hashlib.sha256(fixture_bytes).hexdigest()
        cases.append({"case": "different bytes rejected after rc0", "passed": True,
                      "evidence": evidence})
    try:
        read(gate, "fixture-gate/REPAIR1_TWOFIVE_MAP.json", b"{}\n", "missing map")
        raise AssertionError("absent packed path accepted")
    except RuntimeError as exc:
        evidence = json.loads(str(exc)[str(exc).index("{"):])
        assert evidence["returncode"] != 0 and evidence["stderr_bytes"] > 0
        assert evidence["stdout_bytes"] == 0
        cases.append({"case": "actual Git error retains rc and stderr", "passed": True,
                      "evidence": evidence})
    for label, selected_path, selected_raw, ref in [
        ("outside path rejected", "outside.py", fixture_bytes, commit),
        ("invalid ref rejected", path, fixture_bytes, "invalid"),
        ("empty expected bytes rejected", path, b"", commit)]:
        before = len(commands)
        os.environ["GITHUB_SHA"] = ref
        try:
            read(gate, selected_path, selected_raw, "must reject")
            raise AssertionError("invalid confined input accepted")
        except RuntimeError:
            assert len(commands) == before
            cases.append({"case": label, "passed": True})
    os.environ["GITHUB_SHA"] = commit
    result = dict(schema="p196-fresh4-constrained-git-read-synthetic-validation-v1",
        status="PASS_SYNTHETIC_PACKED_READ_ONLY", helper_git_blob=SOURCE_BLOB,
        helper_sha256=EXPECTED_SHA256, cases=cases, case_count=len(cases),
        actual_rlimit_as=list(resource.getrlimit(resource.RLIMIT_AS)),
        external_wall_limit_seconds=120, elapsed_seconds=time.monotonic()-started,
        pack_bytes=pack_path.stat().st_size, synthetic_git_objects=len(objects),
        original_archives_opened=0, original_payloads_read=0, original_object_keys_recomputed=0,
        lean_or_checker_invocations=0, original_costs_changed=False, live_cache_modified=False,
        real_project_git_or_ref_modified=False, hosted97_cases_executed=False,
        original_failure_cause="UNESTABLISHED", commands=commands)
    (ROOT / "RESULT.json").write_text(json.dumps(result, sort_keys=True, indent=2)+"\n")
    print(json.dumps({"status": result["status"], "cases": len(cases),
                      "elapsed_seconds": result["elapsed_seconds"],
                      "result_path": str(ROOT / "RESULT.json")}, sort_keys=True))
    signal.alarm(0)

if __name__ == "__main__":
    main()
