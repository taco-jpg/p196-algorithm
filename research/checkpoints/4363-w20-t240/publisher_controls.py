#!/usr/bin/env python3
"""Independent bare-remote controls; no GitHub network and no P196 solver."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
SOURCE = HERE/"publish_checkpoint.py"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def command(argv, *, data=None):
    result = subprocess.run(argv, input=data, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=60)
    if result.returncode:
        raise RuntimeError("fixture command failed: " + argv[0])
    return result.stdout

def load_publisher():
    spec = importlib.util.spec_from_file_location("snapshot_publisher_under_test", SOURCE)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module

def run_controls():
    original_source = SOURCE.read_bytes()
    pub = load_publisher()
    events = []
    with tempfile.TemporaryDirectory(prefix="p196-publisher-controls-") as folder:
        root = Path(folder)
        bare, repo, scratch, no_hooks = root/"remote.git", root/"repo", root/"scratch", root/"hooks"
        scratch.mkdir()
        no_hooks.mkdir()
        command(["git", "init", "--bare", str(bare)])
        command(["git", "init", "-b", "main", str(repo)])
        def git(path, *args, data=None):
            return command(["git", "-C", str(path), "-c", "core.hooksPath="+str(no_hooks),
                            "-c", "user.name=Publisher controls",
                            "-c", "user.email=publisher-controls@example.invalid",
                            *args], data=data)
        git(repo, "config", "user.name", "Publisher controls")
        git(repo, "config", "user.email", "publisher-controls@example.invalid")
        (repo/"main.txt").write_bytes(b"committed source\n")
        (repo/".gitattributes").write_bytes(b"*.txt text eol=lf\n")
        git(repo, "add", "--", "main.txt", ".gitattributes")
        git(repo, "commit", "-m", "fixture source")
        base = git(repo, "rev-parse", "HEAD").decode().strip()
        git(repo, "remote", "add", "origin", str(bare))
        git(repo, "push", "origin", "main")
        (repo/"main.txt").write_bytes(b"uncommitted source sentinel\n")
        (repo/"untracked-sentinel.bin").write_bytes(b"untracked\x00sentinel")
        ref = "refs/heads/"+pub.BRANCH
        def head():
            result = subprocess.run(["git", "-C", str(bare), "rev-parse", "--verify", ref],
                stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
            return result.stdout.decode().strip() if result.returncode == 0 else None
        def original_checkout():
            return {"head": git(repo, "rev-parse", "HEAD").decode().strip(),
                "index": sha((repo/".git/index").read_bytes()),
                "config": sha((repo/".git/config").read_bytes()),
                "files": {name: sha((repo/name).read_bytes()) for name in
                    ("main.txt", ".gitattributes", "untracked-sentinel.bin")}}
        pristine = original_checkout()
        def inventory(path):
            result = {}
            for directory, dirs, files in os.walk(path, followlinks=False):
                for name in dirs + files:
                    item = Path(directory)/name
                    rel = item.relative_to(path).as_posix()
                    if item.is_symlink():
                        result[rel] = ["symlink", os.readlink(item)]
                    elif item.is_file():
                        result[rel] = ["file", sha(item.read_bytes())]
            return result
        def build(label, contents=None):
            snapshot = root/"snapshots"/label
            snapshot.mkdir(parents=True)
            contents = contents or {"proof [01].bin": b"literal proof bytes\x00\r\n",
                                    "empty.log": b""}
            files = []
            for relative, data in contents.items():
                item = snapshot/relative
                item.parent.mkdir(parents=True, exist_ok=True)
                item.write_bytes(data)
                files.append({"source": str(item), "destination":
                    pub.PREFIX+"control-run/"+label+"/"+relative,
                    "sha256": sha(data), "bytes": len(data)})
            value = {"run_id": "control-run", "source_commit": base,
                     "status": "CONTROL_ONLY", "original_base_sha256": "0"*64,
                     "augmented_base_sha256": "1"*64, "files": files}
            path = snapshot/"manifest.json"
            def save():
                path.write_text(json.dumps(value, indent=2)+"\n")
            save()
            return snapshot, path, value, save
        def arguments(snapshot, path, expected, source_repo=repo):
            return argparse.Namespace(repo=str(source_repo), manifest=str(path),
                snapshot_root=str(snapshot), expected_head=expected or "absent",
                base_commit=base, branch=pub.BRANCH, remote="origin", scratch_root=str(scratch))
        def unchanged(snapshot, previous):
            assert inventory(snapshot) == previous
            assert original_checkout() == pristine
            lines = git(repo, "worktree", "list", "--porcelain").decode().splitlines()
            assert len([line for line in lines if line.startswith("worktree ")]) == 1
        def checked_success(label, fixture, expected, source_repo=repo):
            snapshot, path, value, _save = fixture
            before = inventory(snapshot)
            if label == "first_publication":
                output = command([sys.executable, str(SOURCE), "--repo", str(source_repo),
                    "--manifest", str(path), "--snapshot-root", str(snapshot),
                    "--expected-head", "absent", "--base-commit", base,
                    "--scratch-root", str(scratch)])
                result = json.loads(output)
            else:
                result = pub.publish(arguments(snapshot, path, expected, source_repo))
            assert result["status"] == "PUBLISHED" and result["worktree_cleanup"] == "REMOVED"
            assert result["force_push"] is False and result["advertised_head_guard"] is True
            tip = result["new_head"]
            assert head() == tip
            assert git(bare, "rev-list", "--parents", "-n", "1", tip).decode().split() == [tip, expected or base]
            for entry in value["files"]:
                raw = git(bare, "show", tip+":"+entry["destination"])
                assert raw == Path(entry["source"]).read_bytes()
                assert sha(raw) == entry["sha256"] and len(raw) == entry["bytes"]
            assert git(bare, "show", tip+":"+result["manifest_destination"]) == path.read_bytes()
            assert git(bare, "show", tip+":main.txt") == b"committed source\n"
            assert git(bare, "rev-parse", "refs/heads/main").decode().strip() == base
            unchanged(snapshot, before)
            events.append({"case": label, "status": "PASS", "new_head": tip,
                           "parent": expected or base, "manifest_sha256": sha(path.read_bytes())})
            return tip
        def checked_failure(label, fixture, expected, permitted=None):
            snapshot, path, _value, _save = fixture
            before, remote_before = inventory(snapshot), head()
            try:
                pub.publish(arguments(snapshot, path, expected))
            except (pub.PublishError, OSError, ValueError, TypeError) as error:
                code = error.code if isinstance(error, pub.PublishError) else type(error).__name__
                assert permitted is None or code in permitted, (label, code)
            else:
                raise AssertionError("publication unexpectedly succeeded: "+label)
            assert head() == remote_before
            unchanged(snapshot, before)
            events.append({"case": label, "status": "PASS", "rejection": code})

        first = build("first")
        tip = checked_success("first_publication", first, None)
        first_tip = tip
        second = build("second", {"nested/-receipt.json": b'{"counter":2}\n'})
        tip = checked_success("second_publication", second, tip)
        second_tip = tip

        bad = build("bad-hash")
        bad[2]["files"][0]["sha256"] = "f"*64
        bad[3]()
        checked_failure("bad_hash_rejected", bad, tip, {"file_hash_mismatch"})
        bad = build("bad-size")
        bad[2]["files"][0]["bytes"] += 1
        bad[3]()
        checked_failure("bad_size_rejected", bad, tip, {"file_size_mismatch"})
        checked_failure("immutable_republication_rejected", first, tip,
                        {"immutable_destination_already_tracked"})

        outside = root/"outside-sentinel.bin"
        outside.write_bytes(b"outside source must remain private")
        bad_destinations = [
            "../outside-sentinel.bin",
            str(outside),
            pub.PREFIX+"different-run/proof.bin",
            pub.PREFIX+"control-run/a/../proof.bin",
            pub.PREFIX+"control-run/.git/config",
            pub.PREFIX+"control-run/a\\b.bin",
            pub.PREFIX+"control-run/a\nb.bin",
            pub.PREFIX+"control-run/_publisher_manifests/forged.json",
            pub.PREFIX+"control-run/double//part.bin",
        ]
        for number, destination in enumerate(bad_destinations):
            bad = build("bad-destination-"+str(number))
            bad[2]["files"][0]["destination"] = destination
            bad[3]()
            checked_failure("destination_guard_"+str(number), bad, tip)
        bad = build("duplicate-destination")
        bad[2]["files"].append(dict(bad[2]["files"][0]))
        bad[3]()
        checked_failure("duplicate_destination_rejected", bad, tip, {"duplicate_destination"})
        bad = build("bad-run")
        bad[2]["run_id"] = "../escaped"
        bad[3]()
        checked_failure("run_id_traversal_rejected", bad, tip, {"invalid_run_id"})

        bad = build("source-outside")
        bad[2]["files"][0].update(source=str(outside), sha256=sha(outside.read_bytes()),
                                 bytes=outside.stat().st_size)
        bad[3]()
        checked_failure("source_outside_root_rejected", bad, tip,
                        {"source_outside_snapshot_root"})
        bad = build("source-dotdot")
        bad[2]["files"][0]["source"] = str(bad[0])+"/../source-dotdot/proof [01].bin"
        bad[3]()
        checked_failure("source_dotdot_rejected", bad, tip, {"unsafe_path_component"})
        bad = build("source-symlink")
        link = bad[0]/"linked.bin"
        link.symlink_to(outside)
        bad[2]["files"][0].update(source=str(link), sha256=sha(outside.read_bytes()),
                                 bytes=outside.stat().st_size)
        bad[3]()
        checked_failure("source_symlink_rejected", bad, tip, {"OSError"})
        bad = build("source-parent-symlink")
        link = bad[0]/"linked-parent"
        link.symlink_to(root, target_is_directory=True)
        bad[2]["files"][0].update(source=str(link/"outside-sentinel.bin"),
            sha256=sha(outside.read_bytes()), bytes=outside.stat().st_size)
        bad[3]()
        checked_failure("source_parent_symlink_rejected", bad, tip,
                        {"NotADirectoryError", "OSError"})
        assert outside.read_bytes() == b"outside source must remain private"

        tree = git(bare, "rev-parse", tip+"^{tree}").decode().strip()
        other = git(bare, "commit-tree", tree, "-p", tip,
                    data=b"independent remote advancement\n").decode().strip()
        git(bare, "update-ref", ref, other, tip)
        checked_failure("divergent_remote_rejected", build("divergence"), tip,
                        {"remote_head_mismatch"})
        git(bare, "update-ref", ref, tip, other)

        race = build("advertised-head-race")
        before = inventory(race[0])
        real_git, raced = pub.git, False
        def racing_git(path, args, **kwargs):
            nonlocal raced
            if args and args[0] == "push":
                assert not raced
                git(bare, "update-ref", ref, base, tip)
                raced = True
            return real_git(path, args, **kwargs)
        pub.git = racing_git
        try:
            try:
                pub.publish(arguments(race[0], race[1], tip))
            except pub.PublishError as error:
                assert error.code == "git_command_failed" and error.details["operation"] == "push"
                candidate = error.details["candidate_commit"]
            else:
                raise AssertionError("advertised-head rewind was accepted")
        finally:
            pub.git = real_git
        assert raced and head() == base
        git(repo, "merge-base", "--is-ancestor", base, candidate)
        unchanged(race[0], before)
        events.append({"case": "remote_rewind_between_probe_and_push",
                       "status": "PASS", "candidate_commit": candidate,
                       "ordinary_fast_forward_would_be_possible": True})
        git(bare, "update-ref", ref, tip, base)

        guarded = build("attribute-byte-contract", {"artifact.txt": b"line1\r\nline2\r\n"})
        before = inventory(guarded[0])
        remote_before = head()
        try:
            result = pub.publish(arguments(guarded[0], guarded[1], tip))
        except pub.PublishError as error:
            assert error.code == "index_blob_mismatch"
            assert head() == remote_before
            outcome = "transformed_index_blob_rejected"
        else:
            tip = result["new_head"]
            item = guarded[2]["files"][0]
            assert git(bare, "show", tip+":"+item["destination"]) == b"line1\r\nline2\r\n"
            outcome = "exact_bytes_published"
        unchanged(guarded[0], before)
        events.append({"case": "git_attribute_byte_contract", "status": "PASS", "outcome": outcome})

        fresh = root/"fresh-source"
        command(["git", "-c", "core.hooksPath="+str(no_hooks), "clone", "--no-hardlinks",
                 "--single-branch", "--branch", "main", "--depth", "1",
                 "file://"+str(bare), str(fresh)])
        unseen = subprocess.run(["git", "-C", str(fresh), "cat-file", "-e", tip+"^{commit}"],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60)
        assert unseen.returncode != 0
        fresh_index = sha((fresh/".git/index").read_bytes())
        fresh_config = sha((fresh/".git/config").read_bytes())
        tip = checked_success("fresh_checkout_fetches_checkpoint_parent",
                              build("fresh-clone"), tip, fresh)
        assert git(fresh, "rev-parse", "HEAD").decode().strip() == base
        assert sha((fresh/".git/index").read_bytes()) == fresh_index
        assert sha((fresh/".git/config").read_bytes()) == fresh_config

        wrong_branch = build("forbidden-main")
        args = arguments(wrong_branch[0], wrong_branch[1], tip)
        args.branch = "main"
        try:
            pub.publish(args)
        except pub.PublishError as error:
            assert error.code == "branch_not_dedicated_checkpoint_branch"
        else:
            raise AssertionError("main branch was accepted")
        assert head() == tip and git(bare, "rev-parse", "refs/heads/main").decode().strip() == base
        assert original_checkout() == pristine
        events.append({"case": "main_branch_rejected", "status": "PASS"})
        assert SOURCE.read_bytes() == original_source
        return {"status": "PASS", "publisher_sha256": sha(original_source),
                "controls_sha256": sha(Path(__file__).read_bytes()), "cases": events,
                "case_count": len(events), "first_head": first_tip, "second_head": second_tip,
                "final_fixture_head": tip, "source_checkout_preserved": True,
                "snapshot_sources_preserved": True, "all_remotes_local_bare": True,
                "github_network_calls": 0, "p196_solver_calls": 0,
                "git_version": command(["git", "--version"]).decode().strip(),
                "python_version": sys.version}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    result = run_controls()
    Path(args.output).write_text(json.dumps(result, indent=2)+"\n")
    print(json.dumps(result, sort_keys=True))

if __name__ == "__main__":
    main()
