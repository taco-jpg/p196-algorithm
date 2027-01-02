"""Offline exact-byte reproduction of the finite terminal preservation proposal."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile


def strict(raw):
    def unique(rows):
        out = {}
        for key, value in rows:
            if key in out:
                raise ValueError("Duplicate JSON field")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda x: (_ for _ in ()).throw(ValueError(x)))


def identity(path):
    size = path.stat().st_size
    a = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    b = hashlib.sha256()
    total = 0
    with path.open("rb") as stream:
        for part in iter(lambda: stream.read(65536), b""):
            total += len(part)
            a.update(part)
            b.update(part)
    if total != size:
        raise ValueError("File changed during complete read")
    return dict(bytes=size, git_blob=a.hexdigest(), sha256=b.hexdigest())


def safe(root, relative):
    if (not isinstance(relative, str) or not relative or relative.startswith("/")
            or "\\" in relative or any(x in ("", ".", "..", ".git") for x in relative.split("/"))):
        raise ValueError("Exact relative input path")
    path = root / relative
    if not path.is_file() or path.is_symlink() or root not in path.resolve().parents:
        raise ValueError("Ordinary complete local input")
    return path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--inputs", type=Path, required=True)
    parser.add_argument("--expected", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    inputs = strict(args.inputs.read_bytes())
    expected = strict(args.expected.read_bytes())
    if inputs["schema"] != "p196.tail624.terminal-reproduction-inputs.v1":
        raise ValueError("Selected finite input schema")
    rows = inputs["files"]
    if len({r["relative_path"] for r in rows}) != len(rows):
        raise ValueError("Duplicate input")
    checks = 0
    for row in rows:
        if identity(safe(root, row["relative_path"])) != row["identity"]:
            raise ValueError("Input identity: " + row["relative_path"])
        checks += 1
    with tempfile.TemporaryDirectory(prefix="p196-tail624-terminal-replay-") as temp:
        work = Path(temp)
        for row in rows:
            dest = work / row["relative_path"]
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(safe(root, row["relative_path"]), dest)
        folder = work / "tail624-placement/terminal-phase2"
        env = dict(os.environ)
        env.pop("PYTHONOPTIMIZE", None)
        env.update(PYTHONHASHSEED="0", PYTHONDONTWRITEBYTECODE="1")
        stages = []
        for name, script in [("archive196/check_bridge.py", work / "tail624-placement/archive196-bridge/check_bridge.py")] + [(n, folder / n) for n in ("build_routes.py", "build_support.py", "build_native.py")]:
            result = subprocess.run([sys.executable, str(script)], cwd=work, env=env,
                                    capture_output=True, timeout=600, check=False)
            if result.returncode or result.stderr or len(result.stdout) > 65536:
                raise ValueError("Exact local construction failed: " + name + ": "
                                 + result.stderr.decode("utf8", "replace")[:2000])
            stages.append(dict(script=name, returncode=0, stdout=json.loads(result.stdout)))
            checks += 1
        for row in expected["files"]:
            if identity(safe(work, row["relative_path"])) != row["identity"]:
                raise ValueError("Output identity: " + row["relative_path"])
            checks += 1
        support = strict((folder / "SUPPORT_FILES.json").read_bytes())["files"]
        if {r["path"] for r in support} != {
                p.relative_to(folder / "support").as_posix()
                for p in (folder / "support").rglob("*") if p.is_file()}:
            raise ValueError("Complete support afterimage domain")
        checks += 1
        native = strict((folder / "NATIVE_RESULT.json").read_bytes())
        if native["pending_inputs"] or native["actual_installation"]:
            raise ValueError("Closed source, proposed actual status")
        checks += 1
        answer = dict(
            schema="p196.tail624.terminal-author-reproduction-result.v1",
            status="PASS_EXACT_BYTE_AUTHOR_REPRODUCTION",
            checks=checks, verified_input_files=len(rows),
            reproduced_output_files=len(expected["files"]),
            construction_stages=stages,
            complete_support_domain=True,
            source_authorship="Intake authored these construction and reproduction helpers. This result is not an independent review.",
            original_program_executions=0, original_endpoint_requests=0,
            actual_installation=False, ref_mutations=0,
            current_native_or_owner_credit=False)
    args.output.write_text(json.dumps(answer, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    print(json.dumps(dict(status=answer["status"], checks=checks,
                         inputs=len(rows), outputs=len(expected["files"])), sort_keys=True))


if __name__ == "__main__":
    main()
