#!/usr/bin/env python3
"""Export bounded exact maintenance diagnostics; never change an audit result."""
import argparse
import base64
import contextlib
import gzip
import hashlib
import io
import json
from pathlib import Path
import re
import stat
import tempfile
import unittest
from native_common import require, identity, unique_json, atomic_json, safe_member, VerificationError

MAX_LOG_BYTES = 4 * 1024**2
MAX_MEMBER_BYTES = 8 * 1024**2
MAX_TOTAL_BYTES = 16 * 1024**2
MAX_AUDIT_BYTES = 64 * 1024**2
MAX_GZIP_BYTES = 4 * 1024**2
WIRE_PART_BYTES = 32768
RECORD_FAILURES = {"missing", "digest-mismatch", "size-mismatch"}
MANIFEST_FAILURES = {"needs-schema-review", "failed", "generated-not-rerun"}

def exact_log(out, row):
    name = safe_member(row["path"]).as_posix()
    require(name.startswith("logs/"), "Only recorded command logs may be exported")
    path = out / name
    require(path.resolve() == path and not path.is_symlink(), "Aliased diagnostic log")
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111
            and info.st_size == row["bytes"], "Diagnostic log mode/length differs")
    if info.st_size > MAX_LOG_BYTES:
        return None
    with path.open("rb") as stream:
        raw = stream.read(MAX_LOG_BYTES + 1)
    require(identity(raw) == {key: row[key] for key in ("bytes", "sha256", "git_blob")},
            "Whole original diagnostic log identity differs")
    return raw

def failure_projection(value, log):
    summaries = re.findall(rb"(?m)^Manifests: ([0-9]+); file records: ([0-9]+); failures: ([0-9]+)\r?$", log)
    require(len(summaries) == 1, "No unique actual checkpoint command summary")
    observed = tuple(int(x) for x in summaries[0])
    require(observed == (value["manifest_count"], value["file_record_count"], value["failure_count"]),
            "Actual command summary and retained audit document differ")
    files = [row for row in value["records"] if row["status"] in RECORD_FAILURES]
    manifests = [row for row in value["manifests"] if row["status"] in MANIFEST_FAILURES]
    summaries_failed = [row for row in value["summary_checks"] if row["status"] == "inconsistent"]
    structured = value["structured_data"]["errors"]
    documentation = value["documentation_translation_provenance"]
    documentation_failed = [documentation] if documentation["status"] == "failed" else []
    count = len(files) + len(manifests) + len(summaries_failed) + len(structured) + len(documentation_failed)
    require(count == value["failure_count"], "Exact failure projection does not cover original counter")
    return {"schema": "p196.terminal.actual-checkpoint-failure-projection.v1",
            "status": "COMPLETE_EXACT_FAILURE_RECORDS", "failure_count": count,
            "manifest_count": value["manifest_count"], "file_record_count": value["file_record_count"],
            "status_counts": value["status_counts"], "file_failures": files,
            "manifest_failures": manifests, "summary_failures": summaries_failed,
            "structured_errors": structured, "documentation_failures": documentation_failed,
            "qualification": "Derived exact records from the observed audit JSON and matching original command summary; no audit status or gate is changed."}

def frame_members(members, omitted):
    raw = (json.dumps({"schema": "p196.terminal.exact-diagnostics-bundle.v1",
                       "members": members, "omitted": omitted},
                      sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    compressed = gzip.compress(raw, compresslevel=6, mtime=0)
    if len(compressed) > MAX_GZIP_BYTES:
        return {"status": "OMITTED_COMPRESSED_BOUND_USE_ORIGINAL_ARTIFACT",
                "raw_bundle": identity(raw), "gzip": identity(compressed),
                "members": [{key: value for key, value in row.items() if key != "data"}
                            for row in members],
                "omitted": omitted}, None, None
    wire = base64.b64encode(compressed).decode("ascii")
    pieces = [wire[i:i+WIRE_PART_BYTES] for i in range(0, len(wire), WIRE_PART_BYTES)]
    header = {"schema": "p196.terminal.diagnostics-log-export.v1",
              "status": "COMPLETE" if not omitted else "PARTIAL_EXPLICIT_OMISSIONS",
              "raw_bundle": identity(raw), "gzip": identity(compressed),
              "wire_bytes": len(wire), "parts": len(pieces),
              "members": [{key: value for key, value in row.items() if key != "data"}
                          for row in members], "omitted": omitted}
    return header, pieces, hashlib.sha256(wire.encode("ascii")).hexdigest()

def emit(root, out, result):
    root, out = Path(root).resolve(), Path(out).resolve()
    members, omitted, seen, total = [], [], set(), 0
    def include(name, raw, role):
        nonlocal total
        require(name not in seen, "Repeated diagnostic export member")
        seen.add(name)
        pin = identity(raw)
        if len(raw) > MAX_MEMBER_BYTES or total + len(raw) > MAX_TOTAL_BYTES:
            omitted.append({"path": name, **pin, "reason": "EXPLICIT_RAW_BOUND_USE_ORIGINAL_ARTIFACT"})
            return
        total += len(raw)
        members.append({"path": name, "role": role, **pin,
                        "data": base64.b64encode(raw).decode("ascii")})
    captured = {}
    for command in result["commands"]:
        row = command.get("log")
        if not row:
            continue
        raw = exact_log(out, row)
        if raw is None:
            omitted.append({"path": row["path"], **{k: row[k] for k in ("bytes", "sha256", "git_blob")},
                            "reason": "EXPLICIT_SINGLE_LOG_BOUND_USE_ORIGINAL_ARTIFACT"})
        else:
            include(row["path"], raw, "original-required-command-log")
            if command["label"] == "checkpoints-write":
                captured[command["label"]] = raw
    checkpoint = next((x for x in reversed(result["commands"])
                       if x["label"] == "checkpoints-write"), None)
    projection = {"status": "CHECKPOINT_WRITE_NOT_RUN"}
    if checkpoint is not None:
        path = root / "docs/audit/checkpoint_audit.json"
        try:
            require("checkpoints-write" in captured, "Complete checkpoint command log is unavailable")
            require(path.is_file() and not path.is_symlink() and path.resolve() == path,
                    "Observed checkpoint audit is not a regular exact path")
            require(path.stat().st_size <= MAX_AUDIT_BYTES, "Observed checkpoint audit exceeds bound")
            with path.open("rb") as stream:
                raw = stream.read(MAX_AUDIT_BYTES + 1)
            require(len(raw) <= MAX_AUDIT_BYTES, "Observed checkpoint audit grew beyond bound")
            projection = failure_projection(unique_json(raw), captured["checkpoints-write"])
            projection["original_audit_document"] = {"path": "docs/audit/checkpoint_audit.json", **identity(raw)}
            projection["original_command_log"] = checkpoint["log"]
        except (VerificationError, ValueError, KeyError, TypeError, OSError) as error:
            projection = {"status": "FAILURE_PROJECTION_UNAVAILABLE_USE_ORIGINAL_ARTIFACT",
                          "error_type": type(error).__name__, "error": str(error)}
            omitted.append({"path": "derived/CHECKPOINT_FAILURES.json",
                            "reason": projection["status"], "error": str(error)})
    atomic_json(out / "CHECKPOINT_FAILURES.json", projection)
    raw_projection = (out / "CHECKPOINT_FAILURES.json").read_bytes()
    include("derived/CHECKPOINT_FAILURES.json", raw_projection, "derived-exact-error-records-not-a-new-audit")
    header, pieces, digest = frame_members(members, omitted)
    atomic_json(out / "DIAGNOSTIC_LOG_EXPORT.json", header)
    print("TERMINAL_DIAGNOSTICS_BEGIN " + json.dumps(header, sort_keys=True), flush=True)
    if pieces is not None:
        for index, piece in enumerate(pieces):
            print("TERMINAL_DIAGNOSTICS_CHUNK " + json.dumps({
                "index": index, "sha256": hashlib.sha256(piece.encode("ascii")).hexdigest(),
                "data": piece}, sort_keys=True), flush=True)
        print("TERMINAL_DIAGNOSTICS_END " + digest, flush=True)
    return {"status": header["status"], "members": len(members), "omitted": len(omitted),
            "raw_log_bytes": total, "failure_projection_status": projection["status"],
            "export_manifest": identity((out / "DIAGNOSTIC_LOG_EXPORT.json").read_bytes()),
            "native_actions": 0, "audit_status_changed": False}

class DiagnosticExportTests(unittest.TestCase):
    def fixture(self):
        return {"manifest_count": 2, "file_record_count": 2, "failure_count": 5,
                "records": [{"status": "missing", "path": "one"}, {"status": "verified", "path": "two"}],
                "manifests": [{"status": "needs-schema-review", "path": "frozen44"},
                              {"status": "verified", "path": "other"}],
                "summary_checks": [{"status": "inconsistent"}],
                "structured_data": {"errors": [{"path": "bad-json", "error": "bad"}]},
                "documentation_translation_provenance": {"status": "failed", "error": "bad-document"},
                "status_counts": {"missing": 1, "verified": 1}}

    def test_complete_failure_projection_preserves_each_original_error(self):
        value = self.fixture()
        result = failure_projection(value, b"Manifests: 2; file records: 2; failures: 5\n")
        self.assertEqual(result["failure_count"], 5)
        self.assertEqual(result["manifest_failures"], [value["manifests"][0]])
        self.assertEqual(result["file_failures"], [value["records"][0]])
        self.assertEqual(result["structured_errors"], value["structured_data"]["errors"])

    def test_unmatched_or_incomplete_error_projection_fails(self):
        value = self.fixture()
        for log in (b"unrelated old output\n", b"Manifests: 2; file records: 2; failures: 4\n"):
            with self.assertRaises(VerificationError):
                failure_projection(value, log)
        value["failure_count"] = 6
        with self.assertRaises(VerificationError):
            failure_projection(value, b"Manifests: 2; file records: 2; failures: 6\n")

    def test_exact_bytes_and_framing_round_trip(self):
        data = "original diagnostic: \u03bb\n".encode("utf-8")
        row = {"path": "logs/example.log", "role": "original-required-command-log",
               **identity(data), "data": base64.b64encode(data).decode("ascii")}
        header, pieces, digest = frame_members([row], [])
        wire = "".join(pieces)
        self.assertEqual(hashlib.sha256(wire.encode("ascii")).hexdigest(), digest)
        raw = gzip.decompress(base64.b64decode(wire, validate=True))
        self.assertEqual(identity(raw), header["raw_bundle"])
        decoded = json.loads(raw)["members"][0]
        self.assertEqual(base64.b64decode(decoded["data"], validate=True), data)
        self.assertEqual(header["status"], "COMPLETE")

    def test_changed_log_and_unsafe_path_are_rejected(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            (root / "logs").mkdir()
            path = root / "logs/test.log"
            data = b"original\n"
            path.write_bytes(data)
            row = {"path": "logs/test.log", **identity(data)}
            self.assertEqual(exact_log(root, row), data)
            path.write_bytes(b"altered!\n")
            with self.assertRaises(VerificationError):
                exact_log(root, row)
            with self.assertRaises(VerificationError):
                exact_log(root, {"path": "../outside", **identity(data)})

    def test_symlink_and_explicit_log_bound(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            (root / "logs").mkdir()
            target = root / "original.log"
            target.write_bytes(b"x")
            path = root / "logs/test.log"
            path.symlink_to(target)
            with self.assertRaises(VerificationError):
                exact_log(root, {"path": "logs/test.log", **identity(b"x")})
            path.unlink()
            data = b"x" * (MAX_LOG_BYTES + 1)
            path.write_bytes(data)
            self.assertIsNone(exact_log(root, {"path": "logs/test.log", **identity(data)}))

    def test_skipped_checkpoint_is_explicit_no_invented_failure(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            out = root / "evidence"
            out.mkdir()
            with contextlib.redirect_stdout(io.StringIO()):
                result = emit(root, out, {"commands": []})
            self.assertEqual(result["failure_projection_status"], "CHECKPOINT_WRITE_NOT_RUN")
            self.assertFalse(result["audit_status_changed"])
            self.assertEqual(json.loads((out / "CHECKPOINT_FAILURES.json").read_bytes()),
                             {"status": "CHECKPOINT_WRITE_NOT_RUN"})

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true", required=True)
    parser.parse_args()
    result = unittest.TextTestRunner(verbosity=2).run(
        unittest.defaultTestLoader.loadTestsFromTestCase(DiagnosticExportTests))
    return 0 if result.wasSuccessful() else 1

if __name__ == "__main__":
    raise SystemExit(main())
