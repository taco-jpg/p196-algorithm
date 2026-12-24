#!/usr/bin/env python3
"""Restore frozen inputs for the unchanged researcher5 controller; no native tools."""
import argparse
import base64
import binascii
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import stat
import struct
import subprocess
import sys
import traceback

CONTROL = "research/ci/serotine5_rank_certificate"
BRANCH = "research/serotine5-rank-certificate"
REASSEMBLER_SHA = "aabf99cf5a28e2501be50ebd8f26295af8730d0bff3f543bea898a4ffd2e0ed8"
CONTROLLER_SHA = "fd81d910ea3572a2c408a3ffa12e1f1806f3dc1242e12449c3924a79e2f23516"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()


def unique_object(pairs):
    result = {}
    for name, value in pairs:
        need(name not in result, "duplicate JSON key: " + name)
        result[name] = value
    return result


def decode(data):
    def reject_constant(value):
        raise ValueError("non-finite JSON constant: " + value)
    result = json.loads(data, object_pairs_hook=unique_object, parse_constant=reject_constant)
    need(isinstance(result, dict), "JSON document must be an object")
    return result


def inside(repo, name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name, "invalid path")
    relative = PurePosixPath(name)
    need(not relative.is_absolute() and relative.as_posix() == name and
         all(part not in ("", ".", "..") for part in name.split("/")), "unsafe path: " + name)
    result = repo
    for part in relative.parts:
        result = result / part
        need(not result.is_symlink(), "symlink in input path: " + name)
    return result


def bound_bytes(path, binding):
    need(type(binding["bytes"]) is int and binding["bytes"] >= 0, "invalid bound size")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        info = os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and info.st_size == binding["bytes"], "size/type mismatch: " + str(path))
        raw = stream.read(binding["bytes"] + 1)
    need(len(raw) == binding["bytes"] and digest(raw) == binding["sha256"] and
         git_blob(raw) == binding["git_blob"], "bound bytes mismatch: " + str(path))
    return raw


def stored_gzip_base64(raw):
    # Fixed RFC 1952 header and RFC 1951 stored blocks; no compression-library encoding.
    encoded = bytearray(b"\x1f\x8b\x08\x00\x00\x00\x00\x00\x00\xff")
    offsets = range(0, len(raw), 65535) if raw else (0,)
    for offset in offsets:
        block = raw[offset:offset + 65535]
        encoded.append(1 if offset + len(block) == len(raw) else 0)
        encoded.extend(struct.pack("<HH", len(block), len(block) ^ 0xffff))
        encoded.extend(block)
    encoded.extend(struct.pack("<II", binascii.crc32(raw) & 0xffffffff, len(raw) & 0xffffffff))
    result = base64.b64encode(encoded) + b"\n"
    need(gzip.decompress(base64.b64decode(result[:-1], validate=True)) == raw,
         "stored-gzip transport round trip failed")
    return result


def exclusive_write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o444)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)


def run(args, report):
    repo = args.repo.resolve()
    pins = inside(repo, CONTROL + "/source_pins.json")
    pin_bytes = pins.read_bytes()
    need(digest(pin_bytes) == args.expected_pins_sha256, "workflow/source-pins binding mismatch")
    plan = decode(pin_bytes)
    need(plan["branch"] == BRANCH and plan["control_path"] == CONTROL, "wrong publisher route")
    need(plan["controller_sha256"] == CONTROLLER_SHA and plan["utility_sha256"] == UTILITY_SHA,
         "unchanged proof-controller/gate requirement failed")
    files = plan["input_files"]
    bootstrap = plan["bootstrap"]
    need(Path(__file__).resolve() == inside(repo, bootstrap["script"]).resolve(), "wrong bootstrap script path")
    restored = bootstrap["restored_directory"]
    transports = bootstrap["transport_directory"]
    need(restored == CONTROL + "/inputs/recovered" and transports == CONTROL + "/inputs/transports",
         "wrong generated-input directories")
    extracted = {restored + "/" + name for name in bootstrap["archive_members"]}
    objects = {b["object_transport"] for b in plan["accepted_modules"].values()}
    need(len(extracted) == 295 and len(objects) == 132 and not extracted.intersection(objects),
         "wrong generated-input counts")
    need(all(name.startswith(transports + "/") for name in objects), "transport outside owned prefix")
    generated = extracted | objects
    need(set(bootstrap["generated_input_files"]) == generated and generated <= set(files),
         "generated inputs are not exactly manifest-bound")
    need(len(plan["accepted_modules"]) == 132 and len(plan["target_order"]) == len(plan["targets"]) == 6,
         "wrong six-target/132-pair scope")
    need(len({e for b in plan["targets"].values() for e in b["endpoints"]}) == 21,
         "wrong endpoint inventory")
    for name in sorted(set(files) - generated):
        bound_bytes(inside(repo, name), files[name])
    need(digest(inside(repo, bootstrap["reassembler"]).read_bytes()) == REASSEMBLER_SHA,
         "wrong frozen reassembler")
    restored_path = inside(repo, restored)
    transport_path = inside(repo, transports)
    need(not os.path.lexists(restored_path) and not os.path.lexists(transport_path),
         "never overwrite an earlier input restoration")
    restored_path.parent.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, "-I", "-B", str(inside(repo, bootstrap["reassembler"])),
               str(inside(repo, bootstrap["packet_directory"])), "--destination", str(restored_path),
               "--report", str(args.report_directory / "packet-intake.json")]
    report.update(source_pins_sha256=digest(pin_bytes), reassembler_command=command,
                  reassembler_sha256=REASSEMBLER_SHA, static_files_checked=len(files) - len(generated))
    with (args.report_directory / "packet-intake.log").open("xb") as stream:
        result = subprocess.run(command, cwd=repo, stdout=stream, stderr=subprocess.STDOUT, timeout=180)
    report["reassembler_exit_code"] = result.returncode
    need(result.returncode == 0, "exact packet extraction failed; preserve its actual report/log")
    observed = decode((args.report_directory / "packet-intake.json").read_bytes())
    need(observed["status"] == "VERIFIED_EXACT_INPUT_BYTES_ONLY" and observed["extraction_completed"] is True
         and observed["checked_members"] == 295 and observed["checked_parts"] == 40,
         "packet extraction did not report its exact completed scope")
    actual_extracted = {restored + "/" + p.relative_to(restored_path).as_posix()
                        for p in restored_path.rglob("*") if p.is_file() or p.is_symlink()}
    need(actual_extracted == extracted, "unexpected/missing extracted input")
    for name in sorted(extracted):
        bound_bytes(inside(repo, name), files[name])
    transport_path.mkdir(mode=0o700)
    for name, binding in plan["accepted_modules"].items():
        raw_path = restored + "/" + binding["object"]
        need(raw_path in extracted and binding["source_file"] == restored + "/" + binding["source"],
             "accepted input mapping mismatch: " + name)
        raw = bound_bytes(inside(repo, raw_path), files[raw_path])
        need(len(raw) == binding["object_bytes"] and digest(raw) == binding["object_sha256"],
             "original object binding mismatch: " + name)
        transport = stored_gzip_base64(raw)
        target = binding["object_transport"]
        expected = files[target]
        need(binding["object_encoding"] == "gzip-base64" and
             len(transport) == expected["bytes"] and digest(transport) == expected["sha256"] == binding["object_transport_sha256"] and
             git_blob(transport) == expected["git_blob"] == binding["object_transport_git_blob"],
             "deterministic transport binding mismatch: " + name)
        exclusive_write(inside(repo, target), transport)
    for name in plan["target_order"]:
        binding = plan["targets"][name]
        need(binding["source_file"] == restored + "/" + binding["source"] and
             binding["source_file"] in extracted and restored + "/" + binding["object"] not in extracted,
             "target must have its source and no input object: " + name)
    actual_transports = {transports + "/" + p.relative_to(transport_path).as_posix()
                         for p in transport_path.rglob("*") if p.is_file() or p.is_symlink()}
    need(actual_transports == objects, "unexpected/missing transport")
    for name, binding in files.items():
        bound_bytes(inside(repo, name), binding)
    report.update(status="COPY_ONLY_INPUTS_PREPARED_NO_NATIVE_EXECUTION", extracted_members=295,
                  accepted_object_transports=132, source_only_targets=6, bound_endpoints=21,
                  all_manifest_inputs_checked=len(files), generated_inputs=len(generated),
                  target_order=plan["target_order"], original_receipt_qualifications_preserved=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--expected-pins-sha256", required=True)
    parser.add_argument("--report-directory", type=Path, required=True)
    args = parser.parse_args()
    # Reports stay outside the checkout; controller.prepare gets its own absent directory.
    args.report_directory = args.report_directory.absolute()
    args.report_directory.mkdir(mode=0o700, parents=True, exist_ok=False)
    report = {"schema": "p196.serotine5.exact1489-copy-bootstrap.v1", "status": "FAILED_COPY_ONLY_INPUT_PREPARATION",
              "compiler_calls": 0, "checker_calls": 0, "proof_actions": 0, "new_acceptance_claimed": False,
              "script_sha256": digest(Path(__file__).read_bytes())}
    code = 1
    try:
        need(__debug__, "Python optimization is forbidden")
        run(args, report)
        code = 0
    except Exception as error:
        report.update(error=repr(error), traceback=traceback.format_exc(), partial_files_retained=True)
    encoded = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode("utf-8")
    exclusive_write(args.report_directory / "bootstrap-report.json", encoded)
    sys.stdout.buffer.write(encoded)
    return code


if __name__ == "__main__":
    sys.exit(main())
