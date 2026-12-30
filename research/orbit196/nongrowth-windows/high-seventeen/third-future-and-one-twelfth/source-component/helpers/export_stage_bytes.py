#!/usr/bin/env python3
"""Exact raw stage-byte export; does not execute Lean or acquire an archive."""
import base64
import hashlib
import json
import os
from pathlib import Path
import time


def byte_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}


class RawStageExporter:
    def __init__(self, gate_module, evidence, limits):
        self.g = gate_module
        self.evidence = evidence
        self.limits = limits
        self.events = evidence / "raw-native-export-events"
        self.events.mkdir(exist_ok=True)
        self.g.root_directory(str(self.events))
        self.spent = 0.0
        self.sequence = len(list(self.events.glob("start-*.json")))
        self.completed = {}
        self.missing_members = set()
        for path in sorted(self.events.glob("done-*.json")):
            rec, raw = self.g.file_record(path, limits["small_input_bytes"], True)
            item = self.g.load_json(raw, "previous raw export completion")
            self.g.require(item["schema"] == "p196-original18-native-raw-export-file-v1",
                           "Wrong raw-export completion")
            self.completed[item["member"]] = item["record"]

    def tick(self, started):
        self.g.require(self.spent + time.monotonic() - started <
                       self.limits["raw_export_wall_seconds"], "Raw-export collection budget exhausted")

    def emit(self, member):
        path = self.evidence / self.g.safe_relative(member)
        if not path.exists():
            return None
        path = self.g.regular_path(self.evidence, member)
        maximum = self.limits["raw_export_stream_max_bytes"] if path.suffix == ".bin" else self.limits["small_input_bytes"]
        started = time.monotonic()
        try:
            self.tick(started)
            original = self.g.file_record(path, maximum)
            pin = {k: original[k] for k in ("bytes", "sha256", "git_blob")}
            if member in self.completed:
                self.g.require(self.completed[member] == pin, "Previously exported raw file changed")
                return pin
            self.g.require(len(self.completed) < self.limits["raw_export_max_files"],
                           "Raw native export file bound exceeded")
            self.sequence += 1
            transfer = str(self.sequence).zfill(4)
            chunk_bytes = self.limits["raw_export_chunk_bytes"]
            count = (pin["bytes"] + chunk_bytes - 1) // chunk_bytes
            header = {"schema": "p196-original18-native-raw-export-file-v1",
                      "transfer": transfer, "member": member, "record": pin,
                      "chunk_bytes": chunk_bytes, "chunks": count, "raw_bytes_not_reserialized": True}
            self.g.write_json(self.events / ("start-" + transfer + ".json"), header)
            print("ORIGINAL18_NATIVE_RAW_BEGIN " +
                  json.dumps(header, sort_keys=True, separators=(",", ":")), flush=True)
            total = 0
            sha = hashlib.sha256()
            git = hashlib.sha1(("blob " + str(pin["bytes"]) + "\0").encode("ascii"))
            with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
                for number in range(count):
                    self.tick(started)
                    raw = stream.read(min(chunk_bytes, pin["bytes"] - total))
                    self.g.require(raw and len(raw) <= chunk_bytes, "Incomplete raw export read")
                    piece = {"schema": "p196-original18-native-raw-export-chunk-v1",
                             "transfer": transfer, "member": member, "number": number,
                             "offset": total, "file_record": pin, "chunk_record": byte_identity(raw),
                             "base64": base64.b64encode(raw).decode("ascii")}
                    sha.update(raw)
                    git.update(raw)
                    total += len(raw)
                    print("ORIGINAL18_NATIVE_RAW_CHUNK " +
                          json.dumps(piece, sort_keys=True, separators=(",", ":")), flush=True)
                self.g.require(stream.read(1) == b"", "Raw file grew during export")
            self.g.require(total == pin["bytes"] and sha.hexdigest() == pin["sha256"]
                           and git.hexdigest() == pin["git_blob"], "Raw export byte identity differs")
            self.g.require(self.g.file_record(path, maximum) == original, "Raw file changed during export")
            self.tick(started)
            self.g.write_json(self.events / ("done-" + transfer + ".json"), header)
            self.completed[member] = pin
            print("ORIGINAL18_NATIVE_RAW_COMPLETE " +
                  json.dumps(header, sort_keys=True, separators=(",", ":")), flush=True)
            return pin
        finally:
            self.spent += time.monotonic() - started

    def required(self, member):
        result = self.emit(member)
        if result is None:
            self.missing_members.add(member)
            print("ORIGINAL18_NATIVE_RAW_MISSING " + json.dumps({
                "schema": "p196-original18-native-raw-missing-v1",
                "member": member, "record": None, "raw_bytes_invented": False,
                "reason": "Expected attempted-stage file was not present at collection"
            }, sort_keys=True, separators=(",", ":")), flush=True)
        else:
            self.missing_members.discard(member)
        return result

    def process(self, name):
        for tail in ("started.json", "process-result.json", "stdout.bin", "stderr.bin"):
            self.required("stages/" + name + "/" + tail)

    def stage(self, name):
        self.process(name)
        self.required("stage-inputs/" + name + ".json")
        self.required("stage-results/" + name + ".json")

    def collect_existing(self):
        stages = self.evidence / "stages"
        if stages.exists():
            self.g.root_directory(str(stages))
            for directory in sorted(stages.iterdir()):
                self.g.require(directory.is_dir() and not directory.is_symlink(), "Invalid stage directory")
                if directory.name in ("compiler-before-native", "compiler-after-native"):
                    self.process(directory.name)
                else:
                    self.stage(directory.name)
        for member in ("compiler-before-native.json", "compiler-after-native.json",
                       "attempt-result.json", "retained302-validation.json",
                       "continuation-acceptance.json"):
            self.emit(member)
        return {"schema": "p196-original18-native-raw-export-summary-v1",
                "files": self.completed, "file_count": len(self.completed),
                "export_elapsed_seconds": self.spent,
                "missing_expected_files": sorted(self.missing_members),
                "all_expected_attempt_files_present": not self.missing_members,
                "full_raw_originals_remain_in_artifact": True,
                "native_acceptance_claimed_by_exporter": False}
