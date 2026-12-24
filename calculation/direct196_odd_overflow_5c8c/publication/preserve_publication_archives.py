#!/usr/bin/env python3
"""Preserve exact publication workflow archives without inferring main installation."""
from __future__ import annotations
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re

PREFIX = "calculation/direct196_odd_overflow_5c8c"
BASE_SHA = "794cc8a1c2ddc95fb1154df2bd2eb3adde38b88e79c1d3345ce5b10d7c147876"
ROLES = {"preparation", "maintenance", "publication", "earlier_preflight"}


def need(ok, message):
    if not ok:
        raise ValueError(message)


def validate_origin(spec, run, metadata):
    for key in ("source_commit",):
        need(re.fullmatch(r"[0-9a-f]{40}", spec[key]) is not None, "immutable source identity")
    need(run["id"] == spec["run_id"] and run["run_attempt"] == spec["run_attempt"]
         and run["head_sha"] == spec["source_commit"] and run["status"] == "completed"
         and run["conclusion"] == spec["conclusion"], "exact completed original execution")
    need(spec["conclusion"] in ("success", "failure"), "completed original outcome required")
    need(metadata["id"] == spec["artifact_id"] and metadata["name"] == spec["artifact_name"]
         and metadata["size_in_bytes"] == spec["artifact_bytes"]
         and metadata["digest"] == "sha256:" + spec["artifact_sha256"]
         and metadata["expired"] is False, "exact original artifact identity")
    need(metadata["workflow_run"]["id"] == spec["run_id"]
         and metadata["workflow_run"]["head_sha"] == spec["source_commit"],
         "artifact belongs to the original workflow")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    root = Path.cwd().resolve()
    out = args.out.resolve()
    need(not out.is_relative_to(root), "evidence stays outside checkout")
    out.mkdir(parents=True, exist_ok=True)
    import hashlib
    base_path = root / PREFIX / "publication/preserve_artifact_blobs.py"
    need(hashlib.sha256(base_path.read_bytes()).hexdigest() == BASE_SHA,
         "unchanged reviewed archive/blob implementation")
    module = importlib.util.spec_from_file_location("original_artifact_exporter", base_path)
    E = importlib.util.module_from_spec(module)
    module.loader.exec_module(E)
    request_raw = args.request.read_bytes()
    request = E.parse(request_raw)
    need(request["repository"] == E.REPOSITORY
         and request["phase"] == "exact_publication_archives", "fixed repository and scope")
    specs = request["archives"]
    need(1 <= len(specs) <= 4 and len({x["role"] for x in specs}) == len(specs)
         and all(x["role"] in ROLES for x in specs), "bounded distinct archive roles")
    reader = E.load_restorer(root)
    api = "https://api.github.com/repos/" + E.REPOSITORY
    receipt = {
        "schema": 1, "status": "STARTED", "phase": request["phase"],
        "export_source_commit": os.environ["GITHUB_SHA"],
        "export_run_id": os.environ["GITHUB_RUN_ID"],
        "export_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "request_sha256": E.sha(request_raw), "records": [],
        "main_installation_inferred": False, "new_acceptance_inferred": False,
        "lean_calls": 0, "catalog_calls": 0, "ref_updates": 0,
    }
    def save():
        (out / "receipt.json").write_bytes(E.encoded(receipt))
    save()
    for spec in specs:
        role = spec["role"]
        run_raw = reader.get(api + "/actions/runs/" + str(spec["run_id"]))
        metadata_raw = reader.get(api + "/actions/artifacts/" + str(spec["artifact_id"]))
        validate_origin(spec, E.parse(run_raw), E.parse(metadata_raw))
        need(0 < spec["artifact_bytes"] <= E.MAX_ARCHIVE, "bounded original ZIP")
        raw = reader.get(api + "/actions/artifacts/" + str(spec["artifact_id"]) + "/zip")
        need(len(raw) == spec["artifact_bytes"] and E.sha(raw) == spec["artifact_sha256"],
             "downloaded original bytes")
        directory = out / role
        directory.mkdir()
        archive = directory / "original_workflow_artifact.zip"
        archive.write_bytes(raw)
        staged = [("original_workflow_artifact.zip", raw),
                  ("run_metadata.original.json", run_raw),
                  ("artifact_metadata.original.json", metadata_raw)]
        with E.checked_archive(archive) as z:
            members = [name for name in z.namelist() if not name.endswith("/")]
            need(len(members) <= 128, "bounded original artifact members")
            staged.extend(("members/" + name, z.read(name)) for name in members)
        for name, data in staged:
            pin = E.blob(reader, data)
            record = dict(role=role, path=name, **pin)
            receipt["records"].append(record)
            save()
            print("P196_PUBLICATION_ARCHIVE_BLOB " + json.dumps(record, sort_keys=True), flush=True)
    receipt["status"] = "PASS_EXACT_ARCHIVES_PRESERVED"
    save()
    pin = E.blob(reader, (out / "receipt.json").read_bytes())
    print("P196_PUBLICATION_ARCHIVE_RECEIPT " + json.dumps(pin, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
