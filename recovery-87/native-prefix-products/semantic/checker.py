#!/usr/bin/env python3
"""Add closed common04 custody and reconstruct the whole common05 predecessor proof.

The original 871-object bridge remains a separate unavailable input here. This
script never restores a build directory, executes Lean, or requests an endpoint.
"""
from pathlib import Path
import copy
import importlib.util
import json
import mmap
import os
import traceback
import zipfile

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("closed_common05_review", HERE / "review_common05.py")
Q = importlib.util.module_from_spec(spec)
spec.loader.exec_module(Q)
Q.need(Q.file_pin(HERE / "review_common05.py")["git_blob"] == "bdbef3285ec64ca06f0ec6e2843a675ed5f83a70", "Exact retained common05 reviewer source")


def main():
    source = HERE.parent / "native7768_common04/p196-prefix-18473162564.zip"
    alias = HERE.parent / "native7768_common05/p196-common04-product-18473162564.zip"
    if not alias.exists():
        os.link(source, alias)
    Q.need(not source.is_symlink() and not alias.is_symlink() and os.path.samefile(source, alias), "Exact local source hardlink, no extra acquisition")
    control = HERE / "controls"
    manifest_controls = json.loads((control / "controls.json").read_bytes())
    for name, expected in manifest_controls["files"].items():
        Q.need(Q.file_pin(control / name) == expected, "Whole immutable control " + name)
    module = importlib.util.spec_from_file_location("closed_common04_exact_barrier", control / "resume_core.py")
    R = importlib.util.module_from_spec(module)
    module.loader.exec_module(R)
    C, S, P = R.C, R.S, R.P
    product4, custody4 = Q.extract_local("common04", {
        "name": alias.name, "bytes": 37598204,
        "sha256": "4df39c7d459d3a21997e2961fb6df43dcc09e93335520bee7350e0c0815086a3",
        "members": 2299, "expanded_bytes": 127111697, "limit": 68719476736})
    product5 = HERE / "extracted-product"
    for archive in [source, HERE.parent / "native7768_common05/p196-common05-product-18474654432.zip",
                    HERE.parent / "native7768_common05/p196-common05-evidence-18475847069.zip"]:
        with archive.open("rb") as stream, mmap.mmap(stream.fileno(), 0, access=mmap.ACCESS_READ) as raw, zipfile.ZipFile(archive) as zipped:
            R.T.zip_layout(raw, zipped, zipped.infolist())
        Q.need(True, "Literal complete physical ZIP layout " + archive.name)
    config = C.strict((control / "configuration.json").read_bytes())
    files = C.strict((control / "current-inventory.json").read_bytes())
    queries = C.strict((control / "antecedents/public-p196-clean7768/queries.json").read_bytes())
    retained_selection = C.strict((control / "retained-selection.json").read_bytes())
    root_pin = C.file_pin(control / "Root-INPUT.json")
    controls_pin = C.file_pin(control / "controls.json")
    config_pin = C.file_pin(control / "configuration.json")
    previous = json.loads((HERE / "RESULT.json").read_bytes())
    Q.need(Q.file_pin(HERE / "RESULT.json")["git_blob"] == "2cb827a8dcf9c5dbe0301f90202c6006456d64a0", "Exact separate common05 decision")
    old_source = previous["source"]
    runtime_key = previous["runtime_key"]
    _, schedule = R.bounded_json(product5 / "evidence/compilation-partitions.json")
    _, correspondence = R.bounded_json(product5 / "evidence/source-correspondence.json")
    R.same(C.pin(C.encoded(schedule)), retained_selection["schedule"], "Literal original schedule")
    current = {}
    for index, directory in [(4, product4), (5, product5)]:
        _, manifest = R.bounded_json(directory / "manifest.json", S.MANIFEST_CAP)
        _, execution = R.bounded_json(directory / "evidence/execution.json")
        _, barrier = R.bounded_json(directory / "evidence/resume-prerequisite-barrier.json")
        _, prefix = R.bounded_json(directory / "evidence/public-object-prefix.json")
        provider = {**previous["actual_provider"], "GITHUB_JOB": S.job(index)}
        Q.need(manifest["provider"] == execution["provider"] == provider, "Exact actual original provider")
        for key, value in (("source", old_source), ("runtime_key", runtime_key), ("selection", retained_selection["schedule"]),
                           ("partition", index), ("targets", S.part(schedule, index)["targets"]),
                           ("kernel_replay_acceptance", False), ("private_cache", False), ("inherited_replay_keys", 0)):
            R.same(manifest[key], value, "Exact original suffix manifest " + key)
        R.same(manifest["predecessor_manifests"], prefix["manifests"], "Complete prerequisite manifest map")
        R.same(manifest["prerequisite_inventory"], C.pin(C.encoded(prefix["files"])), "Complete prerequisite generated-file map")
        prior = set().union(*(set(S.part(schedule, n)["targets"]) for n in range(index)))
        Q.need(set(prefix["modules"]) == set(barrier["objects"]) == prior, "Exact prior source and object receipt universe")
        observed = P.census(directory / "payload", set(S.part(schedule, index)["targets"]), config["object_bounds"])
        Q.need(observed == manifest["files"] and len(observed) == manifest["file_count"]
               and sum(v["identity"]["bytes"] for v in observed.values()) == manifest["total_bytes"], "Complete generated-file bytes")
        C.successful(manifest["compile_command"])
        R.same(manifest["compile_command"]["argv"], S.command(schedule, index), "Literal scheduled compilation argv")
        proof = R.validate_current_evidence(directory, manifest, queries, schedule, index, old_source, runtime_key, provider,
            root_pin, controls_pin, config_pin, files, runtime_key["toolchain"], manifest["resume_proof"]["retained_bridge"])
        R.validate_fixture_reports(directory / "evidence")
        R.validate_complete_phases(directory / "evidence", execution)
        current[index] = {"manifest": manifest, "manifest_pin": C.file_pin(directory / "manifest.json"),
                          "proof": proof, "barrier": barrier, "prefix": prefix, "execution": execution}
    first = current[4]["barrier"]
    retained = {"manifest": first["retained_bridge"], "original_barrier": first["original_barrier"],
                "custody": first["closed_original_acquisitions"], "fresh_queries": first["fresh_prefix_queries"]}
    objects = {n: {m: first["objects"][m] for m in S.part(schedule, n)["targets"]} for n in range(4)}
    records = {}
    expected4 = R.prerequisite_barrier(4, old_source, correspondence, schedule, root_pin, controls_pin, retained, records, objects)
    R.same(expected4, first, "Exact carried original871 barrier structure, not physical object admission")
    original_files = current[4]["prefix"]["files"]
    original_manifests = current[4]["prefix"]["manifests"]
    for index in (4, 5):
        row = current[index]
        artifact = {
            "partition": index, "producer_job": S.job(index),
            "artifact_id": "18473162564" if index == 4 else "18474654432",
            "artifact_digest": "4df39c7d459d3a21997e2961fb6df43dcc09e93335520bee7350e0c0815086a3" if index == 4 else "48e2b17aef58d00e38f079be3008874b219486fca31f5776a7a8ede29f52970c",
            "artifact_name": S.artifact_name(previous["actual_provider"], index),
        }
        records[index] = {"partition": index, "artifact": artifact, "manifest": row["manifest_pin"],
                          "evidence": row["proof"]["evidence"], "execution": row["proof"]["execution"], "queries": row["proof"]["queries"]}
        objects[index] = row["proof"]["objects"]
        if index == 4:
            expected5 = R.prerequisite_barrier(5, old_source, correspondence, schedule, root_pin, controls_pin, retained, records, objects)
            R.same(expected5, current[5]["barrier"], "Whole common05 prior barrier independently reconstructed from validated common04")
            R.same(current[5]["prefix"]["files"], dict(sorted({**original_files, **row["manifest"]["files"]}.items())), "Every common05 prerequisite generated row")
            R.same(current[5]["prefix"]["manifests"], {**original_manifests, "4": row["manifest_pin"]}, "Whole common04 manifest added without relabeling originals")
    through05 = R.prerequisite_barrier(6, old_source, correspondence, schedule, root_pin, controls_pin, retained, records, objects)
    Q.need(len(through05["objects"]) == 1307 and through05["fresh_compilations"] == 436
           and through05["retained_compilations"] == 871 and through05["fresh_public_queries"] == 13
           and through05["fresh_query_modules"] == 5, "Exact through05 conditional proof domain")
    for name, value in (("COMMON04_LOCAL_CUSTODY.json", custody4), ("COMMON04_OWNED_PROOF.json", current[4]["proof"]),
                        ("THROUGH05_CONDITIONAL_BARRIER.json", through05)):
        (HERE / name).write_bytes(Q.encoded(value))
    result = {
        "schema": "p196.common04-common05.owned-chain-review.v1", "status": "PASS_TWO_OWNED_PRODUCTS_AND_EXACT_CHAIN",
        "checks": Q.CHECKS, "original_validator": Q.file_pin(control / "resume_core.py"),
        "source": old_source, "Root_input": root_pin, "controls": controls_pin,
        "common05_prior_decision": Q.file_pin(HERE / "RESULT.json"),
        "common04_custody": Q.file_pin(HERE / "COMMON04_LOCAL_CUSTODY.json"),
        "common04_proof": Q.file_pin(HERE / "COMMON04_OWNED_PROOF.json"),
        "conditional_barrier": Q.file_pin(HERE / "THROUGH05_CONDITIONAL_BARRIER.json"),
        "owned_products": {str(i): {"manifest": current[i]["manifest_pin"], "execution": current[i]["proof"]["execution"],
            "fresh_compilations": len(S.part(schedule, i)["targets"]), "generated_files": current[i]["manifest"]["file_count"],
            "generated_bytes": current[i]["manifest"]["total_bytes"], "queries": current[i]["proof"]["queries"],
            "phases": len(current[i]["execution"]["phases"]), "actual_fixture_cases": 145} for i in (4, 5)},
        "independently_owned_modules": 436, "conditional_through05_modules": 1307,
        "original871_object_carrier": "MISSING_RETAINED_BRIDGE_18471248930",
        "retained_connector_transport": "REQUESTED_ONCE_FAILED_NO_BYTES; separately selected Actions acquisition remains pending",
        "retained_object_admission": False, "restored_build_paths": 0, "inherited_replay_credit": 0,
        "new_native_execution": False, "full_7768_acceptance": False, "original_endpoint_requests": 0, "ref_writes": 0,
        "qualification": "Both owned product bodies and their exact chain are complete. The first871 original objects, raw archives and closed journals still require literal whole-prefix validation before any restoration."
    }
    (HERE / "COMMON04_CHAIN_RESULT.json").write_bytes(Q.encoded(result))
    print(json.dumps({"status": result["status"], "checks": Q.CHECKS, "owned_modules": 436, "conditional_modules": 1307,
                      "RESULT": Q.file_pin(HERE / "COMMON04_CHAIN_RESULT.json")}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except BaseException:
        index = 1
        while (HERE / ("CHAIN_FAILURE-%03d.json" % index)).exists():
            index += 1
        (HERE / ("CHAIN_FAILURE-%03d.json" % index)).write_bytes(Q.encoded({"error": traceback.format_exc(), "checks": Q.CHECKS,
            "source": Q.file_pin(__file__), "original_endpoint_requests": 0, "new_native_execution": False}))
        (HERE / ("CHAIN_FAILURE-%03d.py" % index)).write_bytes(Path(__file__).read_bytes())
        raise
