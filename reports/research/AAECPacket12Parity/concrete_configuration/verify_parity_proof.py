"""Read-only verification of fixed, actually accepted aligned-parity proofs.
No compiler, checker, model generator or solver is launched. Actual native
receipts bind execution; immutable source blobs locate identical source bytes.
The native source_commit field is null; no publication commit is invented.
"""
import re

STAGES = {
    "physical": {
        "module": "P196.UniformCapGluing.RightAlignedParity",
        "dependency_count": 98,
        "endpoints": [
            "N76RightAlignedParity.non_nine_carry_reset",
            "N76RightAlignedParity.physical_aligned_neighbour_parity",
            "N76RightAlignedParity.right228_low_neighbour_parity"
        ],
        "imports": [
            "P196.UniformCapGluing.RightInteriorCoherenceApplication"
        ],
        "hashes": {
            "source": "3e5c3dcc391040b5b60ed8ea8269307264fc66d2c7254fc066dd013b934c66a3",
            "object": "e9e598c6bad5ed7683b5069f72c80ab5f343877f0b5a81e9521e014919562332",
            "gate_report": "fa831d26cc54357bebadff5fdb3ea2e64ae954ef6f447802a087fa30df23a583",
            "gate_manifest": "3515d52766a8e445a1dc2976c9141371edfd0a93dd13b34ee90f8d079bcc0f1f",
            "runner": "e5ae0c3bf8d5d1e1f9877001bc9f4fd55e55c9520410e40a3be74f581f7e3371",
            "compile_log": "4b0ad314082d80b982e91849034409492d7081787c6a6136380f07ed89a0d4c6",
            "replay_log": "6e8d2d1bafbc206fdb45fc6a59aaa8565972dbd9e9e4b1a3fb050751f4d66bcb"
        }
    },
    "encoding": {
        "module": "P196.UniformCapGluing.RightAlignedParityEncoding",
        "dependency_count": 104,
        "endpoints": [
            "N76RightAlignedParityEncoding.neighbourCube_sound",
            "N76RightAlignedParityEncoding.neighbourCube_cover",
            "N76RightAlignedParityEncoding.parityLiteral_exact",
            "N76RightAlignedParityEncoding.right228_low_neighbour_parity_clause"
        ],
        "imports": [
            "P196.UniformCapGluing.RightAlignedParity",
            "P196.UniformCapGluing.RightZeroTripleApplication"
        ],
        "hashes": {
            "source": "b65874d7cce864af7a58da9a66ac473c3bb197f65cd56d2ade1373e4f8e36874",
            "object": "c6f755bfa250c984a57f6d17a48a6b74a0d38013cea0a0aaf22095cdf9658f78",
            "gate_report": "13d76b17688c7ffc1617caba439d9c2280f11ec71d9bbb55ba1b031afbfd2cc1",
            "gate_manifest": "b76fa587ab13ecc304802d3258cf29dcb52198f1d44db5d03ebe962d765ed806",
            "runner": "358521a4944d1e6195bdd82c8a91e101c980c19ed9b97b3931a4b990f8324fa4",
            "compile_log": "e03f94be521f5c393fca6b7ecb6acc28c27a25ff9bf5d78a3f6a881e6094566d",
            "replay_log": "2f1398a3adf984954d5ac87e7dd8d38d148ca2d3b8a3f183ff01aa0b50904934"
        },
        "consumer_endpoints": [
            "N76RightAlignedParityEncoding.right228_low_neighbour_parity_clause"
        ]
    }
}
COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
COMMIT = None
SOURCE_BLOB = "e7ff78c64f150376ff035fe910d79e089ef8e1c1"
RUN_ID = "native:RightAlignedParityEncoding:attempt02"
ANCHOR = {
    "module": "P196.UniformCapGluing.RightZeroTripleSmallEncoding",
    "source_sha256": "60a41298d0042497051a583b07ce83d197111a7aad42421801fca15c69341ce9",
    "endpoint": "N76RightZeroTripleSmallEncoding.right228_zero_triple_after_small_clause",
}


def accepted_parity_proof(root, family, selected, declaration, api):
    if selected.get("gate_kind") != "native_exact_aligned_parity_chain" or \
            selected.get("source_commit") != COMMIT or selected.get("source_git_blob") != SOURCE_BLOB or \
            selected.get("run_id") != RUN_ID:
        raise ValueError("native execution/publication identity changed")
    if set(selected["native_chain"]) != {"physical", "encoding"}:
        raise ValueError("native stage inventory changed")
    a = selected["hosted_anchor"]
    if a["gate_manifest_sha256"] != "b391534a58c7195a85bd522366987e3c26304d622caea18f2a18b1fc3ed31ad6" or \
            a["gate_report_sha256"] != "75454da59dc0fa8feb47c06541f19e3b682f1ba7c84da40a9e4e62a91de15e8c" or \
            a["object_sha256"] != "b3a9c71e0815da4f6680f505f2cd9fe50330333b8955b0a33087a149ef5155d0":
        raise ValueError("accepted hosted60a anchor changed")
    anchor = api["accepted_proof"](root, "parity_anchor", a, ANCHOR)
    manifest = api["read_json"](anchor["paths"]["gate_manifest"])
    report = api["read_json"](anchor["paths"]["gate_report"])
    known = {}
    for name, spec in manifest["modules"].items():
        if name in manifest["pending_modules"]:
            row = report["targets"][name]
            if not row["passed"] or row["compiled_olean_sha256"] != row["post_replay_olean_sha256"]:
                raise ValueError("unaccepted anchor object")
            obj = row["post_replay_olean_sha256"]
        else:
            obj = spec["olean_sha256"]
        known[name] = {"source_sha256": spec["source_sha256"], "object_sha256": obj,
                       "imports": spec["imports"]}
    retained_paths = {"anchor_" + k: v for k, v in anchor["paths"].items()}
    retained_pins = {"anchor_" + k: v for k, v in anchor["pins"].items()}
    summaries = {}
    for stage in ("physical", "encoding"):
        spec = STAGES[stage]
        choice = selected["native_chain"][stage]
        if set(choice) != set(spec["hashes"]):
            raise ValueError("native file inventory changed")
        paths = {k: api["configured_path"](root, v) for k, v in choice.items()}
        pins = {k: api["check_pin"](paths[k], h, stage + "." + k)
                for k, h in spec["hashes"].items()}
        rec = api["read_json"](paths["gate_report"])
        contract = api["read_json"](paths["gate_manifest"])
        if rec["module"] != spec["module"] or rec["source_sha256"] != spec["hashes"]["source"] or \
                rec["object_sha256"] != spec["hashes"]["object"] or \
                rec["contract_sha256"] != spec["hashes"]["gate_manifest"] or \
                rec["runner_sha256"] != spec["hashes"]["runner"]:
            raise ValueError("native module/source/object identity changed")
        flags = ("passed", "source_unchanged", "dependencies_unchanged",
                 "contract_unchanged", "object_unchanged_during_replay")
        if not all(rec.get(k) is True for k in flags) or rec["dependency_rebuilds"] != 0:
            raise ValueError("native acceptance flags changed")
        if rec["compiler_sha256"] != COMPILER or rec["checker_sha256"] != CHECKER or \
                rec["full_repository_gate"] is not False or rec["historical_process_resumed"] is not False:
            raise ValueError("native compiler/checker or execution scope changed")
        if rec["limits"] != {"threads": 1, "address_space_bytes": 8589934592,
                              "cpu_seconds_per_command": 1200, "wall_seconds_per_command": 1200}:
            raise ValueError("native resource limits changed")
        if [s["name"] for s in rec["steps"]] != ["compile", "kernel_replay"] or \
                not all(s["exit"] == s["native_returncode"] == 0 for s in rec["steps"]):
            raise ValueError("native compile/replay0 required")
        cc, kc = [s["command"] for s in rec["steps"]]
        if "-j1" not in cc or "-DwarningAsError=true" not in cc or cc[-1] != rec["source"] or \
                kc[-1] != spec["module"] or "-v" not in kc:
            raise ValueError("native commands changed")
        text = paths["source"].read_text()
        if re.search(r"\b(?:sorry|admit|axiom|native_decide|run_cmd|run_elab|unsafe|implemented_by)\b", text):
            raise ValueError("forbidden source construct")
        imports = re.findall(r"^import\s+([^\s]+)\s*$", text, re.MULTILINE)
        if imports != spec["imports"]:
            raise ValueError("native import inventory changed")
        expected = set()
        todo = list(imports)
        while todo:
            name = todo.pop()
            if name not in known:
                if name.startswith("P196.") or name == "InteriorEncodingReflection":
                    raise ValueError(("unbound custom import", name))
                continue
            if name in expected:
                continue
            expected.add(name)
            todo.extend(known[name]["imports"])
        if len(expected) != spec["dependency_count"] or len(rec["dependencies"]) != len(expected) or \
                {d["module"] for d in rec["dependencies"]} != expected or \
                rec["dependencies"] != contract["dependencies"] or contract["dependency_rebuilds"] != 0:
            raise ValueError("native exact dependency closure changed")
        for dep in rec["dependencies"]:
            ref = known[dep["module"]]
            if any(dep[k] != ref[k] for k in ("source_sha256", "object_sha256", "imports")):
                raise ValueError(("native source/object pair changed", dep["module"]))
        if len(contract["targets"]) != 1:
            raise ValueError("native target inventory changed")
        target = contract["targets"][0]
        if target["module"] != spec["module"] or target["source_sha256"] != spec["hashes"]["source"] or \
                set(target["dependency_modules"]) != expected or set(target["endpoints"]) != set(spec["endpoints"]):
            raise ValueError("native target contract changed")
        log = paths["compile_log"].read_text().replace("\n ", " ")
        printed = {n: [v.strip() for v in (a or "").split(",") if v.strip()] for n, a in
                   re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", log)}
        if printed != rec["axioms"] or set(printed) != set(spec["endpoints"]) or \
                not all(set(a) <= {"propext", "Classical.choice", "Quot.sound"} for a in printed.values()):
            raise ValueError("printed native axiom inventory changed")
        known[spec["module"]] = {"source_sha256": spec["hashes"]["source"],
                                  "object_sha256": spec["hashes"]["object"], "imports": imports}
        retained_paths.update({stage + "_" + k: v for k, v in paths.items()})
        retained_pins.update({stage + "_" + k: v for k, v in pins.items()})
        summaries[stage] = {"module": spec["module"], "pins": spec["hashes"],
                            "native_steps": rec["steps"], "axioms": rec["axioms"], "dependencies": len(expected)}
        if stage == "encoding":
            leaf_record, leaf_paths, leaf_pins = rec, paths, pins
    spec = STAGES["encoding"]
    if declaration["module"] != spec["module"] or declaration["source_sha256"] != spec["hashes"]["source"] or \
            declaration["endpoint"] not in spec["consumer_endpoints"]:
        raise ValueError("unexpected parity consumer")
    for kind in ("source", "object", "gate_manifest", "gate_report"):
        if selected[kind + "_sha256"] != spec["hashes"][kind] or \
                api["configured_path"](root, selected[kind]) != leaf_paths[kind]:
            raise ValueError("native leaf aliases changed")
        retained_paths[kind] = leaf_paths[kind]
        retained_pins[kind] = leaf_pins[kind]
    return {"family": family, "module": spec["module"], "endpoint": declaration["endpoint"],
            "source_sha256": spec["hashes"]["source"], "object_sha256": spec["hashes"]["object"],
            "gate_report_sha256": spec["hashes"]["gate_report"],
            "gate_manifest_sha256": spec["hashes"]["gate_manifest"],
            "source_commit": COMMIT, "source_git_blob": SOURCE_BLOB, "run_id": RUN_ID,
            "execution_origin": "native_exact_source_bytes",
            "source_commit_role": "native_receipt_binds_execution; Git_blob_locates_identical_source; no_publication_commit_claim",
            "native_steps": leaf_record["steps"], "axioms": leaf_record["axioms"],
            "target_record": leaf_record, "target_record_key": "$", "acceptance_chain": summaries,
            "hosted_anchor": {k: anchor[k] for k in ("module", "source_sha256", "object_sha256",
                              "gate_manifest_sha256", "gate_report_sha256", "run_id")},
            "paths": retained_paths, "pins": retained_pins}
