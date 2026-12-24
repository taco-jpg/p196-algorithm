"""Read-only verification of fixed, actually accepted shifted-pair proofs.
No compiler, checker, model generator or solver is launched. Actual native
receipts bind execution; immutable source blobs locate identical source bytes.
The source_commit identifies publication after the native verification.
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
    },
    "shifted_physical": {
        "module": "P196.UniformCapGluing.RightShiftedNonNine",
        "dependency_count": 100,
        "endpoints": [
            "N76RightShiftedNonNine.physical_shifted_non_nine",
            "N76RightShiftedNonNine.right228_high_non_nine_pair"
        ],
        "imports": [
            "P196.UniformCapGluing.RightAlignedParity",
            "P196.UniformCapGluing.RightSpatialFifthCoherence"
        ],
        "hashes": {
            "source": "358e4143aa9d0f0d8f7f461d39b6ca886b6db778a2e069bf1c8b44175ace7080",
            "object": "be2c9cd1477ce3171ef16cfc1cc072d688115276a83846ccaf9c77b910bf93e6",
            "gate_report": "74e36d9bb7cde8e13c3905d8915773b6da1a682c8653d727e4dc91ac78e6dbb1",
            "gate_manifest": "f151c3d5e765b15ab2e0eb0450ccd55f8c17cd400f32a792ccc6e099d3254d6a",
            "runner": "45c4c2cd97a0657630a4b4544d03eba11677aee9d5595e8c125329ba448d3a4f",
            "compile_log": "75cf6f435a9e683a348f4b6789509cdabe401de52321fe1d0bf0e122662fcc34",
            "replay_log": "8762a377d57271590c99c2483f4de9406c46aaaeb01b46cad5f672efc2b0fb50"
        }
    },
    "shifted_encoding": {
        "module": "P196.UniformCapGluing.RightShiftedParityEncoding",
        "dependency_count": 106,
        "endpoints": [
            "N76RightShiftedParityEncoding.foldCube_sound",
            "N76RightShiftedParityEncoding.foldCube_cover",
            "N76RightShiftedParityEncoding.shiftedParityLiteral_exact",
            "N76RightShiftedParityEncoding.right228_high_pair_parity_clause"
        ],
        "imports": [
            "P196.UniformCapGluing.RightShiftedNonNine",
            "P196.UniformCapGluing.RightAlignedParityEncoding"
        ],
        "hashes": {
            "source": "ad2934fc25d0dbb3d83dc734d482fdaf390165cb4ee243abde52d0b4718bc98b",
            "object": "f3d2ad03b0eb4487d994abe21d49168dfacaf6af8b6810fb97d7f169569a4ab0",
            "gate_report": "d79611195fdd1123c886f6b6803f7feb03614a913eb81476a29906f2b2d15948",
            "gate_manifest": "1211bf574f781062ad9107a249fb3a54b8b44922e27dcba8e2241f60ee06df84",
            "runner": "47139a423068fe2c050c638719933c3601eff3e5a3b87a6d9694ba5c735554ac",
            "compile_log": "ca4c6e71ca2e96aa09df2d91469c813075d673b6724d237aea8dbca9268c382a",
            "replay_log": "f3581c1dbd8aff23681a6a556af78178766a49e3ffe333735b32c7de707ef9da"
        },
        "consumer_endpoints": [
            "N76RightShiftedParityEncoding.right228_high_pair_parity_clause"
        ]
    }
}
COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
COMMIT = "8f1693ab246af318dc3cf22a11bdd8234595a9de"
SOURCE_BLOB = "1014ad1539ac54d56fddc2d518b1642a50a4d808"
RUN_ID = "native:RightShiftedParityEncoding:attempt01"
ANCHOR = {
    "module": "P196.UniformCapGluing.RightZeroTripleSmallEncoding",
    "source_sha256": "60a41298d0042497051a583b07ce83d197111a7aad42421801fca15c69341ce9",
    "endpoint": "N76RightZeroTripleSmallEncoding.right228_zero_triple_after_small_clause",
}


def accepted_shifted_parity_proof(root, family, selected, declaration, api):
    if selected.get("gate_kind") != "native_exact_shifted_parity_chain" or \
            selected.get("source_commit") != COMMIT or selected.get("source_git_blob") != SOURCE_BLOB or \
            selected.get("run_id") != RUN_ID:
        raise ValueError("native execution/publication identity changed")
    if set(selected["native_chain"]) != {"physical", "encoding", "shifted_physical", "shifted_encoding"}:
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
    for stage in ("physical", "encoding", "shifted_physical", "shifted_encoding"):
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
        if stage == "shifted_encoding":
            leaf_record, leaf_paths, leaf_pins = rec, paths, pins
    spec = STAGES["shifted_encoding"]
    if declaration["module"] != spec["module"] or declaration["source_sha256"] != spec["hashes"]["source"] or \
            declaration["endpoint"] not in spec["consumer_endpoints"]:
        raise ValueError("unexpected shifted parity consumer")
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
            "source_commit_role": "publication_of_identical_source_after_native_verification; no_Actions_execution_claim",
            "native_steps": leaf_record["steps"], "axioms": leaf_record["axioms"],
            "target_record": leaf_record, "target_record_key": "$", "acceptance_chain": summaries,
            "hosted_anchor": {k: anchor[k] for k in ("module", "source_sha256", "object_sha256",
                              "gate_manifest_sha256", "gate_report_sha256", "run_id")},
            "paths": retained_paths, "pins": retained_pins}
