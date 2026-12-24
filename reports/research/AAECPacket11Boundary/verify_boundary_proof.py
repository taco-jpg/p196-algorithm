"""Read-only verification of fixed, actually accepted boundary proof bytes.
No compiler, checker, model generator or solver is launched. Native source
commit fields identify publication of identical bytes after verification.
"""
import re

STAGES = {'boundary': {'dependency_count': 107, 'endpoints': ['N76RightZeroTripleBoundary.right228_trailing_zero_triple_zero_port', 'N76RightZeroTripleBoundary.right228_leading_zero_triple_clause', 'N76RightZeroTripleBoundary.right228_trailing_zero_triple_clause'], 'hashes': {'compile_log': 'b4297db703f5a1a0b1b6d0afc6d39c256da84c555e95cc3c67a5b1fc7ab9c059', 'gate_manifest': '087215a200a8fca93ce5225dcf306bdba06fcd267ac71abd0c947ce8063e7700', 'gate_report': '12cdfbd5c3e7e5f1f6e3dbc11f63abbf86f33bb3c917a415fea9a735b7aa6883', 'object': '1b4666c867488f3007e0a255b7a9fd97630ba1233cc2ad84c1070feff0d9f1d6', 'replay_log': '9fca33bca6b295f017e5b57597597695828e1e8e7293d62f9fec74d823755e4c', 'runner': '622b2355a818ad669722a5450f3beb2c49a51c34e71192db70523de0429eca6e', 'source': 'fc6e6e2fddf109c5476f781af6fb340d6b19f77b69e55c0eced2aadcd901baed'}, 'module': 'P196.UniformCapGluing.RightZeroTripleBoundary', 'imports': ['P196.UniformCapGluing.RightZeroTripleSmallEncoding']}, 'clock': {'dependency_count': 108, 'endpoints': ['N76RightZeroTripleBoundaryClock.leading_phases_exact', 'N76RightZeroTripleBoundaryClock.trailing_phases_exact', 'N76RightZeroTripleBoundaryClock.boundary_phase_counts', 'N76RightZeroTripleBoundaryClock.right228_leading_boundary_instance', 'N76RightZeroTripleBoundaryClock.right228_trailing_boundary_instance'], 'hashes': {'compile_log': '11eabf62db83a823ccf0afe237e1850bff38d9e860472fa8065cab4f5e14f117', 'gate_manifest': 'b3ab7f5c2878a63a080eb7e37f4824fdc3836c2dad5794730b81797a961a4197', 'gate_report': '322d5e14f531a94f3f2cda0464f203da177f1e448888fa8d172d9ac05784a780', 'object': '3bc2b2acce56c7d1ea563196ab4732ea6068f35073275474c10a0e45259a9c15', 'replay_log': '7f2d4cc38ce541de57e4599d2c3412f04e8de394ff2b3365fe11aa6fae539577', 'runner': '10e058b07a0b8ae44dc04793c195b053e4a3e96b4659161b3f4329b3393d5bb6', 'source': '362b8b4e1eb7e24ccda01d9f0e102f2d238210b07752d8645be6fe37859cdce7'}, 'module': 'P196.UniformCapGluing.RightZeroTripleBoundaryClock', 'imports': ['P196.UniformCapGluing.RightZeroTripleBoundary'], 'consumer_endpoints': ['N76RightZeroTripleBoundaryClock.right228_leading_boundary_instance', 'N76RightZeroTripleBoundaryClock.right228_trailing_boundary_instance']}}
COMPILER = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
COMMIT = "0ec6ab1953fdd05d09c3ea80fa875ae9aa9ea9a2"
RUN_ID = "native:RightZeroTripleBoundaryClock:attempt01"
ANCHOR = {
    "module": "P196.UniformCapGluing.RightZeroTripleSmallEncoding",
    "source_sha256": "60a41298d0042497051a583b07ce83d197111a7aad42421801fca15c69341ce9",
    "endpoint": "N76RightZeroTripleSmallEncoding.right228_zero_triple_after_small_clause",
}


def accepted_boundary_proof(root, family, selected, declaration, api):
    if selected.get("gate_kind") != "native_exact_boundary_chain" or \
            selected.get("source_commit") != COMMIT or selected.get("run_id") != RUN_ID:
        raise ValueError("native execution/publication identity changed")
    if set(selected["native_chain"]) != {"boundary", "clock"}:
        raise ValueError("native stage inventory changed")
    a = selected["hosted_anchor"]
    if a["gate_manifest_sha256"] != "b391534a58c7195a85bd522366987e3c26304d622caea18f2a18b1fc3ed31ad6" or \
            a["gate_report_sha256"] != "75454da59dc0fa8feb47c06541f19e3b682f1ba7c84da40a9e4e62a91de15e8c" or \
            a["object_sha256"] != "b3a9c71e0815da4f6680f505f2cd9fe50330333b8955b0a33087a149ef5155d0":
        raise ValueError("accepted hosted60a anchor changed")
    anchor = api["accepted_proof"](root, "boundary_anchor", a, ANCHOR)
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
    for stage in ("boundary", "clock"):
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
        if stage == "clock":
            leaf_record, leaf_paths, leaf_pins = rec, paths, pins
    spec = STAGES["clock"]
    if declaration["module"] != spec["module"] or declaration["source_sha256"] != spec["hashes"]["source"] or \
            declaration["endpoint"] not in spec["consumer_endpoints"]:
        raise ValueError("unexpected boundary consumer")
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
            "source_commit": COMMIT, "run_id": RUN_ID,
            "execution_origin": "native_exact_source_bytes",
            "source_commit_role": "publication_of_identical_source_after_native_verification",
            "native_steps": leaf_record["steps"], "axioms": leaf_record["axioms"],
            "target_record": leaf_record, "target_record_key": "$", "acceptance_chain": summaries,
            "hosted_anchor": {k: anchor[k] for k in ("module", "source_sha256", "object_sha256",
                              "gate_manifest_sha256", "gate_report_sha256", "run_id")},
            "paths": retained_paths, "pins": retained_pins}
