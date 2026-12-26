
const V=new Function(load("UniversalCoreBuildLib")+";return{derive,textPin};")();
const prior=load("UniversalCenterAdapterInterim");
const rootBlock=`        root_raw = copy_selected("root-result.json", pin["original_root_result"])
        root_result = json.loads(root_raw)
        require(root_result["status"] == "TWO_MODULES_TWO_ENDPOINTS_PASS"
                and root_result["source_commit"] == pin["source_commit"]
                and str(root_result["workflow_run"]) == pin["workflow_run"]
                and [x["module"] for x in root_result["accepted_modules"]] == expected_modules
                and root_result["native_processes"] == 6
                and root_result["dependency_compilations"] == root_result["dependency_replays"] == 0,
                "Complete original two-center outcome differs")
        origin = (pin["carrier_commit"], pin["publication_root"], pin["source_commit"],
                  pin["workflow_run"], digest(pub_raw), digest(control_raw),
                  digest(runtime_raw), digest(root_raw))
        if shared_origin is None:
            shared_origin = origin
        require(origin == shared_origin, "The two selected originals must share one actual batch")
`;
const prefixBlock=`        expected_prior = list(accepted_prefix)
        require(len(expected_prior) == original_index
                and pin["expected_prior_targets"] == expected_prior
                and pin["prior_target_module_indices"] == list(range(original_index)),
                "Exact ordered accepted original prefix differs")
`;
const rootResultBlock=`        root_entry = dict(result)
        root_entry["result_path"] = pin["folder"] + "/result.json"
        root_entry["result_sha256"] = digest(raws["result.json"])
        require(root_result["accepted_modules"][original_index] == root_entry,
                "Complete original root result must bind this exact accepted target")
`;
const suffix=`        accepted_prefix.append({
            "module": name, "source_sha256": result["source_sha256"],
            "object_sha256": result["object_sha256"],
            "result_sha256": digest(raws["result.json"]),
        })
    require(len(restored) == len(accepted_prefix) == 2,
            "Both original center indices must be preserved")
`;
const changes=[
 ['        old_row = old_control["modules"][original_index]\n',rootBlock+'        old_row = old_control["modules"][original_index]\n',1],
 ['        material = {}\n',rootResultBlock+'        material = {}\n',1],
 ['        expected_prior = []\n',prefixBlock,1],
 ['    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")\n',suffix+'    require(helper.NATIVE_PROCESSES == 0, "Copying old acceptance cannot execute native proofs")\n',1]
];
const next=V.derive(prior.source,changes,"original-center-batch-prefix");
store("UniversalCenterAdapter",{source:next.source,recipe:prior.recipe.concat(next.recipe)});
