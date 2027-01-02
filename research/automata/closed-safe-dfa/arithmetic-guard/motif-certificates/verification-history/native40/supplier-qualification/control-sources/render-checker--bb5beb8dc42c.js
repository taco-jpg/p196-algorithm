function checkNative40AuthorityRendering(I,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true});
 for(const k of ["builder","block","baseline","input_map","model_checks"])ck("whole."+k,H.equal(H.textPin(I[k].raw),I[k].pin));
 const M=new Function(I.builder.raw+";return {native40AuthorityModel,buildNative40AuthorityBlock,validateNative40AuthorityComponent};")();
 const r=M.native40AuthorityModel(I.inputs,H),v=M.validateNative40AuthorityComponent(I.inputs,H);
 ck("all_model_checks",r.findings.length===0&&r.comparisons===498);
 ck("model_exact_block",r.block===I.block.raw);
 ck("builder_exact_block",M.buildNative40AuthorityBlock(I.inputs,H)===I.block.raw);
 ck("model_exact_saved_checks",H.equal(v,JSON.parse(I.model_checks.raw)));
 ck("baseline_exact",H.equal(JSON.parse(I.baseline.raw),I.inputs.baseline));
 const im=JSON.parse(I.input_map.raw);ck("input_map_exact_roles",H.equal(im.documents,Object.fromEntries(Object.entries(I.inputs.documents).map(([k,w])=>[k,w.pin]))));
 const block=I.block.raw, matches=[...block.matchAll(/json\.loads\(("(?:\\.|[^"\\])*")\)/g)];
 ck("all_literal_arguments_detected",matches.length===173);
 for(let i=0;i<matches.length;i++){const s=JSON.parse(matches[i][1]),x=JSON.parse(s);ck("json_literal_exact_roundtrip."+i,JSON.stringify(x)===s&&JSON.stringify(s)===matches[i][1]);}
 ck("no_raw_string_delimiters",!block.includes("r'''")&&!block.includes('r"""'));
 for(const token of ['m["build_order"]','m["current_consumption"]',"CURRENT_CONSUMED_COUNT","EXPECTED_COUNTS","fresh_targets"])ck("selection_independent."+token,!block.includes(token));
 ck("required_preloaded_manifest",block.includes('require(prior_manifest39 == n40_prior_manifest39,'));
 ck("required_end",block.endsWith('    providers = providers40["providers"]\n'));
 ck("current_provider_name",block.includes('providers40 = json.loads(get_blob(m["baseline"]["actual208"]))'));
 ck("raw_log_not_json",block.includes('n40_original_log_text = get_blob(m["baseline"]["native39_original_job_log"]).decode("utf-8")'));
 ck("observer_current_pass_key",block.includes('all(r["pass"] is True for r in n40_observation["checks"])'));
 ck("exact_path_keyed_member_join",block.includes('{r["path"]:r["pin"] for r in n40_member_readback["members"]} == {r["path"]:r["pin"] for r in n40_inventory["files"]}'));
 ck("whole_input_roles",Object.keys(I.inputs.documents).length===41);
 ck("same_205_complete_rows",block.includes('providers40["providers"][:205] == n40_prior_providers205["providers"]'));
 ck("same_original203",block.includes('n40_prior_providers205["providers"][:203] == n40_prior_providers203["providers"]'));
 const assigned=new Set([...block.matchAll(/^\s{4}([A-Za-z_][A-Za-z_0-9]*) =/gm)].map(x=>x[1]));
 const used=[...new Set([...block.matchAll(/\bn40_[A-Za-z0-9_]+\b/g)].map(x=>x[0]))];
 for(const name of used)ck("all_current_names_defined."+name,assigned.has(name));
 return{schema:"P196_NATIVE40_EMITTED_AUTHORITY_STATIC_RENDERING_CHECK_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),scope:"Exact pure-JavaScript generation/JSON-literal decode check only. Does not claim CPython syntax/runtime validation. Root separately owns the complete emitted Python gate and current caller integration."};
}