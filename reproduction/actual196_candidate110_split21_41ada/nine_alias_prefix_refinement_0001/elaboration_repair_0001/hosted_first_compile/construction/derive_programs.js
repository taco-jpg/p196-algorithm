function deriveRepairPrograms(s,D,H,derive,I){
 const C=s.config,O=s.old_config,f=s.files,op=(a,b,label)=>[a,b,label,true];
 derive(s,D,H,"official/replay_owned_module.py",[],true);
 derive(s,D,H,"compile_source/harness/compile_new_module.py",[
 op(D["accepted_imports.json"].pin.sha256,f["accepted_imports.json"].pin.sha256,"Current fifteen-import receipt digest"),
 op(D["compile_source/harness/execution_inputs.json"].pin.sha256,f["compile_source/harness/execution_inputs.json"].pin.sha256,"Current protected input digest")]);
 derive(s,D,H,"restore_inputs.py",[
 op(D["requirements.json"].pin.sha256,f["requirements.json"].pin.sha256,"Current exact restoration requirements"),
 op(D["checkout_payload_index.json"].pin.sha256,f["checkout_payload_index.json"].pin.sha256,"Current checkout index digest"),
 op("CHECKOUT_INDEX_BYTES = "+D["checkout_payload_index.json"].pin.bytes,"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,"Current index byte length"),
 op(D["checkout_payload_index.json"].data.git_tree,C.checkout.tree,"Current checkout immutable tree"),
 op("index['total_payload_bytes'] == "+O.checkout.bytes,"index['total_payload_bytes'] == "+C.checkout.bytes,"Current checkout total byte bound"),
 op("len(index['entries']) == "+O.checkout.count,"len(index['entries']) == "+C.checkout.count,"Current checkout entries"),
 op("index['entry_count'] == "+O.checkout.count,"index['entry_count'] == "+C.checkout.count,"Current checkout declared count")]);
 derive(s,D,H,"official/run_same_object.py",[op("SOURCE_BYTES = "+O.source.bytes,"SOURCE_BYTES = "+C.source.bytes,"Exact changed target bytes")]);
 derive(s,D,H,"workflow.yml.draft",[
 op("name: NineAliasPrefixRefinement0001 first compile and same-object verification","name: NineAliasPrefixRefinement0001 normalization repair1 and same-object verification","Changed-source workflow description"),
 op("p196-nine-alias-prefix-refinement-0001-first-compile-","p196-nine-alias-prefix-refinement-0001-elaboration-repair1-compile-","Distinct retained artifact name")]);
 derive(s,D,H,"print_retained_diagnostics.py");derive(s,D,H,"owned_decoder/decode_owned_original.js");
 const map=x=>s.replacements.reduce((v,[a,b])=>v.split(a).join(b),x),g=map(D["require_actual_dependencies.py"].raw);
 const a=g.indexOf("    need(contracts['schema']"),b=g.indexOf("    for key, expected in contracts['source_api']");
 const c=g.indexOf("    need(root_review['schema']"),e=g.indexOf("    prefix_contract =");
 if(a<0||b<=a||c<0||e<=c)throw Error("Missing authoritative API guard boundaries");
 derive(s,D,H,"require_actual_dependencies.py",[
 op(g.slice(a,b),I.peer_guard,"Actual current independent repair API schema and selectors"),
 op(g.slice(c,e),I.Root_guard,"Actual current Root repair API schema and selectors"),
 op("binding['source_bytes'] == plan['source_bytes'] == "+O.source.bytes,"binding['source_bytes'] == plan['source_bytes'] == "+C.source.bytes,"Current dependency source byte length"),
 op("source_inventory['source_bytes'] == "+O.source.bytes,"source_inventory['source_bytes'] == "+C.source.bytes,"Current accepted inventory target byte length"),
 op("len(git_rows) == "+O.checkout.count,"len(git_rows) == "+C.checkout.count,"Current checkout Git rows"),
 op("len(index['entries']) == "+O.checkout.count,"len(index['entries']) == "+C.checkout.count,"Current checkout index rows"),
 op("transport['checkout']['unique_payloads'] == "+O.checkout.count,"transport['checkout']['unique_payloads'] == "+C.checkout.count,"Current checkout transport rows"),
 ...(I.Root_dependency_guard_delta||[])]);
 return s;
}
