function checkNative41AuthorityRenderer(builder,block,d,H){
 const checks=[],ck=(name,ok)=>checks.push({name,ok:ok===true});
 ck("universal_json_string_renderer",builder.includes('J=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")"'));
 ck("no_raw_python_string_delimiters",!block.includes("r'''")&&!block.includes('r"""'));
 const re=/json\.loads\(("(?:[^"\\]|\\.)*")\)/g,literals=[];let m;
 while((m=re.exec(block))!==null){const encoded=JSON.parse(m[1]),value=JSON.parse(encoded);literals.push({offset:m.index,expression:m[0],value});ck("literal_roundtrip."+literals.length,H.equal(JSON.parse(JSON.stringify(value)),value));}
 ck("baseline_literal_exact",literals.length>0&&H.equal(literals[0].value,d.baseline));
 ck("has_structural_literals",literals.some(x=>Array.isArray(x.value))&&literals.some(x=>x.value&&typeof x.value==="object"&&!Array.isArray(x.value)));
 ck("has_string_boolean_number_literals",literals.some(x=>typeof x.value==="string")&&literals.some(x=>typeof x.value==="boolean")&&literals.some(x=>typeof x.value==="number"));
 ck("caller_prior_manifest40_exact",block.includes('require(prior_manifest40 == n41_prior_manifest40,'));
 ck("all38_document_roles_loaded",Object.keys(d.documents).length===38&&Object.entries(d.document_baseline_roles).every(([r,k])=>block.includes('m["baseline"]['+JSON.stringify(k)+']')));
 ck("final_provider_handoff",block.endsWith('    providers = providers41["providers"]\n'));
 ck("no_current_selection_bindings",!block.includes('m["build_order"]')&&!block.includes('m["current_consumption"]')&&!block.includes("CURRENT_CONSUMED_COUNT")&&!block.includes("EXPECTED_COUNTS"));
 ck("prior40_original_selection_only",block.includes('n41_prior_manifest40["build_order"]'));
 ck("new_binary_outer_exact",block.includes('set(providers41["binary_full_readback"]) == {"prior208","native40"}'));
 ck("uninvoked_original_index_not_enumerated",block.includes('[r["index"] for r in n41_original_batch["results"]] == [0,1,2,3,5,6]'));
 return {schema:"P196_NATIVE41_AUTHORITY_RENDERER_STATIC_CHECKS_V1",comparisons:checks.length,literal_expressions:literals.length,checks,findings:checks.filter(x=>!x.ok),scope:"Pure JavaScript literal decoding and generated-text checks only. This is not CPython parsing or the complete controller gate; Root owns those exact actual calls."};
}
