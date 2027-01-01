// Pure JavaScript static reproduction. It performs no Python, Lean, network, binary, claim or ref action.
function reproduceFullCollisionSix(api,identityOf){
 const memo=new Map(),id=s=>{if(!memo.has(s))memo.set(s,identityOf(s));return memo.get(s);};
 const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
 const eq=(a,b)=>stable(a)===stable(b),rows=[];
 const check=(label,ok)=>{rows.push({label,passed:!!ok});if(!ok)throw Error(label);};
 const bank=new Map();
 for(const x of api.full_texts){check("full_text:"+x.identity.git_blob,eq(id(x.text),x.identity));check("unique_text:"+x.identity.git_blob,!bank.has(x.identity.git_blob));bank.set(x.identity.git_blob,x.text);}
 const get=r=>{const sha=api.text_refs[r];if(!bank.has(sha))throw Error("Missing full text "+r);return bank.get(sha);};
 const parse=r=>JSON.parse(get(r));
 for(const[r,sha]of Object.entries(api.text_refs))check("role:"+r,bank.has(sha));
 const hydrate=recipe=>Object.fromEntries(Object.entries(recipe).map(([k,v])=>[k,v.format==="inline"?v.value:v.format==="json"?JSON.parse(bank.get(v.git_blob)):bank.get(v.git_blob)]));
 const call=(role,name,args)=>Function(get(role)+";return "+name+";")()(...args);
 const four=call("inert_four_checker","checkWeightedFourCore",[hydrate(api.reproduction_inputs.four_core),id]);
 check("four_report_exact",eq(four,parse("inert_four_checks")));
 const six=call("core_checker","checkFullCollisionSixCore",[hydrate(api.reproduction_inputs.six_core),id]);
 check("six_report_exact",eq(six,parse("core_checks")));
 const helperAPI=parse("weighted_helper_api");
 const helper=call("weighted_helper_checker","auditWeightedOriginalJoin",[helperAPI.audit_input,{id}]);
 check("original_helper_report_exact",eq(helper,parse("weighted_helper_checks")));
 const transports=call("transport_checker","checkWeightedTransports",[hydrate(api.reproduction_inputs.transport),id]);
 check("transport_report_exact",eq(transports,parse("transport_checks")));
 const m=parse("manifest"),c=parse("catalog"),p=parse("providers"),t=parse("templates"),a=parse("activation_template");
 const render=Function(get("renderer")+";return "+api.scope.renderer_function+";")();
 const typed=call("typed_checker","checkFullCollisionTypedAuthority",[m,c,p,render,id]);
 check("typed_report_exact",eq(typed,parse("typed_checks")));
 const pin=role=>api.full_texts.find(x=>x.identity.git_blob===api.text_refs[role]).identity;
 const textRoles=["controller","manifest","catalog","providers","renderer","workflow","action","protocol","templates","activation_template","budget","graph","copy_context","source_reviews"];
 const allPins=Object.fromEntries(Object.keys(api.text_refs).map(k=>[k,pin(k)]));
 const q={manifest:m,catalog:c,providers:p,literal_four_providers:hydrate(api.reproduction_inputs.four_core).providers,
 base_manifest:parse("executed_manifest"),templates:t,activation:a,scope:api.scope,pins:allPins,budget:parse("budget"),graph:parse("graph"),core_report:six,
 texts:Object.fromEntries(textRoles.map(k=>[k,get(k)]))};
 const meta=call("metadata_checker","checkFullCollisionEnvelope",[q,id]);
 check("metadata_report_exact",eq(meta,parse("metadata_checks")));
 const envelope=parse("envelope_delta"),before=parse("executed_manifest"),after=JSON.parse(JSON.stringify(before));
 for(const change of envelope.manifest.changes){
  check("manifest_before:"+change.key,Object.hasOwn(after,change.key)===change.before_exists&&(!change.before_exists||eq(after[change.key],change.before)));
  if(change.after_exists)after[change.key]=change.after;else delete after[change.key];
 }
 const ordered=Object.fromEntries(envelope.manifest.after_key_order.map(k=>[k,after[k]]));
 check("manifest_forward",eq(ordered,m)&&eq(id(JSON.stringify(ordered,null,2)+"\n"),envelope.manifest.selected));
 for(const change of envelope.manifest.changes.slice().reverse()){if(change.before_exists)after[change.key]=change.before;else delete after[change.key];}
 const original=Object.fromEntries(envelope.manifest.before_key_order.map(k=>[k,after[k]]));
 check("manifest_inverse",eq(original,before)&&eq(id(JSON.stringify(original,null,2)+"\n"),envelope.manifest.base));
 for(const f of envelope.files){check("envelope_before:"+f.role,eq(id(f.before),f.base));check("envelope_after:"+f.role,eq(id(f.after),f.selected)&&f.after===get(f.role));}
 const agg=parse("aggregate_delta");
 check("aggregate_steps",agg.steps.length===2&&agg.total_ordered_spans===28&&eq(agg.steps[0],parse("inert_four_delta"))&&eq(agg.steps[1],parse("scope_delta")));
 check("aggregate_identities",eq(agg.base,pin("executed_controller"))&&eq(agg.intermediate,pin("inert_four_controller"))&&eq(agg.selected,pin("controller")));
 const total=four.comparisons+six.comparisons+helper.count+transports.comparisons+meta.comparisons+typed.negative.length;
 return{schema:"ORIGINAL196_CURRENT15_SIX_COMPLETE_STATIC_REPRODUCTION_V1",status:"ALL_REPRODUCED",
 full_text_count:bank.size,full_text_bytes:api.full_texts.reduce((n,x)=>n+x.identity.bytes,0),
 checks:{inert_four_author:four.comparisons,six_author:six.comparisons,original_native_helper_author:helper.count,transport_author:transports.comparisons,typed_renderer_negative_fixtures:typed.negative.length,final_metadata:meta.comparisons},
 total_reproduced_comparisons_and_typed_fixtures:total,
 negative_fixtures:{original_native_helper:helper.semantic_negative_cases,transport:transports.negative_fixtures,typed_renderer:typed.negative.length},
 envelope_and_fulltext_checks:rows.length,all_envelope_and_fulltext_checks:rows,
 source_count:6,copied_provider_count:15,ordered_public_audits:25,selected_dependency_edges:5,
 qualification:"Reproduction of authored static checks, including B581's bounded helper. This is not an independently owned assembled CONTROL review or a native result. Historical canonical12 report remains preserved without upgrading its qualifiers.",
 python_executed:false,native_processes:0,source_claims:0,accepted_rebuilds:0,binary_payloads_acquired:0,endpoint_calls:0,ref_mutations:0};
}
