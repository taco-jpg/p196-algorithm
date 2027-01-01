return function(H,T,constructorRaw,roles,bindingRaw){
const memo=new Map(),HP={...H,pin:raw=>{if(!memo.has(raw))memo.set(raw,H.pin(raw));return memo.get(raw);}};
const make=new Function(constructorRaw)(),clone=x=>JSON.parse(JSON.stringify(x)),enc=x=>JSON.stringify(x,null,2)+"\n",base=JSON.parse(bindingRaw),cases=[];
const whole=(r,value)=>{r.complete_utf8=enc(value);r.identity=HP.pin(r.complete_utf8);};
function run(name,mut,expected){
 const b=clone(base);mut(b);
 let result,error;
 try{result=JSON.parse(make(HP,T,roles,enc(b),"check"));}catch(e){error=String(e.message||e);}
 if(expected===null){if(error)throw Error(name+": "+error);if(result.tracked_paths!==124129||result.total_extensions!==35||result.operative_files!==72||result.old_maintenance_commands_literal!==39||result.production_activation!==null||result.future_path_allowance!==0)throw Error(name+": positive boundary");cases.push({name,status:"PASS_QUALIFIED_JS_CONSTRUCTOR_MODEL",conditions:result.conditions,target:result.target,tracked_paths:result.tracked_paths});}
 else {if(error!==expected)throw Error(name+": expected "+expected+" observed "+error);cases.push({name,status:"PASS_EXPECTED_REFUSAL",error});}
}
function tail(b,fn){const r=b.tail_extensions[1].record,v=JSON.parse(r.complete_utf8);fn(v);whole(r,v);}
run("01_actual_complete_adopted_target",()=>{},null);
run("02_identity_object_key_order_is_structural",b=>{for(const x of b.source_directory_providers)x.record.identity={git_blob:x.record.identity.git_blob,bytes:x.record.identity.bytes,sha256:x.record.identity.sha256};},null);
run("03_extra_capacity_allowance_field_refused",b=>{b.future_allowance=1;},"EXACT_PHYSICAL_BINDING_FIELDS");
run("04_format_authority_must_remain_null",b=>{b.formatting_authority={selected:true};},"NO_INVENTED_RUNTIME_OR_CONFIGURATION_AUTHORITY");
run("05_unreviewed_origin_successor_refused",b=>{b.origin_successor={request_count:75};},"SEPARATE_ORIGIN_SUCCESSOR_NOT_SILENTLY_SELECTED");
run("06_complete_provider_domain_required",b=>{b.source_directory_providers.pop();},"EXACT_BOUNDED_CURRENT_SOURCE_DIRECTORY_DOMAIN");
run("07_duplicate_provider_refused",b=>{b.source_directory_providers[1]=clone(b.source_directory_providers[0]);},"EXACT_UNIQUE_CURRENT_SOURCE_PROVIDER");
run("08_native_provider_tree_reconstruction_required",b=>{const r=b.source_directory_providers.find(x=>x.prefix==="tools").record,v=JSON.parse(r.complete_utf8);v.tree[0].sha="0".repeat(40);whole(r,v);},"COMPLETE_NATIVE_CURRENT_SOURCE_DIRECTORY_tools");
run("09_omitted_new_helper_and_data_domain_refused",b=>{b.source_updates=b.source_updates.filter(x=>x.before!==null);b.required_new_source_paths=[];},"EVERY_NEW_TOP_LEVEL_TOOL_OR_DATA_SOURCE_INCLUDED");
run("10_changed_selected_source_cannot_retain_old_pin",b=>{b.source_updates=b.source_updates.filter(x=>x.path!=="tools/audit_fixed177_manifests.py");},"EVERY_SELECTED_SOURCE_CURRENT_tools/audit_fixed177_manifests.py");
run("11_source_update_extra_field_refused",b=>{b.source_updates[0].authority=true;},"SOURCE_UPDATE_FIELDS");
run("12_source_after_whole_bytes_required",b=>{b.source_updates[0].complete_after_utf8+="\n";},"SOURCE_AFTER_WHOLE");
run("13_source_after_boolean_bytes_refused",b=>{b.source_updates[0].after.bytes=true;},"SOURCE_AFTER_PIN");
run("14_final_actual_parent_required",b=>{const r=b.final_commit,v=JSON.parse(r.complete_utf8);v.parents[0].sha="0".repeat(40);whole(r,v);},"ACTUAL_LAST_STAGE_PARENT");
run("15_final_root_native_hash_required",b=>{const r=b.final_root,v=JSON.parse(r.complete_utf8);v.tree[0].sha="0".repeat(40);whole(r,v);},"ACTUAL_NATIVE_FINAL_COMMIT_ROOT");
run("16_exact_tail_source_chain_required",b=>tail(b,v=>{v.source.commit="0".repeat(40);}),"EXACT_LINEAR_NONEMPTY_STAGE_5");
run("17_tuple_semantic_extra_field_refused",b=>tail(b,v=>{v.operations[0].after.sha256="0".repeat(64);}),"AFTER_5_0");
run("18_tuple_boolean_size_refused",b=>tail(b,v=>{v.operations[0].after.bytes=true;}),"AFTER_5_0");
run("19_semantic_identity_modification_refused",b=>tail(b,v=>{v.operations[0].after=clone(v.operations[0].before);}),"EFFECTIVE_MODIFICATION_5_0");
run("20_raw_map_overwrite_refused",b=>tail(b,v=>{v.operations[0].path="docs/history/physical_migration.json";}),"UNIQUE_NONSELFMAP_PATH_5_0");
run("21_unadopted_final_path_count_refused",b=>{
 const r=b.final_adoption,a=JSON.parse(r.complete_utf8);a.after.files++;whole(r,a);
 b.tail_extensions[1].adoption=clone(r);tail(b,v=>{v.physical_adoption=clone(r.identity);});
},"EXACT_ADOPTED_TARGET_COUNT_NO_ALLOWANCE");
run("22_new_source_claim_must_match_actual_transition",b=>tail(b,v=>{v.operations[1].after.git_blob="0".repeat(40);}),"SOURCE_UPDATE_MATCHES_ACTUAL_OPERATION");
return enc({schema:"p196.final-row-format-preparation.physical-constructor-models.v1",status:"PASS_SOURCE_AND_QUALIFIED_JS_ONLY",constructor:HP.pin(constructorRaw),fixed_roles:Object.fromEntries(Object.entries(roles).map(([k,v])=>[k,HP.pin(v)])),binding:HP.pin(bindingRaw),case_count:cases.length,cases,actual_Python:null,current_map_fit:null,origin75_selection:null,Root_formatting_authority:null,production_activation:null,native_acceptance:false,ref_updates:0});
};