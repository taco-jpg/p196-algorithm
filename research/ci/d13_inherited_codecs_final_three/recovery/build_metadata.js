async function prepareCodecsThreeMetadata(){
 const P=eval("("+load("p196_put_raw_helper")+")"),H=eval("("+load("p196_hash_utf8_function")+")");
 const old=load("binary03_source_pins"),rt=load("codecs_three_baseline_runtime"),ctx=load("binary03_context548"),base=load("binary03_actual_context547"),group=load("binary03_copy_group");
 const pkg="research/ci/d13_inherited_codecs_final_three",branch="research/d13-inherited-codecs-final-three-ci",lane="remaining",parent="9530dfc4e975561e5660079cf377025576cd8d2f",parentTree="306f36b42945ab19be18e15e2a0eafe1aa844c15";
 const artifacts={},checks=[],clone=x=>JSON.parse(JSON.stringify(x)); const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 const row=(path,id,role)=>({path,...id,mode:"100644",...(role?{role}:{})});
 function add(name,id,role){return artifacts[name]=row(pkg+"/"+name,id,role);}
 async function put(name,key,obj,role){await P(key,typeof obj==="string"?obj:JSON.stringify(obj,null,2)+"\n");return add(name,load(key+"_identity"),role);}
 const ctxPin=add("CONTEXT548.json",load("binary03_context548_identity"),"actual_accepted548_copy_only");
 const groupPin=add("accepted/binary/ORIGINAL_GROUP.json",load("binary03_copy_group_identity"),"unchanged_original_binary_partial_group");
 const fullPin=add("accepted/binary/FULL_INTAKE.json",load("binary03_full_intake_identity"),"original_partial_intake");
 const bytePin=add("accepted/binary/BYTE_RECEIPT.json",load("binary03_byte_receipt_identity"),"original_sole_byte_custody");
 const entryPin=add("accepted/binary/ACCEPTED_ENTRY.json",load("binary03_accepted_entry_identity"),"actual_binary_source03_pair");
 add("accepted/binary/INTAKE_HANDOFF.json",load("binary03_complete_publication").handoff,"original_partial_handoff");
 add("restore_accepted548.py",load("codecs_three_wrapper_identity"),"copy_only_actual548_wrapper");
 add("WRAPPER_DELTA.json",load("codecs_three_wrapper_delta_identity"),"exact_wrapper_forward_inverse");
 const targetOrder=old.target_order.slice(1),targets={};
 ck("original_four_target_order",old.target_order.length===4);
 ck("original_accepted_binary_only",JSON.stringify(group.modules)===JSON.stringify(old.target_order.slice(0,1)));
 ck("actual548_modules",Object.keys(ctx.modules).length===548);ck("actual548_files",Object.keys(ctx.files).length===1276);
 for(const [n,r] of Object.entries(base.modules))ck("preserved_module:"+n,JSON.stringify(ctx.modules[n])===JSON.stringify(r));
 for(const [n,r] of Object.entries(base.files))ck("preserved_file:"+n,JSON.stringify(ctx.files[n])===JSON.stringify(r));
 ck("same_runtime",JSON.stringify(ctx.runtime)===JSON.stringify(base.runtime));
 const components=[];
 for(let i=0;i<targetOrder.length;i++){
  const m=targetOrder[i],short=m.split(".").at(-1),t=clone(old.targets[m]);
  t.public_source_path=pkg+"/"+t.source;
  const sid=i===0?load("ninth03_source_identity"):{blob:t.source_blob,sha256:t.source_sha256,bytes:t.source_bytes};
  Object.assign(t,{source_blob:sid.blob,source_sha256:sid.sha256,source_bytes:sid.bytes});
  targets[m]=t;
  const src=add(t.source,sid,"frozen_new_source");
  const audit=add("audits/"+short+".txt",rt.artifacts["audits/"+short+".txt"],"unchanged_audit_selectors");
  audit.path=pkg+"/audits/"+short+".txt";
  const peer=i===0?add("source_peers/ninth_source03.json",load("ninth03_root_peer_identity"),"root_source_peer14"):add("source_peers/"+(i===1?"triple":"high")+".json",load("codecs_three_triplehigh_peer_identity"),"independent_source_peer");
  components.push({module:m,source:src,audit,source_peer:peer,imports:t.imports,endpoints:t.endpoints});
  ck("target_unaccepted:"+m,!ctx.modules[m]);
  ck("unchanged_public_endpoint_count:"+m,t.endpoints.length===(i===0?4:6));
 }
 const expectedFiles=clone(ctx.files);
 for(const m of targetOrder){const t=targets[m];ck("fresh_target_source:"+m,!expectedFiles[t.source]);expectedFiles[t.source]={sha256:t.source_sha256,bytes:t.source_bytes};}
 ck("input_files1279",Object.keys(expectedFiles).length===1279);
 const reached=new Set(),active=new Set();
 function visit(n){if(!n.startsWith("P196."))return;if(targets[n]){for(const dep of targets[n].imports)visit(dep);return;}if(reached.has(n))return;ck("accepted_dependency:"+n,!!ctx.modules[n]);ck("acyclic_dependency:"+n,!active.has(n));active.add(n);for(const dep of ctx.modules[n].imports)visit(dep);active.delete(n);reached.add(n);}
 for(const m of targetOrder)visit(m);
 const reachable=[...reached].sort(),closure={schema:"p196-codecs-final-three-accepted-closure.v1",accepted_context:ctxPin,target_order:targetOrder,module_count:reachable.length,modules:Object.fromEntries(reachable.map(m=>[m,ctx.modules[m]])),actual_imports_only:true};
 const closurePin=await put("ACCEPTED_CLOSURE.json","codecs_three_closure",closure,"new_source_import_closure");
 const oldCaller={path:rt.package+"/source_pins_remaining.json",blob:rt.artifacts["source_pins_remaining.json"].blob,sha256:rt.artifacts["source_pins_remaining.json"].sha256,bytes:rt.artifacts["source_pins_remaining.json"].bytes};
 const oldHelper=clone(old.restoration_helper),oldContext=clone(old.accepted_context);
 const copyPlan={schema:"p196-codecs-final-three-copy548-plan.v1",status:"COPY_ONLY_ORIGINAL_ACCEPTED548",accepted_context:ctxPin,base_context:oldContext,base547_caller:oldCaller,base547_helper:oldHelper,added_order:group.modules,original_target_order:old.target_order,groups:[{group_pin:groupPin,original_group_pin:groupPin,group:clone(group)}],cohorts:{[lane]:{target_order:targetOrder,audit_count:16}},current_output_prefix:"d13-inherited-codecs-final-three-",scope:"Copy exact original547 and the actually accepted Binary SOURCE03 pair; replace only the three unaccepted source slots. Compile repaired Ninth SOURCE03 followed by unchanged TripleZero and HighTail.",original_new_objects_reintaken:0,old_proof_calls:0,original_receipts_rewritten:false};
 const planPin=await put("COPY_PLAN.json","codecs_three_copy_plan",copyPlan,"copy_only_plan");
 const adoption={schema:"p196-codecs-final-three-binary-adoption.v1",status:"ACTUAL_BINARY_SOURCE03_ACCEPTED_COPY_ONLY",run_id:51890166510,job_id:160429482316,source_commit:group.original_source_commit,receipt_commit:group.original_receipt_commit,original_master_status:"failed",accepted_modules:group.modules,failed_module:targetOrder[0],unstarted_modules:targetOrder.slice(1),context:ctxPin,group:groupPin,full_intake:fullPin,byte_receipt:bytePin,entry:entryPin,old547_module_records_exact:true,old1274_input_records_exact:true,original_new_object_decodes:1,new_preparation_object_decodes:0,no_whole_run_acceptance:true};
 const adoptionPin=await put("GROUP_ADOPTION.json","codecs_three_adoption",adoption,"actual_binary_only_adoption");
 const manifest={schema:"p196-inherited-codecs-final-three-source-manifest.v1",status:"SOURCE_API_PEER_PASS_NATIVE_PENDING",components,target_order:targetOrder,targets:3,audits:16,accepted_binary:entryPin,accepted_context:ctxPin,original_failed_master:fullPin,ninth_source03:{source:components[0].source,exact_delta:add("source_history/NINTH_SOURCE03_DELTA.json",load("ninth03_delta_identity"),"single_proof_region_delta"),peer:components[0].source_peer,original_source:add("source_history/FiniteInheritedNinthMaskCodec_SOURCE02.lean",rt.artifacts["sources/P196/UniformSixRelaxationProbe/FiniteInheritedNinthMaskCodec.lean"],"original_failed_source_preserved")},unchanged_triple_high:true};
 manifest.ninth_source03.original_source.path=pkg+"/source_history/FiniteInheritedNinthMaskCodec_SOURCE02.lean";
 const manifestPin=await put("SOURCE_MANIFEST.json","codecs_three_source_manifest",manifest,"frozen_three_source_manifest");
 const staging={schema:"p196-codecs-final-three-staging.v1",status:"PREPARED_NOT_INVOKED",original_target_order:old.target_order,accepted_prefix:group.modules,current_target_order:targetOrder,delegate:oldHelper,delegate_caller:oldCaller,current_helper:artifacts["restore_accepted548.py"],unchanged_original_validator:load("codecs_three_wrapper_result").validator,source_replacement_only:targetOrder.map(m=>({module:m,before:old.targets[m],after:targets[m]})),accepted_module_count:548,accepted_file_count:1276,total_input_files:1279,current_output:"/home/runner/work/_temp/d13-inherited-codecs-final-three-"+lane,original_output:group.original_output,helper_calls:0,proof_calls:0,object_intakes:0};
 ck("output_distinct",staging.current_output!==staging.original_output);
 await put("STAGING_SCOPE.json","codecs_three_staging",staging,"three_unaccepted_source_slot_scope");
 await P("codecs_three_metadata_checks",JSON.stringify({status:"PASS",checks,checks_count:checks.length},null,2)+"\n");
 const result={package:pkg,branch,lane,parent_receipt:parent,parent_tree:parentTree,target_order:targetOrder,targets,expected_files:expectedFiles,reachable,artifacts,counts:{accepted_modules:548,accepted_files:1276,input_files:1279,reachable_accepted:reachable.length,targets:3,audits:16,old_public_pins:Object.keys(old.public_files).length},base_context:oldContext,base_caller:oldCaller,base_helper:oldHelper,checks:load("codecs_three_metadata_checks_identity")};
 store("codecs_three_metadata",result);return {package:pkg,counts:result.counts,artifacts:Object.fromEntries(Object.entries(artifacts).map(([k,v])=>[k,{blob:v.blob,sha256:v.sha256,bytes:v.bytes}])),checks:checks.length};
}
