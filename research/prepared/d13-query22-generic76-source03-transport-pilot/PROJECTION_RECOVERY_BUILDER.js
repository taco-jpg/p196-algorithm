function deriveTransportProofProjection(d){
 const clone=x=>JSON.parse(JSON.stringify(x)),coreName="P196.N228LapRotation.Core",core=clone(d.descriptor.accepted_dependency_records[coreName]),ctx=clone(d.base);
 if(ctx.modules[coreName]||ctx.files[core.source]||ctx.files[core.object])throw Error("Core already in baseline");
 if(Object.keys(ctx.modules).length!==d.baseCount||Object.keys(ctx.files).length!==d.baseFiles||ctx.module_count!==d.baseCount||ctx.file_count!==d.baseFiles)throw Error("Exact baseline count mismatch");
 const oldStatus=ctx.status,oldRole=ctx.context_role;
 ctx.modules[coreName]=core;
 ctx.files[core.source]=clone(d.descriptor.closure.files[core.source]);
 ctx.files[core.object]=clone(d.descriptor.closure.files[core.object]);
 ctx.module_count=d.baseCount+1;ctx.file_count=d.baseFiles+2;
 ctx.status=d.role==="selected"?"ROOT_ACCEPTED_RECORDS_ONLY_FROZEN439_PROOF_INPUT_PROJECTION":"ROOT_ACCEPTED_RECORDS_ONLY_FROZEN436_CANONICAL_PROOF_INPUT_PROJECTION";
 ctx.context_role=d.role==="selected"?"PROOF_INPUT_SUBSET_FOR_TRANSPORT_RESTORATION_NOT_CURRENT_GLOBAL":"PROOF_INPUT_CANONICAL_SUBSET_REQUIRES_MATCHING_SELECTED439_NOT_CURRENT_GLOBAL";
 ctx.transport_source03_proof_input_projection={schema:"p196.transport-proof-input-projection-recovery.v1",status:"COPY_ONLY_AUTHOR_PROJECTION_PENDING_FOCUSED_METADATA_REVIEW",base:d.basePin,base_status:oldStatus,base_role:oldRole,base_modules:d.baseCount,base_files:d.baseFiles,added_modules:[coreName],added_files:[core.source,core.object],Core_root_admission:d.descriptor.current_global.root,Core_copy_group:d.descriptor.Core_copy_group_pin,admitted_core_source_object_preserved:true,current_global_authority:{selected_modules:447,canonical_modules:444,root_admission:"aacd5281e6f8dc58c7949154c7a979c4d5de7f60",selected:"70df2ebf746d63d010a442808766452020390c14",canonical:"8a8e735b561e05513402e1291525d715f03977ed",rollback:false},superseded_unpublished_projection:d.missingPin,absence_evidence:d.absence,new_target_source_excluded:true,old_module_file_records_literal:true,old_historical_fields_literal:true,compiler_calls:0,replay_calls:0,original_requests:0,decoder_calls:0,new_mathematical_acceptance:false};
 const raw=JSON.stringify(ctx,null,2)+"\n",pin={blob:d.git(raw),...d.hash(raw),path:d.missingPin.path};
 const delta={schema:"p196.transport-proof-input-exact-context-delta.v1",role:d.role,baseline:d.basePin,current:pin,...d.engine.make(d.base,ctx)};
 const forward=d.engine.apply(d.base,delta),inverse=d.engine.apply(ctx,delta,true);
 if(JSON.stringify(forward)!==JSON.stringify(ctx)||JSON.stringify(inverse)!==JSON.stringify(d.base))throw Error("Context whole forward/inverse mismatch");
 const preservedModules=Object.entries(d.base.modules).every(([k,v])=>JSON.stringify(v)===JSON.stringify(ctx.modules[k])),preservedFiles=Object.entries(d.base.files).every(([k,v])=>JSON.stringify(v)===JSON.stringify(ctx.files[k]));
 const excludedFields=new Set(["modules","files","module_count","file_count","status","context_role"]);
 const preservedOther=Object.keys(d.base).filter(k=>!excludedFields.has(k)).every(k=>JSON.stringify(d.base[k])===JSON.stringify(ctx[k]));
 if(!preservedModules||!preservedFiles||!preservedOther)throw Error("Literal baseline preservation failed");
 return{role:d.role,value:ctx,text:raw,pin,delta,checks:{status:"PASS",whole_forward:true,whole_inverse:true,preserved_modules:d.baseCount,preserved_files:d.baseFiles,preserved_other_fields:Object.keys(d.base).filter(k=>!excludedFields.has(k)).length,added_modules:1,added_files:2,module_count:ctx.module_count,file_count:ctx.file_count,source_target_absent:!ctx.modules["P196.UniformSixRelaxationProbe.Query22LapSeamTransport"],original_requests:0,proof_calls:0}};
}
