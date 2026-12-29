"use strict";
function buildCase(refs,cfg,serde,H){
 const J=id=>JSON.parse(refs[id].text),res=J("result"),scope=J("actual-frozen-scope"),union=J("runtime/PROVIDER_UNION141.json"),base=J("baseline/CASE.json");
 const verified=res.verified_accepted_modules;
 if(res.transcript_valid!==true||res.checks_failed!==0||!Array.isArray(verified)||
   verified.length!==cfg.provider_count||new Set(verified).size!==verified.length||
   JSON.stringify(verified)!==JSON.stringify(res.accepted.map(x=>x.module))||
   res.accepted_endpoint_count!==cfg.endpoint_count)throw Error("exact verified accepted authority");
 const allStages=serde.stageRecords(refs.result.text),selectedRecords=allStages.records.filter(x=>verified.includes(x.record.module));
 const ser={records:selectedRecords,number_count:selectedRecords.reduce((n,x)=>n+x.numbers.length,0)},pair=o=>({bytes:o.bytes,sha256:o.sha256});
 if(ser.records.length!==cfg.stage_count||ser.records.some(x=>x.record.status!=="PASS"))throw Error("selected eighteen PASS receipts");
 const canon=o=>JSON.stringify(Object.fromEntries(Object.entries(o).sort(([a],[b])=>a.localeCompare(b))));
 if(union.providers.length!==cfg.context_count)throw Error("current union count");
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 if(canon(Object.fromEntries(union.providers.map(p=>[p.module,pair(p.object)])))!==canon(res.complete_expected_old_objects))throw Error("141 old objects mismatch");
 const selectedTargets=scope.targets.map((t,i)=>({t,i})).filter(({t})=>verified.includes(t.module));
 if(selectedTargets.length!==cfg.provider_count||res.accepted.length!==cfg.provider_count)throw Error("exact accepted target count");
 const providers=selectedTargets.map(({t,i})=>{
  const ar=res.accepted.find(x=>x.module===t.module),stageRows=ser.records.filter(x=>x.record.module===t.module);
  if(!ar||stageRows.length!==3)throw Error("accepted partition");
  const source=refs["target"+(i+1)+"/source"],audit=refs["target"+(i+1)+"/audit"];
  if(ar.source_bytes!==source.pin.bytes||ar.source_sha256!==source.pin.sha256)throw Error("accepted source pin");
  const deps={};for(const mod of t.imports){if(!available[mod])throw Error("unavailable accepted dep "+mod);deps[mod]=available[mod];}
  const n=String(i+1).padStart(2,"0"),full=res.full_type_inventory.modules.find(x=>x.module===t.module);
  const p={acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",accepted_key:null,accepted_record:ar,audit:audit.pin,audit_authority:{commit:t.audit_origin_commit,path:t.audit_origin_path,...audit.pin},direct_dependency_pins:deps,endpoints:ar.endpoints,full_type:full,imports:t.imports,member_paths:{accepted_record:"accepted-modules/"+t.module+".json",audit:"original-target-inputs/"+t.module+"/audit.lean.txt",audit_receipt:"stages/"+n+"-audit.json",compile_receipt:"stages/"+n+"-compile.json",object:"actual-target-files/"+t.module.replaceAll(".","/")+".olean",replay_receipt:"stages/"+n+"-replay.json",source:"actual-target-files/"+t.module.replaceAll(".","/")+".lean"},module:t.module,object:ar.object,original_target_index:i+1,saved_stage_records:stageRows.map(x=>x.record),source:source.pin,source_authority:{commit:t.source_origin_commit,path:t.source_origin_path,...source.pin}};
  for(const st of stageRows){const exp=Object.fromEntries(Object.entries(deps).map(([k,v])=>[k,v.object]));if(canon(st.record.direct_dependency_bindings)!==canon(exp))throw Error("original object-only dependencies "+st.name);}
  available[t.module]={source:pair(source.pin),object:ar.object};return p;
 });
 const acceptedSerials=res.accepted.map(x=>({module:x.module,serialized:serde.pyDump(x)}));
 const known=providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes,0)+ser.records.reduce((n,x)=>n+H(x.serialized).bytes,0)+acceptedSerials.reduce((n,x)=>n+H(x.serialized).bytes,0);
 const accounting={authority:{...refs["PARSER_INTAKE.json"].origin,...refs["PARSER_INTAKE.json"].pin},external_owner:"Root95",original_acquisitions:1,wrapper_entries:1,generic_validator_entries:1,rejected_before_generic:0,correction_kind:"One saved original and one actual successful transcript-verifier invocation, completed by Root before this receiver preparation.",qualification:"Native original and transcript-parser latches are CLOSED_SPENT1. Current receiver author consumes only saved ordinary metadata and performs no original, parser, archive or native invocation."};
 const c={...JSON.parse(JSON.stringify(base)),case_id:"run-"+cfg.run_id,dependency_context_sha256:res.accepted[0].dependency_context_sha256,expected_old_objects:res.complete_expected_old_objects,full_cohort_acceptance_present:res.full_cohort_native_acceptance,
 limits:{...base.limits,max_object_bytes:Math.max(...providers.map(x=>x.object.bytes)),max_selected_total_bytes:known+3*base.limits.max_metadata_bytes,max_tar_gzip_bytes:cfg.inner_bytes,max_zip_bytes:cfg.outer_bytes,max_zip_uncompressed_bytes:cfg.inner_bytes},
 original:{artifact_id:cfg.artifact_id,artifact_name:"serotine95-affine-nine-consumers-bundle-"+cfg.run_id+"-1",head:cfg.head,job_id:cfg.job_id,run_attempt:1,run_id:cfg.run_id,tar_bytes:cfg.inner_bytes,tar_member:res.original_inner_bundle.member,tar_sha256:cfg.inner_sha256,zip_bytes:cfg.outer_bytes,zip_sha256:cfg.outer_sha256},
 original_accepted_records:res.accepted,original_conclusion:res.original_job_conclusion,original_old_module_count:cfg.context_count,original_parser_entry_accounting:accounting,original_partition:res.partition,original_scope:scope,original_scope_pin:refs["actual-frozen-scope"].pin,original_source_packet_commit:cfg.native_source,original_terminal_latch:"CLOSED_SPENT1",output_prefix:cfg.output_prefix+"/run-"+cfg.run_id,providers,purpose:"Receive exactly the first six accepted selected-history modules, eleven complete endpoints and eighteen original PASS receipts; preserve the actual141 dependency objects without native rebuild or replay. Global reusable144 is separate; Root appends received6 to150 only after custody admission.",saved_parser_latch:"CLOSED_SPENT1",selected_member_count:cfg.member_count,
 archive_latch:{evidence:"Actual saved eight-module result630dd2f1 records six accepted modules, eleven endpoints and eighteen PASS receipts. Seventh target failed and eighth was unattempted. Original1/parser1 CLOSED; current bundle18114422655 remains UNREQUESTED0. Prior R202 receiver and archive are CLOSED_SPENT1 separately.",maximum_requests:1,owner:"Root95",requests:0,state:"UNREQUESTED0"}};
 const caseNumbers=[];providers.forEach((p,pi)=>{const rs=ser.records.filter(x=>x.record.module===p.module);rs.forEach((st,si)=>st.numbers.forEach(x=>caseNumbers.push({path:["providers",pi,"saved_stage_records",si,...x.path],token:x.token})));});
 return{case:c,caseText:serde.pyDump(c,caseNumbers),caseNumbers,acceptedSerials,accounting,stages:ser,caps:{exact_zip:cfg.outer_bytes,exact_tar_gzip:cfg.inner_bytes,max_object:c.limits.max_object_bytes,known_selected_bytes:known,shared_metadata_count:3,shared_metadata_each:base.limits.max_metadata_bytes,conservative_selected_total_bound:c.limits.max_selected_total_bytes,existing_total_tar_uncompressed_cap:base.limits.max_total_uncompressed_bytes}};
}
module.exports={buildCase};
