function buildNative44Manifest(input,H){
 const prior=JSON.parse(input.prior_manifest.raw),m=JSON.parse(input.prior_manifest.raw);
 const current=JSON.parse(input.current.raw),targets=JSON.parse(input.fixed_targets.raw).build_order;
 const authority=JSON.parse(input.authority_baseline.raw);
 const expected={copied_providers:221,copied_object_bytes:127649712,new_sources:10,source_bytes:87839,drivers:10,driver_bytes:19981,public_types:33,ordered_audits:33};
 if(current.count!==1171||current.excluded_source_ids.length!==1171||targets.length!==10)throw Error("exact current221/1171/fixed ten");
 const ids=targets.map(t=>t.source.git_blob),excluded=new Set(current.excluded_source_ids);
 if(new Set(ids).size!==10||ids.some(x=>excluded.has(x)))throw Error("only fresh exact ten source IDs");
 if(targets.reduce((s,t)=>s+t.source.bytes,0)!==87839||targets.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)!==19981||targets.reduce((s,t)=>s+t.public_type_audit.public_type_count,0)!==33||targets.reduce((s,t)=>s+t.audits.length,0)!==33)throw Error("exact frozen byte/type totals");
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])m["historical_native43_"+suffix]=prior[field];
 for(const[k,v]of Object.entries(authority)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("historical baseline collision "+k);m.baseline[k]=v;}
 for(const[k,v]of Object.entries(input.physical_baseline)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("physical baseline collision "+k);m.baseline[k]=v;}
 m.schema="P196_FINITE196_NATIVE44_MANIFEST_V1";m.status="FROZEN_EXACT_TEN_FRESH_SOURCES_PENDING_ROOT_REVIEW_AND_NATIVE";
 m.checkpoint_root="research/checkpoints/494839-finite196-native44";m.workflow_path=".github/workflows/research-494839-finite196-native44-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.current_consumption={authority:input.current.pin,count:1171,excluded_source_ids:current.excluded_source_ids};
 m.build_order=targets;m.public_type_audits_by_module=Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit]));m.counts=expected;
 m.current_parent_qualification=input.supplier_qualification.pin;m.current_source_metadata_adjuncts=input.current_source_metadata_adjuncts;
 m.source_packet_checkpoint=input.source_packet_checkpoint;
 if(!m.source_checkpoints.some(c=>c.commit===input.source_packet_checkpoint.commit))m.source_checkpoints.push({commit:input.source_packet_checkpoint.commit,readback:input.source_packet_checkpoint.readback});
 m.authority_component={builder:input.authority_builder.pin,block:input.authority_block.pin,input_map:input.authority_input_map.pin,baseline:input.authority_baseline.pin,physical_checkpoint_block:input.physical_block.pin,fixed_selection_block:input.selection_block.pin,authority_rows:221,exclusions:1171};
 m.qualification="Exactly ten unconsumed source identities and 33 complete imported public types/audits under actual221/current1171. Copy only accepted objects with original qualification scopes. Preserve the complete original43 partition and all earlier closed routes. WordShift is the fresh measured source/driver successor; ReturnedCap remains the exact uninvoked source/driver. Lift changes only 14 audit arguments to fully qualified names. Two full-source API companions add only the complete existing source text. Root alone owns fresh activation and original evidence.";
 m.validation_data_preflight={required:true,scope:"Complete exact Native44 validate_inputs function and every historical/current require predicate",engine:"CPython with complete pinned immutable offline document cache",required_cases:["Complete final Native44 validation"],before_native_activation:true,subject_compilation:false,provider_restore:false,Root_owned_execution_and_release:true,JavaScript_static_checks_are_not_Python_predicate_evaluation:true};
 return m;
}
