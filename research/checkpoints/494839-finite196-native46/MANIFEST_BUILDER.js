function buildNative46Manifest(input,H){
 const prior=JSON.parse(input.prior_manifest.raw),m=JSON.parse(input.prior_manifest.raw);
 const current=JSON.parse(input.current.raw),pool=JSON.parse(input.providers.raw),targets=JSON.parse(input.fixed_targets.raw).build_order;
 const authority=JSON.parse(input.authority_baseline.raw);
 const expected={copied_providers:225,copied_object_bytes:128749088,new_sources:9,source_bytes:86704,drivers:9,driver_bytes:17299,public_types:29,ordered_audits:29};
 if(current.count!==1177||current.excluded_source_ids.length!==1177||targets.length!==9||pool.providers.length!==225||pool.providers.reduce((n,p)=>n+p.object.bytes,0)!==128749088)throw Error("exact actual225/current1177/fixed nine");
 const ids=targets.map(t=>t.source.git_blob),excluded=new Set(current.excluded_source_ids);
 if(new Set(ids).size!==9||ids.some(x=>excluded.has(x)))throw Error("only fresh exact nine source IDs");
 if(targets.reduce((s,t)=>s+t.source.bytes,0)!==86704||targets.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)!==17299||targets.reduce((s,t)=>s+t.public_type_audit.public_type_count,0)!==29||targets.reduce((s,t)=>s+t.audits.length,0)!==29)throw Error("exact frozen byte/type totals");
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])m["historical_native44_"+suffix]=prior[field];
 for(const[k,v]of Object.entries(authority)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("historical baseline collision "+k);m.baseline[k]=v;}
 for(const[k,v]of Object.entries(input.physical_baseline)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("physical baseline collision "+k);m.baseline[k]=v;}
 m.schema="P196_FINITE196_NATIVE46_MANIFEST_V1";m.status="FROZEN_EXACT_NINE_FRESH_SOURCES_PENDING_ROOT_REVIEW_AND_NATIVE";
 m.checkpoint_root="research/checkpoints/494839-finite196-native46";m.workflow_path=".github/workflows/research-494839-finite196-native46-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.current_consumption={authority:input.current.pin,count:1177,excluded_source_ids:current.excluded_source_ids};
 m.build_order=targets;m.public_type_audits_by_module=Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit]));m.counts=expected;
 m.current_parent_qualification=input.supplier_qualification.pin;m.current_source_metadata_adjuncts=input.current_source_metadata_adjuncts;
 m.source_packet_checkpoint=input.source_packet_checkpoint;
 if(!m.source_checkpoints.some(c=>c.commit===input.source_packet_checkpoint.commit))m.source_checkpoints.push({commit:input.source_packet_checkpoint.commit,readback:input.source_packet_checkpoint.readback});
 m.authority_component={builder:input.authority_builder.pin,block:input.authority_block.pin,input_map:input.authority_input_map.pin,baseline:input.authority_baseline.pin,physical_checkpoint_block:input.physical_block.pin,fixed_selection_block:input.selection_block.pin,authority_rows:225,exclusions:1177};
 m.qualification="Exactly nine unconsumed source identities and 29 complete imported public types/audits under actual225/current1177. Copy only accepted objects with original qualification scopes. Preserve the complete original45 partition, its frozen44 proof manifest, the actual44 predicate evaluation and zero-entry route, the distinct45 activation consumer, and all earlier closed routes. FixedCaps and Lift are fresh measured repairs; Forward, CoreBoundary, ReturnedBoundary and GrowthCalendar retain their exact uninvoked source/driver identities; BoundedRight, InfiniteCore and InfiniteCalendar are reviewed unentered sources. Root alone owns fresh activation and original evidence.";
 m.validation_data_preflight={required:true,scope:"Complete exact Native46 validate_inputs function and every historical/current require predicate",engine:"CPython with complete pinned immutable offline document cache",required_cases:["Complete final Native46 validation"],before_native_activation:true,subject_compilation:false,provider_restore:false,Root_owned_execution_and_release:true,JavaScript_static_checks_are_not_Python_predicate_evaluation:true};
 return m;
}
