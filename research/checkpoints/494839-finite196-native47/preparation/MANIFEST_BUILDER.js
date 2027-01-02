function buildNative47Manifest(input,H){
 const prior=JSON.parse(input.prior_manifest.raw),m=JSON.parse(input.prior_manifest.raw);
 const current=JSON.parse(input.current.raw),pool=JSON.parse(input.providers.raw),targets=JSON.parse(input.fixed_targets.raw).build_order;
 const authority=JSON.parse(input.authority_baseline.raw);
 const expected={copied_providers:229,copied_object_bytes:132088400,new_sources:10,source_bytes:59115,drivers:10,driver_bytes:15167,public_types:24,ordered_audits:24};
 if(current.count!==1183||current.excluded_source_ids.length!==1183||targets.length!==10||pool.providers.length!==229||pool.providers.reduce((n,p)=>n+p.object.bytes,0)!==132088400)throw Error("exact actual229/current1183/fixed ten");
 const ids=targets.map(t=>t.source.git_blob),excluded=new Set(current.excluded_source_ids);
 if(new Set(ids).size!==10||ids.some(x=>excluded.has(x)))throw Error("only fresh exact ten source IDs");
 if(targets.reduce((s,t)=>s+t.source.bytes,0)!==59115||targets.reduce((s,t)=>s+t.public_type_audit.source.bytes,0)!==15167||targets.reduce((s,t)=>s+t.public_type_audit.public_type_count,0)!==24||targets.reduce((s,t)=>s+t.audits.length,0)!==24)throw Error("exact frozen byte/type totals");
 for(const[field,suffix]of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])m["historical_native46_"+suffix]=prior[field];
 for(const[k,v]of Object.entries(authority)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("historical baseline collision "+k);m.baseline[k]=v;}
 for(const[k,v]of Object.entries(input.physical_baseline)){if(k in m.baseline&&!H.equal(m.baseline[k],v))throw Error("physical baseline collision "+k);m.baseline[k]=v;}
 m.schema="P196_FINITE196_NATIVE47_MANIFEST_V1";m.status="FROZEN_EXACT_TEN_FRESH_SOURCES_PENDING_ROOT_REVIEW_AND_NATIVE";
 m.checkpoint_root="research/checkpoints/494839-finite196-native47";m.workflow_path=".github/workflows/research-494839-finite196-native47-once.yml";m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.current_consumption={authority:input.current.pin,count:1183,excluded_source_ids:current.excluded_source_ids};
 m.build_order=targets;m.public_type_audits_by_module=Object.fromEntries(targets.map(t=>[t.module,t.public_type_audit]));m.counts=expected;
 m.current_parent_qualification=input.supplier_qualification.pin;m.current_source_metadata_adjuncts=input.current_source_metadata_adjuncts;
 m.source_packet_checkpoint=input.source_packet_checkpoint;
 if(!m.source_checkpoints.some(c=>c.commit===input.source_packet_checkpoint.commit))m.source_checkpoints.push({commit:input.source_packet_checkpoint.commit,readback:input.source_packet_checkpoint.readback});
 m.authority_component={builder:input.authority_builder.pin,block:input.authority_block.pin,input_map:input.authority_input_map.pin,baseline:input.authority_baseline.pin,physical_checkpoint_block:input.physical_block.pin,fixed_selection_block:input.selection_block.pin,authority_rows:229,exclusions:1183};
 m.qualification="Exactly ten unconsumed source identities and 24 complete imported public types/audits under actual229/current1183. Copy only accepted objects with their complete original qualification scopes. Preserve the complete original46 partition, four source/full-type admissions, two consumed source rejections and three explicitly uninvoked children, plus every earlier closed route. CoreBoundary and InfiniteCore are fresh measured repairs; ReturnedBoundary, GrowthCalendar and InfiniteCalendar retain their exact uninvoked source/driver identities. ReturnBudget, ModEleven, SixClock, FiniteReturn and TwelveReturn are reviewed unentered sources. Root alone owns fresh activation and original evidence.";
 m.validation_data_preflight={required:true,scope:"Complete exact Native47 validate_inputs function and every historical/current require predicate",engine:"CPython with complete pinned immutable offline document cache",required_cases:["Complete final Native47 validation"],before_native_activation:true,subject_compilation:false,provider_restore:false,Root_owned_execution_and_release:true,JavaScript_static_checks_are_not_Python_predicate_evaluation:true};
 return m;
}
