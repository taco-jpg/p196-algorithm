function buildNative48Manifest(input,H){
 const prior=JSON.parse(input.prior_manifest.raw),fixed=JSON.parse(input.fixed_targets.raw),baseline=JSON.parse(input.authority_baseline.raw),current=JSON.parse(input.current.raw);
 const m=JSON.parse(input.prior_manifest.raw);
 if(fixed.build_order.length!==9||current.count!==1189)throw Error("exact fixed nine/current1189");
 for(const [field,suffix] of [["current_parent_qualification","current_parent_qualification"],["current_source_metadata_adjuncts","source_metadata_adjuncts"],["authority_component","authority_component"],["qualification","qualification"],["validation_data_preflight","complete_validation_preflight"],["source_packet_checkpoint","source_packet_checkpoint"]])m["historical_native47_"+suffix]=prior[field];
 for(const[k,v]of Object.entries(baseline)){if(Object.prototype.hasOwnProperty.call(m.baseline,k)&&!H.equal(m.baseline[k],v))throw Error("retained baseline "+k);m.baseline[k]=v;}
 m.baseline.native47_adoption_checkpoint=input.source_packet_checkpoint.commit;
 m.baseline.native47_adoption_checkpoint_readback=input.source_packet_checkpoint.readback;
 m.schema="P196_FINITE196_NATIVE48_MANIFEST_V1";
 m.status="FROZEN_EXACT_NINE_FRESH_SOURCES_PENDING_ROOT_REVIEW_AND_NATIVE";
 m.checkpoint_root="research/checkpoints/494839-finite196-native48";
 m.workflow_path=".github/workflows/research-494839-finite196-native48-once.yml";
 m.activation_path=m.checkpoint_root+"/ACTIVATE.json";
 m.current_consumption={authority:input.current.pin,count:1189,excluded_source_ids:current.excluded_source_ids};
 m.build_order=fixed.build_order;
 m.public_type_audits_by_module=Object.fromEntries(m.build_order.map(t=>[t.module,t.public_type_audit]));
 m.counts=fixed.counts;
 m.source_checkpoints.push({commit:input.source_packet_checkpoint.commit,readback:input.source_packet_checkpoint.readback});
 m.qualification="Exactly nine unconsumed source identities, 18 complete imported public types and 16 ordered audits under actual233/current1189. FourColumn retains two complete Cell/cell support type examples. Copy only accepted objects with their complete original qualification scopes. Preserve the complete original47 partition, four source/full-type admissions, two consumed source rejections and four explicitly uninvoked children, plus every earlier closed route. ReturnedBoundary and ReturnBudget are fresh measured repairs with exact original driver identities. GrowthCalendar, InfiniteCalendar, SixClock and TwelveReturn retain their exact uninvoked source/driver identities. FourColumn, FourPhysical and FourClock retain their reviewed complete source/type/API/peer tuples and explicit effective-parent overlay. Root alone owns fresh activation and original evidence.";
 m.current_parent_qualification=input.supplier_qualification.pin;
 m.current_source_metadata_adjuncts=[input.supplier_qualification.pin,input.parent_interfaces.pin,input.parent_interface_peer.pin,input.target_bindings.pin,input.unentered_intake.pin];
 m.source_packet_checkpoint=input.source_packet_checkpoint;
 m.authority_component={builder:input.authority_builder.pin,block:input.authority_block.pin,input_map:input.authority_input_map.pin,baseline:input.authority_baseline.pin,physical_checkpoint_block:input.physical_block.pin,fixed_selection_block:input.selection_block.pin,authority_rows:233,exclusions:1189};
 m.validation_data_preflight={...prior.validation_data_preflight,scope:"Complete exact Native48 validate_inputs function and every historical/current require predicate",required_cases:["Complete final Native48 validation"]};
 return m;
}
