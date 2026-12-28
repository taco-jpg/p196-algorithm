function finishPackingProtocol(drafts, state, cfg, full, H) {
 if(!full.accepted)throw Error("Actual Parity FULL required");
 const cp=x=>JSON.parse(JSON.stringify(x)),files={...state.files},put=(p,data)=>{const raw=JSON.stringify(data,null,2)+"\n";files[p]={raw,pin:H.pinText(raw),data};};
 const role=cp(drafts["owned_decoder/role_projection.json"].data);
 put("owned_decoder/role_projection.json",role);
 const binding=cp(drafts["owned_decoder/binding_contract.json"].data);
 binding.status="FROZEN_CURRENT_SOURCE_DECODER_BINDING_INDEPENDENT_REVIEW_PENDING";
 binding.scope.accepted_dependencies=14;binding.scope.required_dependencies=14;binding.scope.prospective_target_closure=15;binding.scope.pending_FULL_dependencies=0;
 binding.scope.dependency_binding_status="BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS";
 binding.source_API_binding_status="BOUND_EXACT_PUBLISHED_PACKING_SOURCE_API_AND_PARITY_FULL";
 binding.current_dependency_guard_sha256=files["require_actual_dependencies.py"].pin.sha256;
 binding.current_role_projection={path:"owned_decoder/role_projection.json",...files["owned_decoder/role_projection.json"].pin};
 binding.accepted_parity_FULL={commit:full.commit,...full.pin};
 put("owned_decoder/binding_contract.json",binding);
 const intake=cp(drafts["original_intake_contract.json"].data);
 intake.source_API_binding_status="BOUND_EXACT_PUBLISHED_PACKING_SOURCE_API_AND_PARITY_FULL";
 intake.accepted_parity_FULL={commit:full.commit,...full.pin};
 intake.fixed_role_projection={path:"owned_decoder/role_projection.json",...files["owned_decoder/role_projection.json"].pin};
 put("original_intake_contract.json",intake);
 const stdout=cp(drafts["stdout_export_contract.json"].data);
 stdout.source={module:cfg.module,...cfg.source};stdout.endpoint_count=10;stdout.endpoints=cfg.endpoints;
 stdout.source_stages.endpoint_count=10;
 stdout.current_genuine_FULL_dependencies=state.inputs.inventory.modules.map(r=>({module:r.module,source_sha256:r.source_sha256,object_sha256:r.object_sha256}));
 stdout.dependency_binding_status="BOUND_EXACT_ACCEPTED_CORE_AND_PARITY_FULL_INPUTS";
 stdout.accepted_parity_FULL={commit:full.commit,...full.pin};
 put("stdout_export_contract.json",stdout);
 return files;
}