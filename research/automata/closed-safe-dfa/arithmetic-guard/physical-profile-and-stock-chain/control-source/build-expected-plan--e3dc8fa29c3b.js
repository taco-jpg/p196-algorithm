function buildGuard25ObserverPlan(input,H){
 const M=JSON.parse(input.manifest),P=JSON.parse(input.parent_plan),clone=x=>JSON.parse(JSON.stringify(x)),dig=x=>{const p=H.textPin(H.canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 const valid=p=>p&&/^[0-9a-f]{40}$/.test(p.git_blob)&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256);
 for(const k of ["controller","authority","workflow"])if(!valid(input.frozen[k]))throw Error("Exact frozen current pin required "+k);
 for(const k of ["prior_descriptor","restoration_helper","guard23_snapshot","limits","runtime","global_qualification_policy"])if(!H.equal(P[k],M[k]))throw Error("Literal saved38/runtime binding changed "+k);
 if(!H.equal(P.prior_carrier_catalog,M.saved_carrier_catalog)||P.providers.length!==38||M.counts.saved_git_objects!==38||M.counts.new_external_archive_acquisitions!==0)throw Error("Saved38 scope");
 const beforeProviders=H.canonical(P.providers),beforeScope=H.canonical(P.prior_scope);
 P.schema="P196_GUARD25_IMMUTABLE_RESULT_OBSERVER_PLAN_V1";P.status="EXPECTED_CONTRACT_ONLY_NOT_ACTUAL_EVIDENCE";
 P.task=M.task;P.checkpoint_root=M.checkpoint_root;P.workflow_path=M.workflow_path;P.activation_path=M.activation_path;
 P.frozen=clone(input.frozen);P.manifest=H.textPin(input.manifest);P.selection=H.textPin(input.selection);P.interface=H.textPin(input.interface);
 P.parent_observer=input.parent_observer_pin;P.parent_plan=H.textPin(input.parent_plan);P.counts=clone(M.counts);
 P.guard24_consumption_snapshot=clone(M.guard24_consumption_snapshot);
 P.targets=M.build_order.map(t=>({index:t.index,module:t.module,source:t.source,source_path:"source_"+t.index+"/SOURCE.lean.txt",relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,whole_target_digest:dig(t),driver:t.public_type_audit,source_object_path:"source_"+t.index+"/"+t.module.split(".").at(-1)+".olean",type_folder:"source_"+t.index+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer}));
 P.omission_inventory_schema="P196_GUARD25_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 delete P.normalize_saved_qualification.current24_acquisitions;P.normalize_saved_qualification.current25_acquisitions=0;
 P.restoration_output={path:"RESTORED_GUARD23_SUBSET.json",schema:"P196_ORIGINAL_GUARD24_EXACT_SUBSET_COPY_RESULT_V1",qualification:"Saved38 helper is unchanged from actual Guard24; its historical result schema/path remain literal in current25."};
 P.qualification="Expected frozen contracts never establish new outcomes. Source/type/disposition readers remain literal24 except current output directory/origin. All38 prior scopes and original23 provider anchor remain unchanged; current24 consumption snapshot is separately required in actual BATCH/cache. No current external archive acquisition.";
 if(beforeProviders!==H.canonical(P.providers)||beforeScope!==H.canonical(P.prior_scope)||P.targets.length!==7||P.targets.reduce((n,t)=>n+t.source.bytes,0)!==97821||P.targets.reduce((n,t)=>n+t.driver.public_type_count,0)!==88)throw Error("Current exact scope");
 return P;
}
