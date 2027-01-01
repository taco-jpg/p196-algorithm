function buildGuard30Plan(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),P=clone(I.parent_plan),M=I.manifest;
 const dig=x=>{const p=H.textPin(H.canonical(x));return{sha256:p.sha256,bytes:p.bytes};};
 P.schema="P196_GUARD30_IMMUTABLE_EXPECTED_PLAN_V1";
 P.status="EXACT_FROZEN_CONTROL_EXPECTATIONS_NOT_LIVE_EVIDENCE";
 for(const k of ["task","checkpoint_root","workflow_path","activation_path","counts"])P[k]=clone(M[k]);
 for(const k of ["manifest","selection","interface","parent_observer","parent_plan"])P[k]=clone(I.pins[k]);
 P.frozen=clone(I.frozen);P.current_control_review=clone(I.current_control_review);
 P.targets=M.build_order.map(t=>({index:t.index,module:t.module,source:t.source,source_path:"source_"+t.index+"/SOURCE.lean.txt",relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,whole_target_digest:dig(t),driver:t.public_type_audit,source_object_path:"source_"+t.index+"/"+t.module.split(".").at(-1)+".olean",type_folder:"source_"+t.index+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer}));
 P.omission_inventory_schema="P196_GUARD30_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 P.guard29_consumption_snapshot=clone(M.guard29_consumption_snapshot);
 P.current_consumption_context=clone(M.current_consumption_context);
 P.prior_guard29_qualification=clone(I.prior_guard29_qualification);
 P.current_inputs_verified={path:"INPUTS_VERIFIED.json",status:"EXACT_FIXED47_FOURTEEN_SOURCE_INPUTS_VERIFIED",excluded_source_count:941,emitted_evidence_scope:"Controller-emitted input verification plus manifest, batch and cache snapshot fields. Prior original29 authority documents remain in the separate input cache; no emitted adopted29 folder is asserted.",new_provider_or_type_credit:0};
 P.qualification=I.parent_plan.qualification+" Original29 is closed zero-admission history: one consumed rejected identity and thirteen explicitly uninvoked identities. This observer checks its exact pins and941 count in actual emitted current controls/input verification/batch/cache; it does not re-observe prior29 or create an adopted29 object folder.";
 return P;
}
