function buildGuard27Plan(I,H){
 const clone=x=>JSON.parse(JSON.stringify(x));
 const dig=x=>{const p=H.textPin(H.canonical(x));return {sha256:p.sha256,bytes:p.bytes};};
 const P=clone(I.parent_plan),M=I.manifest,D=I.adopted26_descriptor,p=D.provider;
 const record={index:39,module:p.module,source:p.source,object:p.object,imports:p.imports,kind:p.kind,status:"RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT",original_qualification_locator:{document:p.qualification.document,path:p.qualification.path},original_qualification_digest:p.qualification.whole_row_digest,original_qualification_scope_unchanged:true,original_public_types:8,original_ordered_audits:p.ordered_audits,original_driver:p.driver,original_qualified_receipt:p.evidence.qualified_receipt,retained_and_fully_emitted:M.adopted_guard26_retention,new_full_public_type_credit:0,source_compiler_invocations:0,provider_compiler_invocations:0,imported_type_audit_invocations:0,new_external_archive_acquisitions:0,original_endpoint_requests:0,old_archive_downloads:0,historical_registry_or_ledger_writes:0};
 const result={schema:"P196_GUARD27_ADOPTED_GUARD26_COPY_RESULT_V1",status:"COMPLETE_EXACT_COPY_ONLY",descriptor:M.adopted_guard26_descriptor,original_adoption:D.authorities.adoption,copies:[record],retained_and_fully_emitted:[M.adopted_guard26_retention],counts:D.counts,original_qualification_scope_unchanged:true,new_source_provider_or_type_invocations:0,new_external_archive_acquisitions:0};
 P.schema="P196_GUARD27_IMMUTABLE_EXPECTED_PLAN_V1";
 P.task=M.task;P.checkpoint_root=M.checkpoint_root;
 P.workflow_path=".github/workflows/research-494839-original-guard27-once.yml";
 P.activation_path=M.checkpoint_root+"/ACTIVATE.json";
 P.frozen=clone(I.frozen);P.manifest=clone(I.pins.manifest);P.selection=clone(I.pins.selection);P.interface=clone(I.pins.interface);
 P.parent_observer=clone(I.pins.parent_observer);P.parent_plan=clone(I.pins.parent_plan);
 P.counts=clone(M.counts);
 P.targets=M.build_order.map(t=>({index:t.index,module:t.module,source:t.source,source_path:"source_"+t.index+"/SOURCE.lean.txt",relative_source:t.relative_source,role:t.role,imports:t.imports,evidence_kind:t.evidence_kind,ordered_audits:t.audits,literal_ordered_audits:t.literal_ordered_audits,whole_target_digest:dig(t),driver:t.public_type_audit,source_object_path:"source_"+t.index+"/"+t.module.split(".").at(-1)+".olean",type_folder:"source_"+t.index+"_public_types",source_api:t.author_api,closed_source_peer:t.independent_peer}));
 P.omission_inventory_schema="P196_GUARD27_ARTIFACT_RETAINED_CLOUD_OMISSION_INVENTORY_V1";
 P.omission_contract.additional_saved_object_bytes=1466464;
 P.omission_contract.additional_saved_object_count=2;
 P.prior_scope={...P.prior_scope,copied_contract:40,saved_git_carriers_contract:40,native_contract:15,outside_required_cone_qualification:M.global_qualification_policy,additional_fully_emitted_saved_objects:2};
 P.global_qualification_policy=M.global_qualification_policy;
 P.qualification="Expected values are not evidence. The original38 omission witnesses and original25 admission reader remain literal. Both added original25 and original26 objects and their exact original qualification bytes must be read. Seven fresh source/type dispositions require actual complete original receipts.";
 P.restoration_output={...P.restoration_output,qualification:"Literal saved38 result remains unchanged under current27. Separate exact original25 and original26 admissions restore objects39 and40 without source/type replay."};
 P.guard26_consumption_snapshot=clone(M.guard26_consumption_snapshot);
 P.adopted_guard26={descriptor:M.adopted_guard26_descriptor,helper:M.adopted_guard26_helper,provider:p,expected_restore_record:record,expected_restore_record_digest:dig(record),expected_result:result,restore_receipt_path:"restored_39/RESTORE_RECEIPT.json",result_path:"RESTORED_ADOPTED_GUARD26.json",retained:M.adopted_guard26_retention,descriptor_path:"adopted_guard26_evidence/DESCRIPTOR.json",source_path:"adopted_guard26_evidence/SOURCE.lean.txt",driver_path:"adopted_guard26_evidence/AUDIT.lean.txt",authorities:Object.fromEntries(["adoption","custody","inventory","batch","cache","runtime"].map(k=>[k,{path:"adopted_guard26_evidence/"+k.toUpperCase()+".json",pin:D.authorities[k]}])),evidence:Object.fromEntries(Object.entries(p.evidence).map(([k,pin])=>[k,{path:"adopted_guard26_evidence/"+k+".original",pin}])),original_public_types:8,original_ordered_audits:3,new_type_or_audit_credit:0};
 return P;
}
