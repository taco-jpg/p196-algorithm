function buildMinimalTerminalInstallation(I){
 const S=I.spec,T=I.target,P=I.pins,templ=JSON.parse(I.templateBody),file=(kind,path)=>({kind,path,pin:P[kind],required:true,whole_read:true});
 return{
  schema:"p196-minimal-terminal-disabled-physical-installation-plan-v1",
  status:"DISABLED_REQUIRES_GENUINE_CURRENT_CONTROL_REVIEW_AND_FRESH_ROOT_AUTHORITY",
  root:S.root,workflow_path:S.workflow,
  files:[file("runner",S.root+"/HOSTED_RUNNER.py"),file("workflow",S.workflow),file("template",S.root+"/ACTIVATION_TEMPLATE.json"),file("identities",S.root+"/ACCEPTED_OBJECT_IDENTITIES_"+S.provider_counts.historical_identities+".json"),file("manifest",S.root+"/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),file("closure",S.root+"/EXACT_SELECTED_CLOSURE.json"),file("source",S.root+"/"+T.source_archive_path),file("audit",S.root+"/"+T.audit_archive_path),file("source_peer",S.root+"/CURRENT_SOURCE_REVIEW.json"),file("standard",S.root+"/STANDARD_LIBRARY_PINS.json")],
  source_origin:T.source_origin,audit_origin:T.audit_origin,source_peer_origin:T.source_review_origin,
  current_source_review:P.source_peer,retained_original_mathematical_source_peer:P.original_source_peer,current_audit_namespace_delta:P.audit_delta,current_parent_public_contract_join:P.parent_join,
  actual_parent_admission:P.admission,actual_parent_addon:P.addon,accepted_parent_control_peer:P.old_control_peer,
  counts:S.provider_counts,protected_standard_import:templ.protected_standard_import,
  preparation_commit:null,actual_head:null,owner_authorization:null,activation:null,ledger:null,current_review_body:null,
  required_fresh_files:[{path:S.root+"/CURRENT_CONTROL_REVIEW.json",pin:null},{path:S.root+"/CURRENT_ROOT_LEDGER.json",pin:null},{path:templ.activation_path,pin:null}],
  operative_activation_path:templ.activation_path,operative_permanent_claim_path:templ.claim_path,local_evidence_activation_copy:"evidence/control/ACTIVATION.json",
  native_calls:0,provider_calls:0,ref_mutations:0,
  qualification:"The source-hash repository activation path is operative; evidence/control/ACTIVATION.json is only a local output copy. The original Audit189/18 mathematical source peer remains unchanged. A separate genuine current peer binds the one-line full-audit namespace insertion before this controller. Actual repaired Least parent source, unchanged public contract, successful object and original failed history are separately bound without repeating proof/provider suites. Fresh current control review and owner authority remain Root-owned."
 };
}