function prepareBoundTransport(load, hashes) {
 const p="carry_frozenvector_exclusion_intake_";
 const contract=JSON.parse(load(p+"prospective_contract_text"));
 const edits=[];
 const bind=(key,value)=>{edits.push({key,old:contract[key],new:value});contract[key]=value;};
 bind("status","ACTUAL_INPUTS_BOUND_INDEPENDENT_FINAL_CONTROLS_REVIEW_REQUIRED");
 bind("canonical_artifact",17848674357);bind("archive_bytes",4582058);
 bind("archive_sha256","b8e1d2ae3f4f60273a38ed2fd1a6c8a13e627b998cbbc1aa5f7bb6c2c0509022");
 bind("expected_fresh_replays",4);bind("expected_unchanged_replays",0);
 bind("required_pre_replay_ledger",load(p+"actual_before_ledger"));
 bind("expected_archive_member_count",63);bind("expected_archive_members",load(p+"actual_expected_archive_members"));
 bind("expected_receipt_file_count",47);
 bind("validator",load(p+"actual_validator_pin"));bind("launcher",load(p+"actual_launcher_pin"));
 bind("delivery",load(p+"actual_delivery_pin"));bind("input_pins",load(p+"actual_input_pins"));
 bind("canonical_controls_review",load(p+"actual_canonical_controls_peer_pin"));
 contract.actual_source_binding_packet=load(p+"actual_source_packet_pin");
 contract.prospective_source_review=load(p+"prospective_root_review_pin");
 contract.actual_source_binding_review=load(p+"actual_root_source_review_pin");
 contract.actual_source_binding_comparison=load(p+"actual_comparison_pin");
 contract.original_canonical_outcome=load(p+"actual_outcome_pin");
 contract.original_canonical_log=load(p+"actual_canonical_full_log_pin");
 contract.expected_post_replay_ledger=load(p+"actual_after_ledger");
 contract.archive_inventory_observed=false;
 contract.acceptance_qualification="Canonical compilation, official replay and audit succeeded. This first artifact intake has not run; independent final remote controls approval and one immutable launch intent are mandatory before activation.";
 if(JSON.stringify(contract).includes("UNBOUND"))throw Error("Unbound contract");
 const contractText=JSON.stringify(contract,null,2)+"\n",contractPin=hashes(contractText);
 const transportEdits=[
 {old:"ARTIFACT = 'UNBOUND_ACTUAL_ARTIFACT_ID'",new:"ARTIFACT = 17848674357",count:1},
 {old:"SIZE = 'UNBOUND_ACTUAL_ARCHIVE_SIZE_BYTES'",new:"SIZE = 4582058",count:1},
 {old:"UNBOUND_ACTUAL_ARCHIVE_SHA256",new:contract.archive_sha256,count:1},
 {old:"UNBOUND_ACTUAL_REPORT_SHA256",new:load(p+"actual_report_pin").sha256,count:1},
 {old:"UNBOUND_ACTUAL_RECEIPT_SHA256",new:load(p+"actual_receipt_pin").sha256,count:1},
 {old:"UNBOUND_FINAL_INPUT_CONTRACT_SHA256",new:contractPin.sha256,count:1},
 {old:"UNBOUND_ACTUAL_VALIDATOR_SHA256",new:contract.validator.sha256,count:1},
 {old:"UNBOUND_ACTUAL_LAUNCHER_SHA256",new:contract.launcher.sha256,count:1},
 {old:"UNBOUND_ACTUAL_DELIVERY_SHA256",new:contract.delivery.sha256,count:1},
 {old:"(331, 327, 4, 'UNBOUND_ACTUAL_FRESH_REPLAYS', 'UNBOUND_ACTUAL_UNCHANGED_REPLAYS', 1)",new:"(331, 327, 4, 4, 0, 1)",count:1},
 {old:"assert len(records) == contract['expected_archive_member_count'] == 'UNBOUND_DERIVED_ARCHIVE_MEMBER_COUNT'",new:"assert len(records) == contract['expected_archive_member_count'] == 63",count:1},
 {old:"assert len(receipted) == contract['expected_receipt_file_count'] == 'UNBOUND_DERIVED_RECEIPT_FILE_COUNT'",new:"assert len(receipted) == contract['expected_receipt_file_count'] == 47",count:1},
 {old:"assert gate['fresh_official_replays'] == 'UNBOUND_ACTUAL_FRESH_REPLAYS' and gate['accepted_unchanged_official_replays'] == 'UNBOUND_ACTUAL_UNCHANGED_REPLAYS'",new:"assert gate['fresh_official_replays'] == 4 and gate['accepted_unchanged_official_replays'] == 0",count:1}
 ];
 const apply=(raw,changes)=>{
   let out=raw;for(const e of changes){if(out.split(e.old).length-1!==e.count)throw Error("forward "+e.old);out=out.split(e.old).join(e.new);}
   let back=out;for(const e of [...changes].reverse()){if(back.split(e.new).length-1!==e.count)throw Error("inverse "+e.old);back=back.split(e.new).join(e.old);}
   if(back!==raw)throw Error("inverse-body");return out;
 };
 const transport=apply(load(p+"prospective_transport_text"),transportEdits);
 if(transport.includes("UNBOUND"))throw Error("Unbound transport");
 const transportPin=hashes(transport);
 const workflowEdits=[{old:"UNBOUND_FINAL_TRANSPORT_SHA256",new:transportPin.sha256,count:1}];
 const workflow=apply(load(p+"prospective_workflow_text"),workflowEdits);
 if(workflow.includes("UNBOUND"))throw Error("Unbound workflow");
 const old=JSON.parse(load(p+"prospective_contract_text")),back=JSON.parse(contractText);
 for(const key of ["actual_source_binding_packet","prospective_source_review","actual_source_binding_review","actual_source_binding_comparison","original_canonical_outcome","original_canonical_log","expected_post_replay_ledger","archive_inventory_observed","acceptance_qualification"])delete back[key];
 for(const e of [...edits].reverse())back[e.key]=e.old;
 if(JSON.stringify(back)!==JSON.stringify(old))throw Error("contract inverse");
 if(contract.expected_archive_members.length!==63||new Set(contract.expected_archive_members).size!==63)throw Error("member set");
 if(Object.keys(contract.payload_files).length!==364)throw Error("payload count");
 return {contract,contract_text:contractText,contract_pin:contractPin,transport,transport_pin:transportPin,workflow,workflow_pin:hashes(workflow),
 transformations:{schema:"p196-frozen-vector-exclusion-actual-transport-binding-v1",status:"INERT_EXACT_BINDING_NOT_EXECUTED",
  prospective_transport:load(p+"prospective_transport_pin"),prospective_workflow:load(p+"prospective_workflow_pin"),prospective_contract:load(p+"prospective_contract_pin"),
  transport:transportPin,workflow:hashes(workflow),contract:contractPin,transport_edits:transportEdits,workflow_edits:workflowEdits,contract_field_edits:edits,
  added_contract_fields:["actual_source_binding_packet","prospective_source_review","actual_source_binding_review","actual_source_binding_comparison","original_canonical_outcome","original_canonical_log","expected_post_replay_ledger","archive_inventory_observed","acceptance_qualification"],
  transport_forward_inverse_exact:true,workflow_forward_inverse_exact:true,contract_field_inverse_exact:true,
  prior_template_transformations:load(p+"prospective_transformations_pin"),prior_source_transformations:load(p+"prospective_packet_pin"),actual_source_transformations:load(p+"actual_source_packet_pin"),
  original_archive_transports:0,owner_validator_invocations:0,original_Actions_log_requests:0,compiler_invocations:0,original_queries:0,ref_mutations:0}};
}