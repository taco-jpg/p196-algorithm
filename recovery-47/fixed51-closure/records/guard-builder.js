return function classifyFixed51GuardStatus(H,rawByRole){
const expected={"guard17/accepted":{"bytes":31757,"sha256":"0ce3577d1bc9b570fe127054f0c29cc551c2ddb2d292d3c9d26e9988990549d7","git_blob":"6826d8b5cc0be6bbd0e0f1f58045b5ba0dc914bd"},"guard17/root-review":{"bytes":15863,"sha256":"1e6a961498ad8c95f04bc8fbe318867e7898c0b9b706e0d82f48f44a28b20ff5","git_blob":"d7a1c813b9725b8cadad5a08c4a3406077a45c8f"},"guard18/accepted":{"bytes":27997,"sha256":"e394cadc68876f6978b94f3e9a9eaa4a746f2b0d775b445bf4c51fd53b55f0b0","git_blob":"a81d5b2f994d00fe35cf47172a3b66524ea539ab"},"guard18/root-review":{"bytes":23284,"sha256":"c53a92c4af9d95373443243a9c3f10ff8303982e3bf7d1126bc96a7264e9ae6d","git_blob":"aef5a33f96f8a6b2c7987af87e2557a84fb9b5ed"},"guard19/handoff":{"bytes":2930,"sha256":"7f6c21ae9175e31a9f0b5060ddac5429c00a9d9e6c0b3cc3b626e3ee6babfaaf","git_blob":"6f81ca39d2146094bea0204943fa509dde6695a6"},"guard19/author-review":{"bytes":15935,"sha256":"a2bd5a1fc0cfb526c5fda4ecf3a79aeba2328e6f5951b57841776209e4363325","git_blob":"c725d59d4fd41096a41cfa78fb5fdc6a5432e262"}};
const subjects={"OriginalNineInterior":"Nine-edge interior states, digit cases, path/transfer and insertion.","OriginalFlatHeadBoundary":"Flat-head lower bounds and the head-one/growing boundary.","GrowingCollarNineStockUpdate":"Eight-to-tenth ready stock steps; positive/zero accepted three-edge cases.","EvenHeadOneContinuation":"Even-collar head-one continuation.","AcceptedStockCut":"Accepted and repeated stock cuts for nine/eighteen cases.","GrowingCollarNineReturnObstruction":"Positive/zero return reserves, width balance and return obstructions.","ActualStockPump":"Actual constant-cut period and nine/eighteen stock pumps.","OriginalScalarInterior":"Original scalar interior.","AllLabelStockPump":"All-label stock pump.","HomogeneousIntervalReplacement":"Homogeneous interval replacement."};

const checks=[],docs={},inputs=[],rows=[],cohorts=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const p3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw Error("STATUS_JOIN_REFUSAL:"+name);}
need(same(Object.keys(rawByRole).sort(),Object.keys(expected).sort()),"exact_six_record_domain");
for(const [role,pin]of Object.entries(expected)){
 const raw=rawByRole[role];need(typeof raw==="string"&&same(H.pin(raw),pin),"whole_record:"+role);
 docs[role]=JSON.parse(raw);inputs.push({role,identity:pin,complete_UTF8_authenticated:true});
}
for(const n of [17,18]){
 const a=docs["guard"+n+"/accepted"],v=docs["guard"+n+"/root-review"],names=v.checks.map(c=>c.name);
 need(same(p3(a.root_review),expected["guard"+n+"/root-review"]),"review_identity:"+n);
 need(v.findings.length===0&&v.comparisons===v.checks.length,"original_review_complete:"+n);
 for(const[i,c]of v.checks.entries())need(c.pass===true&&typeof c.name==="string","original_check:"+n+":"+i);
 need(same(a.accepted.map(r=>r.module),v.accepted),"accepted_domain:"+n);
 need(same(a.failed.map(r=>r.module),v.source_failed),"failed_domain:"+n);
 need(a.held.length===0&&a.uninvoked.length===0&&v.type_held.length===0&&v.uninvoked.length===0,"no_held_or_runtime_uninvoked:"+n);
 need(a.provider_or_source_replay===0&&v.provider_replay===0&&v.original_source_replay===0,"zero_reentry:"+n);
 need(a.counts.actual_source_invocations===a.accepted.length+a.failed.length&&a.counts.actual_source_invocations===v.source_invocations,"source_invocations:"+n);
 need(a.counts.actual_imported_type_invocations===a.accepted.length&&a.counts.actual_imported_type_invocations===v.type_invocations,"type_invocations:"+n);
 need(a.accepted.length===3&&a.counts.accepted_fresh_objects===3,"three_fresh_objects:"+n);
 need(a.accepted.reduce((s,r)=>s+r.object.bytes,0)===a.counts.accepted_fresh_bytes,"fresh_bytes:"+n);
 need(a.accepted.reduce((s,r)=>s+r.source_audits.length,0)===a.counts.accepted_source_audits&&a.counts.accepted_source_audits===v.clean_source_audits,"axiom_count:"+n);
 need(a.accepted.reduce((s,r)=>s+r.public_types.count,0)===a.counts.accepted_public_types&&a.counts.accepted_public_types===v.accepted_public_types,"type_count:"+n);

 for(const[i,r]of a.accepted.entries()){
  const short=r.module.split(".").pop();
  need(r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&r.public_types.status==="PASS","both_passes:"+n+":"+short);
  need(r.source_compiler_invocations===1&&r.provider_compiler_invocations===0,"one_source_zero_provider:"+n+":"+short);
  need(same(p3(r.source),p3(r.member_pins.source))&&same(p3(r.object),p3(r.member_pins.object)),"member_join:"+n+":"+short);
  need(same(r.source_audits,r.public_types.audits),"literal_ordered_axioms:"+n+":"+short);
  for(const l of r.source_audits)need(l.declaration.startsWith(r.module+".")&&l.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"clean_label:"+n+":"+l.declaration);
  const t=r.public_types.original_members.find(m=>m.path.endsWith("/AUDIT.lean.txt"));
  need(t&&same(p3(t.pin),p3(r.public_types.source)),"type_driver_join:"+n+":"+short);
  for(const p of ["source kernel PASS ","exact clean source audits ","full exact imported types ","source adopted after both passes "])need(names.includes(p+r.module),"status_join:"+n+":"+p+short);
  rows.push({guard:n,record_role:"guard"+n+"/accepted",record_pointer:"/accepted/"+i,
   module:r.module,subject:subjects[short],source:r.source,object:r.object,status:r.status,
   original_run:r.original_run,original_artifact:r.artifact,
   original_source_compiler_invocations:1,original_imported_type_driver_invocations:1,restored_provider_compiler_invocations:0,
   public_types:{source:r.public_types.source,status:r.public_types.status,count:r.public_types.count,original_member_pins:r.public_types.original_members},
   ordered_source_axiom_labels:r.source_audits,imported_type_axiom_labels_identical:true,
   source_evidence:{original_members:r.original_members,member_pins:r.member_pins},
   scope:"Original exact source/object, complete named imported-type driver and listed axiom labels only. No new current native or independent official-checker acceptance."});
 }
 for(const[i,r]of a.failed.entries()){
  need(names.includes("source rejected outside pool "+r.module)&&names.includes("failed source has no type entry "+r.module),"failed_no_type_entry:"+n+":"+r.module);
  if(n===18)need(r.status==="REJECTED"&&r.whole_source_rejected===true&&r.usable_object===false,"explicit_rejection:"+r.module);
  rows.push({guard:n,record_role:"guard"+n+"/accepted",record_pointer:"/failed/"+i,module:r.module,
   subject:subjects[r.module.split(".").pop()],source:r.source,status:"REJECTED_WHOLE_SOURCE",
   original_source_compiler_invocations:1,accepted_usable_object:false,imported_type_driver_entry:false,
   public_type_acceptance:false,source_axiom_acceptance:false,original_failure_record:r,
   diagnostic_scope:n===17?r.reason:"Whole-source rejection/no type entry established. Referenced stdout not fetched; finer compiler cause is not inferred.",
   scope:"Preserve this rejected whole source version. Partial clean declarations and differently pinned proposed repairs do not promote it."});
 }
 cohorts.push({guard:n,original_status:a.status,original_root_review:expected["guard"+n+"/root-review"],
  recorded_review_comparisons:v.comparisons,original_counts:a.counts,failed_source_count:a.failed.length,
  held_count:0,runtime_uninvoked_count:0,provider_or_source_replay:a.provider_or_source_replay,
  provider_replay:v.provider_replay,original_source_replay:v.original_source_replay,
  compiler_resource_limits_in_this_pair:null,
  qualification:"No exact compiler version/command/numeric resource limits or separate official leanchecker invocation is supplied in this pair; Guard19 planned limits are not imported into it.",
  external_original_scope:a.external_original_scope??null});
}
const g17=docs["guard17/accepted"],g18=docs["guard18/accepted"],h=docs["guard19/handoff"],a19=docs["guard19/author-review"];
need(g17.counts.qualified_pool_objects===g18.counts.native_prior_objects&&g17.counts.qualified_pool_bytes===g18.counts.native_prior_bytes,"prior_pool_join17to18");
need(same(p3(a19.original_guard18_adoption),expected["guard18/accepted"]),"guard19_original_adoption_join");
need(same(h.counts,a19.scope),"guard19_handoff_scope");
need(h.author_check_comparisons===a19.comparisons&&h.author_check_findings===0&&a19.findings.length===0,"guard19_static_checks");
need(a19.status==="STATIC_COMPLETE_DISABLED_AWAITING_DISTINCT_CONTROL_PEER_AND_ROOT_FREEZE","guard19_static_status");
need(same(h.execution,a19.execution)&&Object.values(h.execution).every(v=>v===false),"guard19_no_execution");
need(a19.source_peers.length===5&&a19.source_peers.reduce((s,p)=>s+p.source.bytes,0)===68704&&h.counts.source_bytes===68704,"guard19_five_sources_and_bytes");
need(h.counts.total_source_ordered_axioms===52&&h.counts.new_public_types===74,"guard19_planned_audit_totals");
need(h.counts.native_qualified_objects===37&&h.counts.external_original_objects===21&&h.counts.restored_qualified_objects===58&&h.counts.external_new_full_public_type_credit===0,"guard19_exact_prior_subset");
need(h.counts.old_source_or_type_replays===0&&a19.source_or_driver_amendments===0,"guard19_source_reentry_boundary");
for(const k of ["interface","controller","workflow","authority"])need(same(p3(h[k]),p3(a19[k])),"guard19_control_join:"+k);

for(const[i,p]of a19.source_peers.entries()){
 const short=p.module.split(".").pop();
 need(p.source_authority_binding.peer_status===p.driver_authority.peer_status,"guard19_static_source_driver_scope:"+short);
 rows.push({guard:19,record_role:"guard19/author-review",record_pointer:"/source_peers/"+i,
  module:p.module,subject:subjects[short],source:p.source,status:"STATIC_SELECTED_UNCOMPILED_DISABLED",
  source_compiler_invocations_at_this_record:0,provider_compiler_invocations_at_this_record:0,
  imported_type_driver_invocations_at_this_record:0,accepted_usable_object:null,
  public_type_acceptance:false,source_axiom_acceptance:false,official_replay_acceptance:false,
  source_peer_status:p.source_authority_binding.peer_status,driver_peer_status:p.driver_authority.peer_status,
  original_static_peer_bindings:p,planned_type_count_per_source:null,planned_axiom_count_per_source:null,
  per_source_count_qualification:"The selected six records give aggregate74 types/52 ordered axiom labels, not their full per-source distribution. No additional manifest/API was fetched for this classification.",
  scope:"Disabled static preparation awaiting distinct control review/Root freeze. Not a runtime failure or blocked-runtime outcome; no object, type audit or native PASS."});
}
const even=rows.filter(r=>r.module.endsWith(".EvenHeadOneContinuation"));
need(same(even.map(r=>r.source.git_blob),["3f50eefb0ee6ec155b0896aaabc3105c2bd7bfaa","3a810d98b67a321cb7caa99a09a7e890981e3fb0","d8b1701a736363c1f721958da05b2403fa091a94"]),"three_distinct_even_head_versions");
const transfer=rows.filter(r=>r.module.endsWith(".GrowingCollarNineActualTransfer"));
need(same(transfer.map(r=>r.source.git_blob),["4a27615e3a2f72eadf3e99810e537db5b332772f","ae63554b5587bc88ef9972c04cd1bc1ff0d7734c"]),"distinct_failed_and_static_transfer_versions");
need(rows.length===14&&rows.filter(r=>r.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS").length===6&&rows.filter(r=>r.status==="REJECTED_WHOLE_SOURCE").length===3&&rows.filter(r=>r.status==="STATIC_SELECTED_UNCOMPILED_DISABLED").length===5,"fourteen_version_partition");
return{
 schema:"p196.fixed51.guard17-19.original-status-classification.v1",
 status:"COMPLETE_BOUNDED_SIX_RECORD_CLASSIFICATION",inputs,
 whole_original_record_bytes:inputs.reduce((s,r)=>s+r.identity.bytes,0),
 scope:{fixed_interval:"fixed51 only; no main cutoff extension",original_records:6,source_version_rows:14,new_Lean_source_reads:0,new_object_payload_reads:0,original_endpoint_requests:0,native_or_Python_execution:0,physical_operations:0,ref_writes:0},
 classifications:rows,cohorts,
 guard19:{current_qualification:h.current_qualification,original_status:a19.status,original_planned_counts:h.counts,
  exact_original_guard18_adoption:a19.original_guard18_adoption,topics:a19.topics,
  original_author_comparisons:a19.comparisons,original_author_findings:a19.findings,execution:h.execution,
  planned_limits:{wall_seconds:1200,address_space_bytes:6442450944,jobs:1,basis:"Guard19 author Proof entry topic says fixed20-minute/6GiB/-j1; planned source scope, not runtime observation."},
  type_gate:"One exact imported-type driver after source PASS; failed audit removes ready object and dependent entries remain uninvoked. Planned behavior, not observed Guard19 failure.",
  subset_qualification:"58 selected prior objects=37 native+21 external, not a replacement of Guard18's combined86-object pool. External scope retains only original named audits and zero new full-public-type credit."},
 official_replay_boundary:{recorded_counters:"Guard17/18 provider/source replay0; Guard19 old-source-or-type replay0 and all executionfalse.",
  independent_official_checker_acceptance:null,
  qualification:"No separate official leanchecker command/output identity is in these six records. Imported-type PASS and listed clean axioms are not promoted to the current full7492 same-object replay or global native acceptance."},
 source_review_boundary:"Whole six ordinary Git records authenticated and parsed; internal exact source/object/type/member/status joins checked against original Root/author summaries. Their original qualifications are reused. Lean proof sources, artifact payloads, original logs and full inventories were not independently reread.",
 descriptive_subject_boundary:"Descriptions use only exact module/declaration names in these records; no new mathematical claim or proof approval.",
 checks,conditions:checks.length,current_native_acceptance:null,current_production_DATA:null
};};