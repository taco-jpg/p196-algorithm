function readPythonJsonConstant(text,name) {
  const line=text.split("\n").find(x=>x.startsWith(name+" = "));
  if(!line)throw Error("missing constant "+name);
  const raw=line.slice(name.length+3);let out="",quote=false,escaped=false;
  for(let i=0;i<raw.length;){
    const ch=raw[i];
    if(quote){out+=ch;i++;if(escaped){escaped=false;continue;}if(ch==="\\"){escaped=true;continue;}if(ch==='"')quote=false;continue;}
    if(ch==='"'){quote=true;out+=ch;i++;continue;}
    if(/[A-Za-z_]/.test(ch)){const m=/^[A-Za-z_][A-Za-z0-9_]*/.exec(raw.slice(i));const t=m[0];const translated={None:"null",True:"true",False:"false"};if(!Object.hasOwn(translated,t))throw Error("non-Python-JSON bare token "+t);out+=translated[t];i+=t.length;continue;}
    out+=ch;i++;
  }
  if(quote||escaped)throw Error("unterminated constant");
  return JSON.parse(out);
}

function review245r1Metadata(C,H,readConstant) {
 const rows=[],B=C.bodies,O=C.frozen,J=p=>JSON.parse(B[p]),fp=p=>H.fingerprint(B[p]),eq=(a,b)=>H.canon(a)===H.canon(b);
 const add=(id,pass,detail)=>rows.push({id,pass:!!pass,detail});
 const D=J("EXACT_METADATA_DELTA.json"),I=J("INPUT_BINDINGS.json"),A=J("ACTIVATION.TEMPLATE.json"),R=J("ROOT_ACTIVATION_REQUIREMENTS.json"),P=J("PUBLICATION_PLAN.json");
 const S=J("CURRENT_SOURCE_AUTHORITY.json"),Q=J("QUERY_INVENTORY.json"),F=J("FROZEN245_PREACTIVATION_BINDINGS.json"),AC=J("CURRENT_PREPARATION_ACCOUNTING.json");
 const T=readConstant(B["HOSTED_RUNNER.py"],"TARGETS")[0],OT=readConstant(O["HOSTED_RUNNER.py"],"TARGETS")[0],OA=JSON.parse(O["ACTIVATION.TEMPLATE.json"]),OI=JSON.parse(O["INPUT_BINDINGS.json"]);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const get=(r,p)=>p.reduce((v,k)=>v[k],r);
 const parent=(r,p)=>{let x=r;for(const k of p.slice(0,-1)){if(x===null||typeof x!=="object"||!Object.hasOwn(x,k))throw Error("missing path "+JSON.stringify(p));x=x[k];}return [x,p.at(-1)];};
 function apply(r,op,forward){
   const kind=forward?op.op:({add:"remove",remove:"add",replace:"replace"})[op.op];
   const old=forward?op.before:op.after,nv=forward?op.after:op.before;
   if(!kind)throw Error("unknown operation");
   if(op.path.length===0){if(kind!=="replace"||!eq(r,old))throw Error("root precondition");return clone(nv);}
   const [p,k]=parent(r,op.path);
   if(kind!=="add"&&(!Object.hasOwn(p,k)||!eq(p[k],old)))throw Error("value precondition "+JSON.stringify(op.path));
   if(kind==="add"){if(Array.isArray(p)){if(!Number.isInteger(k)||k<0||k>p.length)throw Error("array index");p.splice(k,0,clone(nv));}else{if(Object.hasOwn(p,k))throw Error("existing add");p[k]=clone(nv);}}
   else if(kind==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
   else p[k]=clone(nv);
   return r;
 }
 function order(r,g,side){const x=get(r,g.path),ks=g[side];if(!x||Array.isArray(x)||typeof x!=="object"||!eq(Object.keys(x).sort(),[...ks].sort()))throw Error("order domain");const y={};for(const k of ks)y[k]=x[k];if(g.path.length===0)return y;const[p,k]=parent(r,g.path);p[k]=y;return r;}
 let operations=0,orders=0;
 for(const d of D.documents){
   const pre=d.introduced_document?null:O[d.path],cur=B[d.path];
   add("metadata_preimage:"+d.path,d.introduced_document?d.before===null:typeof pre==="string"&&eq(H.fingerprint(pre),d.before),d.before);
   add("metadata_current:"+d.path,eq(fp(d.path),d.after),d.after);
   let forward=d.introduced_document?null:JSON.parse(pre),inverse=JSON.parse(cur);
   try{for(const op of d.operations)forward=apply(forward,op,true);for(const g of d.object_order_groups)forward=order(forward,g,"after");add("metadata_exact_forward:"+d.path,JSON.stringify(forward,null,2)+"\n"===cur,{operations:d.operations.length,order_groups:d.object_order_groups.length});}
   catch(e){add("metadata_exact_forward:"+d.path,false,String(e));}
   try{for(const op of [...d.operations].reverse())inverse=apply(inverse,op,false);for(const g of [...d.object_order_groups].reverse())inverse=order(inverse,g,"before");add("metadata_exact_inverse:"+d.path,d.introduced_document?inverse===null:JSON.stringify(inverse,null,2)+"\n"===pre,"Whole original metadata restored.");}
   catch(e){add("metadata_exact_inverse:"+d.path,false,String(e));}
   operations+=d.operations.length;orders+=d.object_order_groups.length;
 }
 add("exact_metadata_counts",D.documents.length===11&&D.document_count===11&&operations===209&&D.operation_count===209&&orders===15&&D.order_group_count===15,{documents:D.documents.length,operations,orders});
 add("metadata_current_scope_only",eq(D.documents.map(x=>x.path),["TARGET_SPECIFICATION.json","CURRENT_SOURCE_AUTHORITY.json","SOURCE_PEER_PUBLICATION_BINDING.json","QUERY_INVENTORY.json","CURRENT_PREPARATION_ACCOUNTING.json","ACTIVATION.TEMPLATE.json","ROOT_ACTIVATION_REQUIREMENTS.json","INPUT_BINDINGS.json","PREFREEZE_OBSERVATIONS.json","FROZEN245_PREACTIVATION_BINDINGS.json","PUBLICATION_PLAN.json"]),"All eleven current metadata documents inspected.");
 for(const m of C.index.members){
   const f=fp(m.path);add("whole_origin:"+m.path,f.bytes===m.bytes&&f.sha256===m.sha256&&f.git_blob_sha1===m.git_blob_sha1&&f.mode===m.mode,{git_blob_sha1:f.git_blob_sha1,bytes:f.bytes});
 }
 add("106_unique_safe_origins",C.index.members.length===106&&C.index.member_count===106&&new Set(C.index.members.map(m=>m.path)).size===106&&C.index.members.every(m=>!m.path.startsWith("/")&&!m.path.includes("\\")&&!m.path.split("/").includes("..")&&!/[\x00-\x1f]/.test(m.path)),"Bounded exact origins, no recursive carrier expansion.");
 add("29_current_carrier_bodies",Object.keys(C.carrier.files).length===29&&C.carrier.member_count===29&&Object.entries(C.carrier.files).every(([p,s])=>B[p]===s),"All current carrier texts exactly match indexed bodies.");
 for(const [k,p]of Object.entries(I.pin_paths))add("active_input_pin:"+k,eq(I.pins[k],fp(p)),p);
 add("input_pin_key_join",eq(Object.keys(I.pins),Object.keys(I.pin_paths)),"All22 active pins have current body paths.");
 for(const [k,p]of [["main","AUTHOR_CURRENT_PREPARATION.json"],["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"],["inputs","INPUT_BINDINGS.json"],["template","ACTIVATION.TEMPLATE.json"],["target","TARGET_SPECIFICATION.json"],["exact_executable_delta","EXACT_CONTROLLER_DELTA.json"],["exact_metadata_delta","EXACT_METADATA_DELTA.json"],["corrected_source",I.pin_paths.source],["unchanged_full_audit",I.pin_paths.full_literal_audit],["genuine_source_peer","source_peer/CURRENT_SOURCE_REVIEW.json"]])add("descriptor_current:"+k,eq(C.descriptor[k],fp(p)),p);
 add("all_three_active_target_copies",eq(T,J("TARGET_SPECIFICATION.json"))&&eq(I.ordered_targets,[T]),"Runner, target specification and input ordered_targets agree exactly.");
 add("query_current_source",eq(Q.source_pin,fp(I.pin_paths.source))&&eq(Q.source_peer,fp("source_peer/CURRENT_SOURCE_REVIEW.json")),Q.compile_gate);
 for(const k of ["source_commands","source_queries","audit_commands","audit_queries"])add("query_unchanged:"+k,eq(Q[k],T[k])&&eq(Q[k],JSON.parse(O["QUERY_INVENTORY.json"])[k]),k);
 add("query_exact_audit",eq(Q.audit_pin,fp(I.pin_paths.full_literal_audit))&&Q.audit_bytes_unchanged===true&&Q.source_output_count===4&&Q.audit_output_count===4&&Q.literal_declarations===2&&eq(Q.public_arities,[17,17])&&eq(Q.full_literal_arities,[17,17]),"Full17/17,4+4 unchanged.");
 add("current_compile_size_text",Q.compile_gate.includes("18567-byte")&&!Q.compile_gate.includes("18576"),"Exact current source size.");
 add("all_source_authority_copies",eq(S.source,fp(I.pin_paths.source))&&eq(S.full_audit,fp(I.pin_paths.full_literal_audit))&&eq(S.genuine_peer,fp("source_peer/CURRENT_SOURCE_REVIEW.json"))&&eq(A.current_source_authority,fp("CURRENT_SOURCE_AUTHORITY.json"))&&eq(A.current_target_source_peer,S.genuine_peer)&&eq(R.current_source_peer,S.genuine_peer),"Current e592/fullccd5/8ee3 joins.");
 const published=J("SOURCE_PEER_PUBLICATION_BINDING.json");
 add("current_published_peer_joins",published.commit===C.sourcePublication&&published.peer_path===C.sourcePeerPath&&S.peer_publication.commit===C.sourcePublication&&S.peer_publication.peer_path===C.sourcePeerPath&&A.current_source_review_publication===C.sourcePublication&&R.current_source_peer_publication.path===C.sourcePeerPath&&I.reused_source_peer.publication_path===C.sourcePeerPath,"Actual whole-read /review/ path; inherited /peerreview/ message qualifier preserved separately.");
 add("exact_current_source_delta",fp("source_peer/EXACT_SOURCE_DELTA.json").git_blob_sha1==="59cbc8c274c1ed7472e15c800f57ad0a236a116b"&&eq(S.source_changed_only_by_reviewed_one_line_delta,fp("source_peer/EXACT_SOURCE_DELTA.json")),"Current source proof authority; no source-suite rerun.");
 for(const p of ["ACCEPTED_OBJECT_IDENTITIES_54.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","SOURCE_IMPORT_CLOSURE.json","ACTUAL_SUPPLIER_JOINS.json","BASELINE_ACTUAL_BINDINGS.json","STANDARD_LIBRARY_PINS.json",I.pin_paths.full_literal_audit])add("unchanged_whole_control_dependency:"+p,B[p]===O[p],"Retained current513 comparisons remain applicable; no provider or prior suite repeated.");
 const counts={historical:54,selected:51,carriers:51,restored:51,finalized:51,authority:51};
 add("all_current_count_joins",eq(I.count_joins,counts)&&eq(R.counts,counts)&&A.provider_restoration.accepted_modules===51&&R.parts===137&&R.decoded_bytes===106497584&&I.provider_selection.encoded_parts===137&&I.provider_selection.decoded_bytes===106497584,"54 recorded,51 selected/carrier/restored/finalized/authority,137 parts.");
 add("unchanged_full_provider_selection",eq(I.provider_selection,OI.provider_selection)&&eq(S.current_direct_suppliers,JSON.parse(O["CURRENT_SOURCE_AUTHORITY.json"]).current_direct_suppliers)&&eq(A.current_accepted_suppliers,OA.current_accepted_suppliers),"Same exact original and repaired242 provider objects.");
 for(const k of ["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime","shared_failure_hook","approved_public_evidence_helper","bootstrap_retry_qualification","runner_http429_transport","reused_control_baseline"])add("unchanged_input_control:"+k,eq(I[k],OI[k]),k);
 for(const k of ["limits","runner_budget_seconds","provider_restoration","deduplication","prior_accounting","required_actual_actor","target_order","maximum_new_targets","closed_manifest_pin","physical_custody_sha256","standard_pins_sha256","executed_baseline"])add("unchanged_template_control:"+k,eq(A[k],OA[k]),k);
 add("current_template_runner_workflow_hash",A.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&A.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256,"Both actual current executable hashes.");
 const expectedAlias="research/checkpoints/four-small-base-future-filter-core-hosted245/CURRENT_CONTROL_REVIEW.json";
 add("required_final_peer_alias",R.current_control_review_alias===expectedAlias&&P.current_control_review_alias===expectedAlias&&I.authority.required_peer_alias===expectedAlias&&B["HOSTED_WORKFLOW.yml.txt"].includes('"CURRENT_CONTROL_REVIEW.json"'),expectedAlias);
 add("fresh_peer_authority_null",A.enabled===false&&I.authority.enabled===false&&R.current_control_review_pin===null&&P.current_control_peer===null&&C.descriptor.independent_current_control_approval===null,"Independent current peer has not been self-approved.");
 for(const k of ["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","required_current_control_review"])add("fresh_template_null:"+k,A[k]===null,k);
 for(const k of ["current_control_peer","approved_task_id","task","fence","expiresAt","activation_id","reviewed_preparation_commit","operative_ledger"])add("fresh_input_null:"+k,I.authority[k]===null,k);
 add("current_Root797_guard",I.required_actual_actor.owner==="bowen"&&I.required_actual_actor.agentNumber===797&&I.required_actual_actor.task===null&&I.required_actual_actor.fence===null&&I.required_actual_actor.expiresAt===null,"Exact actor guard retained; no authority from reviewer.");
 add("scope_and_paths",I.scope_id==="245r1"&&A.scope_id==="245r1"&&R.scope==="245r1"&&P.scope==="245r1"&&I.metadata_scope==="245repair01"&&I.proposed_root===OI.proposed_root&&I.proposed_workflow===OI.proposed_workflow,"Fresh metadata scope at unchanged packet/workflow paths.");
 add("never_entered_not_failed245",F.old245_native_entered===false&&F.current_native_entered===false&&F.no_original245_failure_gate===true&&R.original245_failure_receipt_or_cost_prerequisite===false&&I.original245_failure_receipt_or_cost_prerequisite===false&&A.original245_failure_receipt_or_cost_prerequisite===false,"No fabricated245 failure DATA or cost prerequisite.");
 add("retained513_not_final_approval",F.retained_uniform_current_observations.completed===513&&F.retained_uniform_current_observations.final_approval===false&&F.retained_uniform_current_observations.rerun_by_author===false&&F.retained_uniform_current_observations.summary.git_blob_sha1==="90ff59cc4e4a1db66704a42a27692a6c54de3be6","Prior current work is reused, not rerun.");
 add("frozen_cost_observation_only",AC.status==="FROZEN_OBSERVATION_NOT_OPERATIVE_LEDGER"&&AC.known_lower_bound_seconds==="10698.6132200989926"&&AC.exact_total_seconds===null&&AC.fresh_operative_ledger===null&&AC.old70705_status==="INTERRUPTED_UNKNOWN"&&AC.no_new_execution_or_cost_addition===true,"Root must bind latest actual closed ledger at activation.");
 add("accounting_copies_exact",eq(I.accounting,AC)&&eq(A.latest_root_accounting_observation,AC),"Current frozen observations have consistent copies.");
 add("old_accounting_history_exact",eq(AC.previous_frozen245_accounting,H.fingerprint(O["CURRENT_PREPARATION_ACCOUNTING.json"]))&&eq(A.prior_accounting,OA.prior_accounting),"Old costs and unknowns are preserved without reinterpretation.");
 const activeOldSource=[I.ordered_targets[0].source_git_sha1,I.pins.source.git_blob_sha1,Q.source_pin.git_blob_sha1,S.source.git_blob_sha1,P.current_source_authority.source.git_blob_sha1];
 add("no_stale_active_source",activeOldSource.every(x=>x==="e592ff8e8c1bb77b556475259fd916a3a1a8105d"),"Old86a56 remains historical only.");
 return {schema:"p196-native245r1-genuine-current-metadata-custody-review-v1",status:rows.every(r=>r.pass)?"PASS":"FAIL",comparisons:rows.length,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,rows,metadata:{documents:11,operations,order_groups:orders},retained_current_comparisons:513,retained_current_suite_rerun:false,author118_rerun:false,source_review_rerun:false,native:0,provider:0,ref:0};
}
