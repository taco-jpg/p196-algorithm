function reviewReceiver(I,H) {
 const checks=[];const C=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const F=I.files,S=F["receive_originals.py"].content,V=F["validate_originals.py"].content,W=F["workflow_candidate.yml.txt"].content;
 const P=JSON.parse(F["RECEIVE_PLAN.json"].content),D=JSON.parse(F["CONTROL_DELTA.json"].content),K=JSON.parse(F["REVIEW_CONTRACT.json"].content);
 for(const [name,f] of Object.entries(F)){
  const h=H(f.content);
  C("bytes:"+name,h.bytes===f.bytes,"Whole read byte length.");
  C("sha:"+name,h.sha256===f.sha256,"Whole read SHA256.");
  C("git:"+name,h.git_blob===f.git_blob&&f.git_blob===f.actual_blob,"Actual read Git leaf.");
 }
 let oldS=F.baseline_receiver.content,oldW=F.baseline_workflow.content;
 for(const [i,x] of D.frames.entries()){
  let body=x.file==="receive_originals.py"?oldS:oldW;
  const count=body.split(x.before).length-1;
  C("frame:"+i,count===x.count,x.label);
  body=body.split(x.before).join(x.after);
  if(x.file==="receive_originals.py")oldS=body;else oldW=body;
 }
 C("receiver_exact_delta",oldS===S,"All and only declared receiver transformations.");
 C("workflow_exact_delta",oldW===W,"All and only declared workflow transformations.");
 C("literal_validator",H(V).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349","Unchanged successful baseline validator.");
 C("source_parent",I.actual_core.sha===I.core&&I.actual_core.parents.length===1&&I.actual_core.parents[0].sha==="933e8c54f5b13e3f448f13ef661af9c29b93076c","Actual CASE4 sealed parent.");
 C("two_cases",P.cases.length===2&&P.group_count===2,"Exactly two original groups.");
 C("six_modules",P.module_order.length===6&&new Set(P.module_order).size===6&&P.selected_module_count===6,"Exact distinct selected module set.");
 C("eight_endpoints",P.full_endpoint_count===8,"Whole original endpoint count.");
 C("48_members",P.selected_member_count===48,"Six times seven plus two times three.");
 C("one_shot_limits",P.original_download_limit===2&&P.per_original_download_limit===1&&P.automatic_retry===false,"Two independent one-shot latches.");
 C("data_only",P.native_processes===0&&P.accepted_proof_replays===0&&P.forbidden_ref_mutation===true,"Transport only, no proof reruns.");
 C("mutations",JSON.stringify(P.allowed_api_mutations)===JSON.stringify(["git/blobs","git/trees","git/commits"]),"Immutable Git objects only.");
 C("future_native_forbidden",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml"),"No concurrent pending native workflow.");
 C("all_input_pins",Object.entries(P.input_pins).every(([n,p])=>JSON.stringify(H(F["input:"+n].content))===JSON.stringify(p)),"Whole fixed source/audit/scope/case inputs.");
 let modules=[],endpoints=0,members=0;
 for(const [index,planCase] of P.cases.entries()){
  const c=JSON.parse(F["input:"+planCase.path].content),id=c.case_id;
  const old=JSON.parse(F["original_case:"+id].content),frame=D.case_frames.find(x=>x.case_id===id);
  C(id+":original_case_frame",old.output_prefix===frame.before&&c.output_prefix===frame.after,"Only declared transport destination.");
  const restored={...c,output_prefix:frame.before};
  C(id+":original_case_literal",JSON.stringify(restored)===JSON.stringify(old),"Complete original CASE retained.");
  C(id+":closed_terminal",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1","Original terminal/parser stay closed.");
  C(id+":unrequested_archive",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1,"Current owned archive latch.");
  C(id+":historical_context",c.original_old_module_count===[95,104][index]&&Object.keys(c.expected_old_objects).length===c.original_old_module_count,"Separate complete historical contexts.");
  C(id+":original_identity",c.original.run_id===[52148455639,52155028193][index]&&c.original.artifact_id===[17991352850,17994600286][index]&&c.original.run_attempt===1,"Exact two original identities.");
  C(id+":selected_count",c.selected_member_count===3+7*c.providers.length,"Exact original member selection.");
  C(id+":exact_zip_limits",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes,"Exact original archive caps.");
  C(id+":structural_limits",c.limits.max_zip_members===32&&c.limits.max_tar_members===4096&&c.limits.max_total_uncompressed_bytes===134217728&&c.limits.max_metadata_bytes===1048576,"Unchanged finite structure limits.");
  C(id+":object_cap",c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes)),"Measured maximum, not a fixed4MiB cutoff.");
  const scopeRaw=F["input:cases/"+id+"/ORIGINAL_SCOPE.json"].content;
  C(id+":original_scope",JSON.stringify(H(scopeRaw))===JSON.stringify(c.original_scope_pin)&&JSON.stringify(JSON.parse(scopeRaw))===JSON.stringify(c.original_scope),"Whole exact original frozen scope.");
  let prev=0;const oldAvailable=new Set(Object.keys(c.expected_old_objects));
  for(const p of c.providers){
   const short=p.module.split(".").at(-1),src=F["input:cases/"+id+"/sources/"+short+".lean.txt"].content,aud=F["input:cases/"+id+"/audits/"+short+".lean.txt"].content;
   const q=id+":"+short;
   C(q+":source",JSON.stringify(H(src))===JSON.stringify(p.source),"Whole accepted source literal.");
   C(q+":audit",JSON.stringify(H(aud))===JSON.stringify(p.audit),"Whole accepted audit literal.");
   C(q+":topological_index",p.original_target_index>prev&&c.original_scope.targets[p.original_target_index-1].module===p.module,"Original target position/order.");prev=p.original_target_index;
   const imports=src.split("\n").filter(x=>x.trim().startsWith("import ")).map(x=>x.trim().slice(7));
   C(q+":imports",JSON.stringify(imports)===JSON.stringify(p.imports),"Full original direct import list.");
   C(q+":available_imports",imports.every(x=>oldAvailable.has(x)),"Historical context plus earlier selected accepted sources.");
   C(q+":accepted_kind",p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT","No new canonical authority.");
   C(q+":original_record",JSON.stringify(p.accepted_record)===JSON.stringify(c.original_accepted_records.find(x=>x.module===p.module)),"Literal original accepted row.");
   C(q+":full_types",JSON.stringify(p.endpoints)===JSON.stringify(p.full_type.endpoints)&&Object.keys(p.full_type.full_public_types).length===p.endpoints.length,"Every complete endpoint retained.");
   C(q+":full_audit_types",JSON.stringify(p.full_type.raw_public_types)===JSON.stringify(p.full_type.raw_expanded_types),"Every untrimmed original full type equals audit.");
   C(q+":source_origin",p.accepted_record.source_commit===c.original.head&&p.accepted_record.source_sha256===p.source.sha256&&p.accepted_record.source_bytes===p.source.bytes,"Exact native source identity.");
   C(q+":same_object",JSON.stringify(p.accepted_record.object)===JSON.stringify(p.object),"Original object identity.");
   C(q+":three_stages",p.accepted_record.stage_receipts.length===3&&p.accepted_record.stage_receipts.every(x=>x.status==="PASS"),"Compile, same-object replay, and imported audit receipts.");
   C(q+":allowed_axioms",Object.keys(p.accepted_record.observed_axioms).length===p.endpoints.length&&Object.values(p.accepted_record.observed_axioms).every(a=>new Set(a).size===a.length&&a.every(x=>["propext","Classical.choice","Quot.sound"].includes(x))),"Only standard observed axioms.");
   C(q+":original_process_boundary",p.accepted_record.old_module_builds===0&&p.accepted_record.old_module_replays===0&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null,"No prior proof rebuilding or fabricated key.");
   oldAvailable.add(p.module);modules.push(p.module);endpoints+=p.endpoints.length;
  }
  members+=c.selected_member_count;
 }
 C("total_modules_order",JSON.stringify(modules)===JSON.stringify(P.module_order),"All six exact providers, preserving both original orders.");
 C("total_endpoints_members",endpoints===8&&members===48,"Exact batch totals.");
 const recv=S.slice(S.indexOf("def receive("),S.indexOf("def tree_lookup(")),main=S.slice(S.indexOf("def main():"));
 C("latch_before_original",recv.indexOf('"status": "UNKNOWN_NO_RETRY"')<recv.indexOf('with api("actions/artifacts/"')&&recv.indexOf('record_state()')<recv.indexOf('with api("actions/artifacts/"'),"Persist request latch before the sole archive call.");
 C("single_zip_call",(S.match(/with api\("actions\/artifacts\/"/g)||[]).length===1,"One archive call site; exact two frozen identities.");
 C("group_publish_before_next",main.includes("members, verified, work = receive(case, validator)\n            parent = publish_group(config, case, members, verified, work, parent)"),"Each verified group is durably published before the next request.");
 C("failure_no_retry",S.includes('"UNKNOWN_NO_RETRY"')&&S.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&!/retry\s*\(/.test(S),"Uncertain or partial originals are never retried.");
 C("six_mutable_fields",S.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'),"Exactly six activation fields may change.");
 C("distinct_nonauthors",S.includes('require(len(reviewers) == 2')&&S.includes('report["reviewer"] != "Incoming / incoming_repair_gate"')&&K.two_distinct_non_author_reviewers_required===true,"Two distinct current nonauthor controls.");
 C("first_attempt_push",S.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&S.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'),"One push attempt, no retry dispatch.");
 C("bounded_partial_capture",S.includes('saved.flush()')&&S.includes("partial bytes retained")&&S.includes("retained_zip"),"Partial original bytes retained on failure.");
 C("original_payload_checks",["Actual original ZIP pin","Actual raw tar.gz pin","Every exact selected original member required","Original same-object stages","Exact complete historical context hash"].every(x=>(S+V).includes(x)),"Original contents validated against saved custody, never synthesized.");
 C("safe_archive_paths",S.includes("Only regular nonsparse tar members")&&S.includes("Duplicate tar member")&&S.includes("Duplicate ZIP name")&&S.includes("Special/encrypted ZIP member"),"No traversal, aliases, special files or archive ambiguity.");
 C("api_allowlist",S.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&!S.includes('"git/refs"'),"No branch/ref API operation.");
 C("compile_before_original",W.indexOf("python3 -m py_compile")<W.indexOf("receive 2>&1"),"Syntax check before any original access.");
 C("finite_runtime",W.includes("timeout-minutes: 12")&&W.includes("ulimit -v 1048576")&&W.includes("ulimit -t 180")&&W.includes(" 600 python3 -u "),"Finite data-only runtime limits.");
 return {schema:"p196-receiver6-root-source-control-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_CONTROL_PASS_BINDING_PENDING":"BLOCKED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,receiver_sha256:H(S).sha256,validator_sha256:H(V).sha256,workflow_sha256:H(W).sha256,prepared_plan_sha256:H(F["RECEIVE_PLAN.json"].content).sha256,source_commit:I.core,reviewer:I.reviewer,original_requests:0,native_processes:0,accepted_replays:0};
}

function bindReceiverReview(I,H,R){
 const checks=[];const C=(id,ok,detail)=>checks.push({id,pass:!!ok,detail});
 const B=I.bound,K=JSON.parse(B.files["REVIEW_CONTRACT.json"].content),oldK=JSON.parse(I.files["REVIEW_CONTRACT.json"].content),ready=JSON.parse(B.files["READINESS.json"].content);
 C("final_actual",B.final.sha==="a2e5b782e000a32b335ca402e181eb9a990d3eb4"&&B.final.parents.length===1&&B.final.parents[0].sha==="df0710c1f48de7b68f61ed43823beb36f1e18502","Actual author final and parent.");
 C("binding_actual",B.binding.sha==="df0710c1f48de7b68f61ed43823beb36f1e18502"&&B.binding.parents.length===1&&B.binding.parents[0].sha===I.core,"Actual binding follows exact reviewed source.");
 C("contract_inverse",JSON.stringify({...K,reviewed_source_commit:null})===JSON.stringify(oldK),"Only actual source identity added to original review contract.");
 C("contract_source",K.reviewed_source_commit===I.core,"Current source authority917.");
 for(const [key,file] of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]]){
  C("contract_"+key,JSON.stringify(K[key])===JSON.stringify(H(I.files[file].content)),"Whole current prepared input.");
  C("unchanged_final_"+file,B.directory.tree.some(x=>x.path===file&&x.sha===I.files[file].git_blob&&x.size===I.files[file].bytes),"Actual final runtime leaf is identical to reviewed core.");
 }
 for(const [n,d] of Object.entries(B.files)){C("current_document_"+n,JSON.stringify(H(d.content))===JSON.stringify({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob})&&d.actual_blob===d.git_blob,"Whole current documentary body and actual file leaf.");}
 const changed=B.delta.filter(x=>x.before!==null);
 C("only_two_documentary_modifications",changed.length===2&&changed.every(x=>x.path.endsWith("/READINESS.json")||x.path.endsWith("/REVIEW_CONTRACT.json")),"No executable or CASE change after core.");
 C("exact_bound_additions",B.delta.length===16&&B.delta.filter(x=>x.before===null).length===14,"Exact9 binding adds and5 final helper/receipt adds.");
 C("readiness_inactive",ready.source_commit===I.core&&ready.activation_base===null&&ready.root_review===null&&ready.independent_review===null&&ready.original_requests===0&&ready.native_processes===0&&ready.ref_mutations===0,"Author preparation remains inactive.");
 C("root_latches_preserved",I.original_latches.bundle17991352850==="UNREQUESTED0"&&I.original_latches.bundle17994600286==="UNREQUESTED0","No archive was fetched by Root review.");
 C("root_is_nonauthor",I.reviewer==="Root95"&&K.author!==I.reviewer&&K.two_distinct_non_author_reviewers_required===true,"This supplies exactly one of two required current controls.");
 const all=[...R.checks,...checks];
 return {schema:"p196-two-bundle-six-receiver-control-review-v1",status:all.every(x=>x.pass)?"PASS":"BLOCKED",source_commit:I.core,reviewer:I.reviewer,source_author:"Incoming / incoming_repair_gate",checks_passed:all.filter(x=>x.pass).length,checks_failed:all.filter(x=>!x.pass).length,checks:all,source_checks_passed:R.checks_passed,current_binding_checks_passed:checks.filter(x=>x.pass).length,receiver_sha256:R.receiver_sha256,validator_sha256:R.validator_sha256,workflow_sha256:R.workflow_sha256,prepared_plan_sha256:R.prepared_plan_sha256,current_author_final:B.final.sha,current_contract_pin:H(B.files["REVIEW_CONTRACT.json"].content),scope:{originals:2,modules:6,full_endpoints:8,original_stage_receipts:18,members:48,expected_output_additions:63},findings:I.findings,findings_count:I.findings.length,original_requests:0,original_parsers:0,python_processes:0,native_processes:0,accepted_replays:0,ref_mutations:0,activation_performed:false,original196_status:"UNDECIDED",qualification:"Current source/control review only. Root may activate only after the separate current independent control and exact activation-parent/payload checks."};
}
function combinedReceiverReview(I,H){return bindReceiverReview(I,H,reviewReceiver(I,H));}

