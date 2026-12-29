"use strict";
function run(input,H,serde,buildCase){
 const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(pass||detail===undefined?{}:{detail})});
 const canonical=x=>JSON.stringify(x,(k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(a,b)=>canonical(a)===canonical(b),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const F=input.files,R=input.refs,C=input.config,J=id=>JSON.parse(R[id].text),cp="cases/run-"+C.run_id,ca=JSON.parse(F[cp+"/CASE.json"]),plan=JSON.parse(F["RECEIVE_PLAN.json"]),contract=JSON.parse(F["REVIEW_CONTRACT.json"]),delta=JSON.parse(F["CONTROL_DELTA.json"]),sb=JSON.parse(F["STAGE_RECORD_BINDINGS.json"]),ia=JSON.parse(F["INPUT_AUTHORITY.json"]),ra=JSON.parse(F["RUNTIME_AUTHORITY.json"]),manifest=JSON.parse(F["CORE_MANIFEST.json"]),res=J("result"),scope=J("actual-frozen-scope"),union=J("runtime/PROVIDER_UNION138.json"),baseCase=J("baseline/CASE.json"),basePlan=J("baseline/RECEIVE_PLAN.json"),execution=J("parser-execution-metadata");
 for(const [id,r] of Object.entries(R)){ck("reference-pin:"+id,eq(H(r.text),r.pin));ck("reference-origin:"+id,/^[0-9a-f]{40}$/.test(r.origin.commit)&&r.origin.path.startsWith("research/checkpoints/"));}
 ck("21-files-20-manifest-pins",Object.keys(F).length===21&&manifest.files.length===20);
 for(const r of manifest.files)ck("manifest:"+r.path,typeof F[r.path]==="string"&&eq(H(F[r.path]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ck("manifest-parent",manifest.parent===C.acceptance_commit&&manifest.source_identity===null&&manifest.source_only===true);
 for(const [path,pin] of Object.entries(plan.input_pins))ck("operational-pin:"+path,typeof F[path]==="string"&&eq(H(F[path]),pin));
 ck("12-operational-pins",Object.keys(plan.input_pins).length===12);
 ck("actual-acceptance",res.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&res.transcript_valid&&res.checks_passed===252&&res.checks_failed===0&&res.full_cohort_native_acceptance===true);
 ck("actual-scope",eq(res.fixed_counts,{modules:2,endpoints:3,native_stages:6,retained_providers:138,prospective_modules:140}));
 ck("complete-partition",res.accepted.length===2&&res.stages.length===6&&res.partition.failed.length===0&&res.partition.incomplete_unaccepted.length===0&&res.partition.unattempted.length===0);
 ck("actual-run",ca.original.run_id===C.run_id&&ca.original.job_id===C.job_id&&ca.original.head===C.head&&ca.original.run_attempt===1);
 ck("actual-archive",ca.original.artifact_id===C.artifact_id&&ca.original.zip_bytes===C.outer_bytes&&ca.original.zip_sha256===C.outer_sha256&&ca.original.tar_bytes===C.inner_bytes&&ca.original.tar_sha256===C.inner_sha256&&ca.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
 ck("source-packet-vs-head",ca.original_source_packet_commit===C.native_source&&C.native_source!==C.head);
 ck("actual-frozen-scope",eq(ca.original_scope,scope)&&F[cp+"/ORIGINAL_SCOPE.json"]===R["actual-frozen-scope"].text&&R["actual-frozen-scope"].text===R["frozen-scope"].text&&eq(ca.original_scope_pin,H(R["actual-frozen-scope"].text))&&R["actual-frozen-scope"].origin.commit===C.head);
 ck("case-schema",ca.schema==="p196-original-group-receiving-case-v1");
 ck("closed-original-parser",ca.original_terminal_latch==="CLOSED_SPENT1"&&ca.saved_parser_latch==="CLOSED_SPENT1"&&execution.actual_original_requests===1&&execution.actual_parser_invocations===1);
 ck("current-unrequested-archive",ca.archive_latch.owner==="Root95"&&ca.archive_latch.state==="UNREQUESTED0"&&ca.archive_latch.requests===0&&ca.archive_latch.maximum_requests===1);
 ck("author-no-intake",Object.entries(ia.author_accounting_current_receiver_preparation).filter(([k])=>k!=="saved_ordinary_artifact_metadata_files_read").every(([,v])=>v===0));
 ck("literal-accepted-records",eq(ca.original_accepted_records,res.accepted)&&eq(ca.original_partition,res.partition)&&eq(ia.accepted_authority,res.accepted_authority)&&ca.full_cohort_acceptance_present===true&&ca.original_conclusion==="success");
 ck("138-context",ca.original_old_module_count===138&&union.providers.length===138&&Object.keys(ca.expected_old_objects).length===138&&eq(ca.expected_old_objects,res.complete_expected_old_objects));
 const available={};for(const row of union.providers){ck("old-object:"+row.module,eq(ca.expected_old_objects[row.module],pair(row.object)));available[row.module]={source:pair(row.source),object:pair(row.object)};}
 ck("shared-three",eq(ca.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
 const paths=Object.values(ca.shared_member_paths);let deps=0,endpointCount=0;
 const esc=s=>s.replace(/[^\w]/g,"\\$&");
 for(let i=0;i<ca.providers.length;i++){
  const p=ca.providers[i],target=scope.targets[i],a=res.accepted[i],inv=res.full_type_inventory.modules[i],short=p.module.split(".").at(-1),source=F[cp+"/sources/"+short+".lean.txt"],audit=F[cp+"/audits/"+short+".lean.txt"];
  ck("provider-identity:"+i,p.module===target.module&&p.module===a.module&&p.module===inv.module&&p.original_target_index===i+1);
  ck("provider-accepted:"+i,eq(p.accepted_record,a)&&eq(p.object,a.object));
  ck("provider-source:"+i,source===R["target"+(i+1)+"/source"].text&&eq(H(source),p.source)&&a.source_bytes===p.source.bytes&&a.source_sha256===p.source.sha256);
  ck("provider-audit:"+i,audit===R["target"+(i+1)+"/audit"].text&&eq(H(audit),p.audit));
  ck("source-authority:"+i,p.source_authority.commit===target.source_origin_commit&&p.source_authority.path===target.source_origin_path&&eq({bytes:p.source_authority.bytes,sha256:p.source_authority.sha256,git_blob:p.source_authority.git_blob},p.source));
  ck("audit-authority:"+i,p.audit_authority.commit===target.audit_origin_commit&&p.audit_authority.path===target.audit_origin_path&&eq({bytes:p.audit_authority.bytes,sha256:p.audit_authority.sha256,git_blob:p.audit_authority.git_blob},p.audit));
  ck("provider-imports:"+i,eq(p.imports,target.imports)&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const d of p.imports){deps++;ck("full-dependency:"+i+":"+d,available[d]&&eq(p.direct_dependency_pins[d],available[d])&&Object.keys(p.direct_dependency_pins[d]).length===2);}
  ck("provider-full-types:"+i,eq(p.full_type,inv)&&eq(p.endpoints,inv.endpoints)&&eq(p.endpoints,a.endpoints));
  const examples=[...audit.matchAll(/^example\b/gm)].map(m=>audit.slice(m.index+7,audit.indexOf(":=",m.index+7)));
  ck("audit-example-count:"+i,examples.length===p.endpoints.length);
  for(let j=0;j<p.endpoints.length;j++){const ep=p.endpoints[j],name=ep.split(".").at(-1),start=source.indexOf("theorem "+name),at=start+8+name.length,raw=source.slice(at,source.indexOf(":=",at)),args=inv.argument_order[ep];endpointCount++;
   ck("source-raw-type:"+ep,start>=0&&raw===inv.raw_public_types[ep]);
   ck("audit-raw-type:"+ep,examples[j]===inv.raw_expanded_types[ep]);
   ck("four-maps:"+ep,inv.full_public_types[ep]===raw.trim()&&inv.full_expanded_types[ep]===raw.trim()&&inv.raw_expanded_types[ep]===raw);
   ck("caller-count:"+ep,args.length===inv.explicit_argument_counts[ep]);
   ck("audit-call:"+ep,new RegExp(":=\\s*(?:by\\s+exact\\s+)?"+esc(ep)+"\\s+"+args.map(esc).join("\\s+")+"(?:\\s|$)").test(audit));
   ck("source-audit-print:"+ep,source.includes("#print axioms "+ep)&&audit.includes("#print axioms "+ep));
  }
  const n=String(i+1).padStart(2,"0"),mp="actual-target-files/"+p.module.replaceAll(".","/");
  ck("member-roles:"+i,eq(p.member_paths,{source:mp+".lean",object:mp+".olean",audit:"original-target-inputs/"+p.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+p.module+".json",compile_receipt:"stages/"+n+"-compile.json",replay_receipt:"stages/"+n+"-replay.json",audit_receipt:"stages/"+n+"-audit.json"}));paths.push(...Object.values(p.member_paths));
  ck("three-saved-stages:"+i,p.saved_stage_records.length===3);
  for(let j=0;j<3;j++){const st=p.saved_stage_records[j],saved={...res.stages[3*i+j]};delete saved.name;
   ck("saved-stage:"+i+":"+j,eq(st,saved)&&st.module===p.module&&st.status==="PASS");
   ck("object-only-stage-deps:"+i+":"+j,eq(st.direct_dependency_bindings,Object.fromEntries(p.imports.map(d=>[d,available[d].object])))&&Object.values(st.direct_dependency_bindings).every(v=>Object.keys(v).length===2&&"bytes" in v&&"sha256" in v));
   ck("stage-success-context:"+i+":"+j,st.dependency_context_sha256===ca.dependency_context_sha256&&st.returncode===0&&!st.timed_out&&!st.interrupted&&!st.warning_seen);
  }
  ck("accepted-no-replay:"+i,a.canonical_replay_key===null&&a.old_module_builds===0&&a.old_module_replays===0&&a.canonical_verifier_invoked===false&&a.ledger_written===false);
  available[p.module]={source:pair(p.source),object:pair(p.object)};
 }

 ck("five-full-dependency-pairs",deps===5);ck("three-endpoints",endpointCount===3);
 ck("17-safe-selected-members",paths.length===17&&new Set(paths).size===17&&paths.every(s=>!s.startsWith("/")&&!s.includes("\\")&&!s.split("/").some(x=>x===".."||x===".")));
 ck("second-imports-first",eq(ca.providers[1].direct_dependency_pins[ca.providers[0].module],{source:pair(ca.providers[0].source),object:pair(ca.providers[0].object)}));
 const built=buildCase(R,C,serde,H);ck("whole-case-reconstruction",built.caseText===F[cp+"/CASE.json"]);ck("61-numeric-tokens",built.stages.number_count===61&&sb.original_numeric_token_count===61);
 const receipts=ca.providers.flatMap(x=>x.accepted_record.stage_receipts);ck("six-literal-receipt-projections",eq(sb.accepted_receipts,receipts)&&receipts.length===6&&sb.serialized_record_pins.length===6);
 for(const st of built.stages.records){const receipt=receipts.find(x=>x.name===st.name),bound=res.stage_record_bindings.find(x=>x.name===st.name);ck("receipt-hash:"+st.name,H(st.serialized).sha256===receipt.sha256&&receipt.sha256===bound.receipt_sha256&&receipt.status==="PASS");ck("receipt-document-pin:"+st.name,eq(sb.serialized_record_pins.find(x=>x.name===st.name),{name:st.name,...H(st.serialized)}));}
 for(const a of built.acceptedSerials)ck("accepted-serialization:"+a.module,eq(sb.serialized_accepted_record_pins.find(x=>x.module===a.module),{module:a.module,...H(a.serialized)}));
 ck("22-stage-fields",sb.saved_stage_record_keys.length===22&&!sb.saved_stage_record_keys.includes("name"));
 ck("literal-stage-bindings",eq(sb.bindings,res.stage_record_bindings));
 ck("literal-record-function",sb.original_record_function.text===JSON.parse(R["baseline/STAGE_RECORD_BINDINGS.json"].text).original_record_function.text&&R["runtime/prepare_next_history_gate.py"].text.includes(sb.original_record_function.text));
 ck("exact-selected-caps",eq(ia.caps,built.caps)&&ca.limits.max_selected_total_bytes===8336330&&ca.limits.max_object_bytes===3706864&&ca.limits.max_total_uncompressed_bytes===134217728);
 ck("preserved-caps",["max_metadata_bytes","max_tar_members","max_zip_members","max_total_uncompressed_bytes"].every(k=>ca.limits[k]===baseCase.limits[k]));
 ck("literal-runtime",eq(ca.runtime,baseCase.runtime)&&eq(ra.contents,JSON.parse(R["runtime/minimal-dependency-closure.json"].text))&&ca.runtime.lean_sha256===ra.contents.toolchain.lean.sha256&&ca.runtime.checker_sha256===ra.contents.toolchain.checker.sha256);
 const art=JSON.parse(F["ARTIFACT_METADATA.json"]),held=J("artifact-metadata").artifacts.find(x=>x.id===C.artifact_id);
 ck("whole-artifact-metadata",eq(art,held)&&art.workflow_run.head_sha===C.head&&art.workflow_run.id===C.run_id&&art.size_in_bytes===C.outer_bytes&&art.digest==="sha256:"+C.outer_sha256&&!art.expired);
 ck("literal-current-inventory",F["FULL_TYPE_INVENTORY.json"]===R["runtime/FULL_TYPE_INVENTORY.json"].text);
 for(const [which,path,ref] of [["receiver","receive_originals.py","baseline/receive_originals.py"],["workflow","workflow_candidate.yml.txt","baseline/workflow_candidate.yml.txt"]]){
  const d=delta[which];let forward=R[ref].text;ck(which+"-before-pin",eq(H(forward),d.before_pin));
  for(const frame of d.frames){const positions=[];let at=0;while((at=forward.indexOf(frame.before,at))>=0){positions.push(at);at+=frame.before.length;}ck(which+"-frame:"+frame.id,eq(positions,frame.positions_before)&&positions.length===frame.count);forward=forward.split(frame.before).join(frame.after);}
  ck(which+"-complete-forward",forward===F[path]&&eq(H(forward),d.after_pin));
  let inverse=F[path];for(const frame of [...d.frames].reverse())for(const at of [...frame.positions_after].reverse()){ck(which+"-inverse-window:"+frame.id+":"+at,inverse.slice(at,at+frame.after.length)===frame.after);inverse=inverse.slice(0,at)+frame.before+inverse.slice(at+frame.after.length);}
  ck(which+"-complete-inverse",inverse===R[ref].text);
 }
 ck("11-and-2-frames",delta.receiver.frames.length===11&&delta.workflow.frames.length===2);
 const blocks=s=>{const m=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,i+1<m.length?m[i+1].index:s.length)]));},oldB=blocks(R["baseline/receive_originals.py"].text),newB=blocks(F["receive_originals.py"]),literal=Object.keys(oldB).filter(k=>oldB[k]===newB[k]);
 ck("25-callable-names",Object.keys(oldB).length===25&&eq(Object.keys(oldB),Object.keys(newB)));
 ck("21-literal-callables",literal.length===21&&eq(literal,delta.callable_comparison.literal_names));
 ck("four-changed-callables",eq(Object.keys(oldB).filter(k=>oldB[k]!==newB[k]),["review_gate","publish_group","publish_batch","main"]));
 ck("literal-validator",F["validate_originals.py"]===R["baseline/validate_originals.py"].text&&H(F["validate_originals.py"]).bytes===14690);
 ck("literal-stage",F["NativeGate.stage.py.txt"]===R["baseline/NativeGate.stage.py.txt"].text&&H(F["NativeGate.stage.py.txt"]).bytes===5290&&R["runtime/prepare_next_history_gate.py"].text.includes(F["NativeGate.stage.py.txt"]));
 ck("current-plan-schema",plan.schema==="p196-one-bundle-next-two-return-frontier-receiver-plan-v1"&&plan.batch_schema==="p196-verified-one-original-next-two-return-frontier-bundle-batch-v1");
 ck("unarmed-six-fields",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 ck("current-plan-counts",plan.group_count===1&&plan.selected_module_count===2&&plan.full_endpoint_count===3&&plan.selected_member_count===17&&eq(plan.module_order,ca.providers.map(x=>x.module)));
 ck("actual-preparation-parent",plan.prepared_input_parent===C.acceptance_commit&&plan.last_known_inactive_parent===C.acceptance_commit);
 ck("workflow-binding",eq(plan.workflow_pin,H(F["workflow_candidate.yml.txt"]))&&plan.workflow_path===".github/workflows/research-serotine95-receive-next-two-return-frontier.yml");
 ck("author-exclusion",plan.source_author==="Native117 /root/native117_retry"&&contract.author===plan.source_author&&F["receive_originals.py"].includes('require(report["reviewer"] != "Native117 /root/native117_retry"'));
 ck("root-owner",plan.owner==="Root95"&&plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 ck("previous-workflow-forbidden",plan.forbidden_active_workflows.length===basePlan.forbidden_active_workflows.length+1&&basePlan.forbidden_active_workflows.every(x=>plan.forbidden_active_workflows.includes(x))&&plan.forbidden_active_workflows.includes(basePlan.workflow_path));
 ck("contract-program-pins",eq(contract.receiver_pin,H(F["receive_originals.py"]))&&eq(contract.validator_pin,H(F["validate_originals.py"]))&&eq(contract.workflow_pin,H(F["workflow_candidate.yml.txt"]))&&eq(contract.prepared_plan_pin,H(F["RECEIVE_PLAN.json"])));
 ck("contract-controls",contract.reviewed_source_commit===null&&contract.two_distinct_non_author_reviewers_required&&contract.report_schema==="p196-one-bundle-next-two-return-frontier-receiver-control-review-v1"&&contract.report_directory===C.preparation_prefix+"/control-reviews/");
 ck("current-original-only",F["receive_originals.py"].includes("ORIGINAL_IDS = ((52415921890, 18101220754),)")&&!F["receive_originals.py"].includes("52400079200")&&!F["receive_originals.py"].includes("18091964947"));
 ck("current-paths",F["receive_originals.py"].includes(C.preparation_prefix)&&plan.output_prefix===C.output_prefix&&F["receive_originals.py"].includes('case["output_prefix"] == config["output_prefix"] + "/" + case["case_id"]')&&ca.output_prefix===plan.output_prefix+"/"+ca.case_id&&!F["receive_originals.py"].includes("return-frontier-five"));
 ck("six-activation-fields-literal",F["receive_originals.py"].includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 ck("additive-git-only",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"native117-next2-receiver-author-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,scope:{modules:2,endpoints:3,receipts:6,members:17,historical:138},execution:{receiver:0,validator:0,original:0,transcript_parser:0,archive:0,native:0,old_author_or_review_suites:0}};
}
module.exports={run};
