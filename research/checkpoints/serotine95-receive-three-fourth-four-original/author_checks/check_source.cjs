"use strict";
function verify(I,H){
 const checks=[]; const check=(id,pass,detail=null)=>checks.push({id,pass:!!pass,...(detail===null?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(raw,p)=>eq(H(raw),p);
 const pair=p=>({bytes:p.bytes,sha256:p.sha256});
 const refs=Object.fromEntries(I.references.map(r=>[r.role,r]));
 for(const r of I.references)check("reference/"+r.role,pin(r.content,{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const f=I.files,C=I.constants,R=JSON.parse(refs.result.content),U=JSON.parse(refs["runtime:PROVIDER_UNION126.json"].content);
 const casePath="cases/run-"+C.run_id+"/CASE.json",caseData=JSON.parse(f[casePath]),P=JSON.parse(f["RECEIVE_PLAN.json"]),A=JSON.parse(f["INPUT_AUTHORITY.json"]),D=JSON.parse(f["CONTROL_DELTA.json"]),T=JSON.parse(f["STAGE_RECORD_BINDINGS.json"]),K=JSON.parse(f["REVIEW_CONTRACT.json"]),M=JSON.parse(f["CORE_MANIFEST.json"]);
 const receiver=f["receive_originals.py"],validator=f["validate_originals.py"],workflow=f["workflow_candidate.yml.txt"],stage=f["NativeGate.stage.py.txt"];
 const scope=JSON.parse(refs.scope.content),metadata=JSON.parse(f["ARTIFACT_METADATA.json"]),artifact=metadata.complete_api_result.artifacts.find(a=>a.id===caseData.original.artifact_id);
 function frames(text,list,reverse=false){
  for(const [i,x] of (reverse?[...list].reverse():list).entries()){
   const from=reverse?x.after:x.before,to=reverse?x.before:x.after;
   const n=text.split(from).length-1;check((reverse?"inverse/":"forward/")+from.slice(0,45)+"/"+i,n===x.count);
   if(n!==x.count)throw Error("Frame count");text=text.split(from).join(to);
  }return text;
 }
 check("receiver/full-forward",frames(refs["baseline:receive_originals.py"].content,D.receiver_frames)===receiver);
 check("receiver/full-inverse",frames(receiver,D.receiver_frames,true)===refs["baseline:receive_originals.py"].content);
 check("workflow/full-forward",frames(refs["baseline:workflow_candidate.yml.txt"].content,D.workflow_frames)===workflow);
 check("workflow/full-inverse",frames(workflow,D.workflow_frames,true)===refs["baseline:workflow_candidate.yml.txt"].content);
 function blocks(s){const matches=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];return Object.fromEntries(matches.map((m,i)=>[m[1],s.slice(m.index,matches[i+1]?.index??s.indexOf('if __name__ == "__main__":'))]));}
 const before=blocks(refs["baseline:receive_originals.py"].content),after=blocks(receiver);
 check("receiver/callable-set",eq(Object.keys(before),Object.keys(after))&&Object.keys(after).length===26);
 for(const n of D.literal_callable_names)check("receiver/literal/"+n,before[n]===after[n]);
 check("receiver/changed-boundary",eq(Object.keys(before).filter(k=>before[k]!==after[k]),["review_gate","publish_group","publish_batch","main"]));
 check("validator/literal",validator===refs["baseline:validate_originals.py"].content&&H(validator).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
 check("stage/literal",stage===refs["baseline:NativeGate.stage.py.txt"].content&&H(stage).bytes===5290&&refs["runtime:prepare_next_history_gate.py"].content.includes(stage));
 check("stage/producer-serializer",refs["runtime:prepare_next_history_gate.py"].content.includes(T.original_record_function.text)&&pin(T.original_record_function.text,T.original_record_function.pin));
 check("baseline/distinct-non-author-controls",["baseline:control:root","baseline:control:v1"].every(r=>{const q=JSON.parse(refs[r].content);return q.source_commit===C.baseline_core&&q.status==="PASS"&&q.checks_failed===0&&q.reviewer!=="Native117 /root/native117_retry";}));
 check("baseline/control-programs",["baseline:control:root","baseline:control:v1"].every(r=>{const q=JSON.parse(refs[r].content);return q.receiver_sha256===H(refs["baseline:receive_originals.py"].content).sha256&&q.validator_sha256===H(validator).sha256;}));
 check("original/identity",eq(R.identity,{run_id:C.run_id,job_id:C.job_id,run_attempt:1,head:C.head}));
 check("original/success",R.status==="TRANSCRIPT_VALID_FULL_NATIVE_RESULT"&&R.transcript_valid===true&&R.full_cohort_native_acceptance===true&&R.checks_failed===0&&R.checks_passed===354);
 check("original/counts",eq(R.fixed_counts,{modules:3,endpoints:7,native_stages:9,retained_providers:126,prospective_modules:129})&&R.native_stage_count===9&&R.accepted_module_count===3&&R.accepted_endpoint_count===7);
 check("original/no-unaccepted",["failed","incomplete_unaccepted","unattempted"].every(k=>R.partition[k].length===0));
 check("original/closed-external-latches",caseData.original_terminal_latch==="CLOSED_SPENT1"&&caseData.saved_parser_latch==="CLOSED_SPENT1"&&caseData.original_parser_entry_accounting.original_acquisitions===1&&caseData.original_parser_entry_accounting.wrapper_entries===1&&caseData.original_parser_entry_accounting.generic_validator_entries===1);
 check("original/root-external-accounting",metadata.original_requests===1&&metadata.wrapper_invocations===1&&metadata.generic_invocations===1&&metadata.original_parser_closed===true&&metadata.archive_requests===0);
 check("original/pure-result-accounting-distinct",R.original_endpoint_requests===0&&R.actual_original_invocation_claimed_by_this_source===false&&A.original_parser_entry_accounting.external_owner==="Root95");
 check("archive/metadata-identity",!!artifact&&artifact.workflow_run.id===C.run_id&&artifact.workflow_run.head_sha===C.head&&artifact.name===caseData.original.artifact_name&&artifact.expired===false);
 check("archive/outer-pins",artifact.size_in_bytes===caseData.original.zip_bytes&&artifact.digest==="sha256:"+caseData.original.zip_sha256);
 check("archive/inner-pins",caseData.original.tar_member===R.original_inner_bundle.member&&caseData.original.tar_bytes===R.original_inner_bundle.bytes&&caseData.original.tar_sha256===R.original_inner_bundle.sha256);
 check("archive/latch-unrequested",caseData.archive_latch.owner==="Root95"&&caseData.archive_latch.state==="UNREQUESTED0"&&caseData.archive_latch.requests===0&&caseData.archive_latch.maximum_requests===1);
 check("archive/latch-document-current",caseData.archive_latch.evidence.includes(String(C.run_id))&&caseData.archive_latch.evidence.includes(String(artifact.id))&&!caseData.archive_latch.evidence.includes("52323865770"));

 check("scope/whole-actual-bytes",f["cases/run-"+C.run_id+"/ORIGINAL_SCOPE.json"]===refs.scope.content&&pin(refs.scope.content,caseData.original_scope_pin)&&eq(caseData.original_scope,scope));
 check("scope/exact-target-order",eq(caseData.providers.map(p=>p.module),R.partition.accepted)&&eq(P.module_order,R.partition.accepted)&&eq(scope.targets.map(p=>p.module),P.module_order));
 check("scope/exact-3-7-9",caseData.providers.length===3&&caseData.providers.reduce((n,p)=>n+p.endpoints.length,0)===7&&P.selected_module_count===3&&P.full_endpoint_count===7&&T.serialized_record_pins.length===9);
 check("scope/full-cohort",caseData.full_cohort_acceptance_present===true&&caseData.original_conclusion==="success"&&eq(caseData.original_partition,R.partition));
 check("context/126-252",caseData.original_old_module_count===126&&U.provider_count===126&&U.source_object_files===252&&A.old_module_count===126);
 check("context/whole-map",eq(caseData.expected_old_objects,R.complete_expected_old_objects)&&Object.keys(caseData.expected_old_objects).length===126);
 check("context/union-pin",pin(refs["runtime:PROVIDER_UNION126.json"].content,R.provider_union_pin)&&eq(A.existing_provider_union.pin,R.provider_union_pin));
 for(const p of U.providers)check("context/old-object/"+p.module,eq(pair(p.object),R.complete_expected_old_objects[p.module]));
 check("context/hash",caseData.dependency_context_sha256===R.accepted_authority[0].dependency_context_sha256&&R.accepted_authority.every(a=>a.dependency_context_sha256===caseData.dependency_context_sha256));
 check("source/controller-pin",pin(refs["runtime:prepare_next_history_gate.py"].content,R.accepted_authority[0].source_controller_pin)&&caseData.original_source_packet_commit===C.source_core);
 check("source/no-accepted-body-intake",A.opaque_body_reads===0&&A.original_log_body_read===false&&A.original_parser_invocations===0&&A.native_processes===0&&A.accepted_proof_replays===0&&A.ref_mutations===0);
 const available=Object.fromEntries(U.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 const hashes=Object.fromEntries(caseData.providers.map(p=>[p.module,p.source.sha256]));
 const memberNames=Object.values(caseData.shared_member_paths);
 let known=0,epCount=0;
 function pyJson(value,level=0){
  const ascii=s=>JSON.stringify(s).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0")),indent=n=>" ".repeat(n*2);
  if(value===null)return"null";if(typeof value==="string")return ascii(value);if(typeof value==="boolean")return value?"true":"false";if(typeof value==="number"){if(!Number.isFinite(value))throw Error("Nonfinite");return JSON.stringify(value);}
  if(Array.isArray(value))return value.length?"[\n"+value.map(v=>indent(level+1)+pyJson(v,level+1)).join(",\n")+"\n"+indent(level)+"]":"[]";
  const keys=Object.keys(value).sort();return keys.length?"{\n"+keys.map(k=>indent(level+1)+ascii(k)+": "+pyJson(value[k],level+1)).join(",\n")+"\n"+indent(level)+"}":"{}";
 }
 for(let i=0;i<caseData.providers.length;i++){
  const p=caseData.providers[i],a=R.accepted_authority[i],short=p.module.split(".").pop()+".lean.txt",id="provider/"+(i+1),src=f["cases/run-"+C.run_id+"/sources/"+short],aud=f["cases/run-"+C.run_id+"/audits/"+short],record=p.accepted_record;
  check(id+"/position",p.original_target_index===i+1&&a.module===p.module&&record.module===p.module);
  check(id+"/source-origin",eq(p.source_authority,a.source_origin)&&pin(src,p.source)&&src===refs["source:"+p.module].content);
  check(id+"/audit-origin",eq(p.audit_authority,a.audit_origin)&&pin(aud,p.audit)&&aud===refs["audit:"+p.module].content);
  check(id+"/accepted-record",eq(record,R.accepted[i])&&eq(record,a.accepted_record)&&eq(record,caseData.original_accepted_records[i]));
  check(id+"/source-object",record.source_commit===C.head&&record.original_source_packet_commit===C.source_core&&record.source_sha256===p.source.sha256&&record.source_bytes===p.source.bytes&&eq(record.object,p.object));
  check(id+"/standalone-authority",record.status==="STANDALONE_ACCEPTED_MODULE"&&p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&record.trace===null&&record.canonical_replay_key===null&&!record.canonical_verifier_invoked&&!record.ledger_written);
  check(id+"/no-old-replay",record.old_module_builds===0&&record.old_module_replays===0&&record.old_mathematical_credit===0);
  const imports=[...src.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]);check(id+"/imports",eq(imports,p.imports)&&eq(imports,a.imports)&&imports.every(d=>available[d]));
  check(id+"/direct-pairs",eq(p.direct_dependency_pins,Object.fromEntries(imports.map(d=>[d,available[d]]))));
  check(id+"/full-api-inventory",eq(p.full_type,a.full_type_inventory)&&eq(record.endpoints,p.endpoints)&&eq(p.endpoints,p.full_type.endpoints)&&record.explicit_imported_types===p.endpoints.length);
  for(const ep of p.endpoints){
   epCount++;const name=ep.split(".").pop(),mark="theorem "+name,at=src.indexOf(mark);const raw=at<0?null:src.slice(at+mark.length,src.indexOf(":=",at+mark.length));
   check(id+"/raw-type/"+name,raw===p.full_type.raw_public_types[ep]&&raw===p.full_type.raw_expanded_types[ep]);
   check(id+"/full-type/"+name,typeof raw==="string"&&raw.trim()===p.full_type.full_public_types[ep]&&raw.trim()===p.full_type.full_expanded_types[ep]);
   check(id+"/full-audit/"+name,aud.includes("example"+raw)&&aud.includes("exact "+ep+" "+p.full_type.argument_order[ep].join(" ")));
   check(id+"/prints/"+name,src.includes("#print axioms "+ep)&&aud.includes("#print axioms "+ep));
   const axioms=record.observed_axioms[ep];check(id+"/axioms/"+name,Array.isArray(axioms)&&new Set(axioms).size===axioms.length&&axioms.every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
  }
  const expectedBefore=Object.fromEntries(caseData.providers.map((q,j)=>[q.module,j<i?q.object:null])),expectedAfter={...expectedBefore,[p.module]:p.object};
  for(let j=0;j<3;j++){
   const kind=["compile","replay","audit"][j],name=String(i+1).padStart(2,"0")+"-"+kind,s=p.saved_stage_records[j],r=record.stage_receipts[j],original=a.original_stage_records[j],{name:ignored,...rawRecord}=original,pinExpected=T.serialized_record_pins.find(x=>x.name===name);
   const raw=pyJson(s)+"\n",h=H(raw);known+=h.bytes;
   check(id+"/"+kind+"/exact-saved",eq(s,rawRecord)&&s.module===p.module&&s.kind===kind&&original.name===name);
   check(id+"/"+kind+"/receipt",h.sha256===r.sha256&&r.name===name&&r.status==="PASS"&&eq(h,pairPin(pinExpected))&&R.stage_record_bindings.find(x=>x.name===name).receipt_sha256===h.sha256);
   check(id+"/"+kind+"/success",s.status==="PASS"&&s.returncode===0&&!s.timed_out&&!s.interrupted&&!s.warning_seen&&s.failure===null);
   check(id+"/"+kind+"/all-source-maps",eq(s.source_hashes_before,hashes)&&eq(s.source_hashes_after,hashes));
   check(id+"/"+kind+"/all-object-maps",eq(s.object_hashes_before,j===0?expectedBefore:expectedAfter)&&eq(s.object_hashes_after,expectedAfter));
   check(id+"/"+kind+"/context",s.dependency_context_sha256===caseData.dependency_context_sha256&&eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available[d].object]))));
   const lean=s.environment.LEAN_SYSROOT+"/bin/lean",checker=record.checker.path,mp=p.module.replaceAll(".","/");
   const command=kind==="compile"?[lean,...caseData.runtime.flags,"-o",mp+".olean",mp+".lean"]:kind==="replay"?[checker,"-v",p.module]:[lean,...caseData.runtime.flags,"ImportedAudit"+(i+1)+".lean"];
   check(id+"/"+kind+"/command",eq(s.command,command)&&s.cwd===caseData.runtime.context_path&&record.checker.sha256===caseData.runtime.checker_sha256);
   check(id+"/"+kind+"/bounds",s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&["elapsed_seconds","aggregate_wall_seconds"].every(k=>Number.isFinite(s[k])&&s[k]>=0&&s[k]<=1200));
   memberNames.push(p.member_paths[kind+"_receipt"]);
  }
  check(id+"/seven-member-paths",Object.keys(p.member_paths).length===7&&p.member_paths.source==="actual-target-files/"+p.module.replaceAll(".","/")+".lean"&&p.member_paths.object==="actual-target-files/"+p.module.replaceAll(".","/")+".olean"&&p.member_paths.audit==="original-target-inputs/"+p.module+"/audit.lean.txt"&&p.member_paths.accepted_record==="accepted-modules/"+p.module+".json");
  memberNames.push(p.member_paths.source,p.member_paths.audit,p.member_paths.object,p.member_paths.accepted_record);
  const acceptedPin=H(pyJson(record)+"\n");check(id+"/accepted-serialization",eq(acceptedPin,pairPin(T.serialized_accepted_record_pins.find(x=>x.module===p.module))));
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+acceptedPin.bytes;
  available[p.module]={source:pair(p.source),object:p.object};
 }
 function pairPin(p){return{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}

 check("members/24-unique",memberNames.length===24&&new Set(memberNames).size===24&&caseData.selected_member_count===24&&P.selected_member_count===24);
 check("endpoints/7",epCount===7);
 check("caps/known-bytes",known===A.caps.known_selected_nonshared_bytes&&known===5899934);
 check("caps/exact-selected-bound",caseData.limits.max_selected_total_bytes===known+3*1048576&&caseData.limits.max_selected_total_bytes===9045662&&A.caps.conservative_selected_total_bound===9045662);
 check("caps/object-maximum",caseData.limits.max_object_bytes===2942704&&Math.max(...caseData.providers.map(p=>p.object.bytes))===2942704);
 check("caps/exact-archives",caseData.limits.max_zip_bytes===artifact.size_in_bytes&&caseData.limits.max_tar_gzip_bytes===R.original_inner_bundle.bytes&&caseData.limits.max_zip_uncompressed_bytes===R.original_inner_bundle.bytes);
 check("caps/unchanged-safety",caseData.limits.max_metadata_bytes===1048576&&caseData.limits.max_tar_members===4096&&caseData.limits.max_zip_members===32&&caseData.limits.max_total_uncompressed_bytes===134217728);
 check("plan/unarmed",P.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>P[k]===null));
 check("plan/actual-parent",P.prepared_input_parent===C.parent&&P.last_known_inactive_parent===C.parent&&M.parent===C.parent);
 check("plan/current-schemas",P.schema==="p196-one-bundle-three-fourth-four-receiver-plan-v1"&&K.report_schema==="p196-one-bundle-three-fourth-four-receiver-control-review-v1"&&receiver.includes('"'+P.schema+'"')&&receiver.includes('"'+K.report_schema+'"'));
 check("plan/current-prefixes",receiver.includes('PREFIX = "'+C.prefix+'"')&&P.output_prefix===C.output_prefix&&caseData.output_prefix===C.output_prefix+"/run-"+C.run_id&&K.report_directory===C.prefix+"/control-reviews/");
 check("plan/current-original-whitelist",receiver.includes("ORIGINAL_IDS = (("+C.run_id+", "+artifact.id+"),)")&&!receiver.includes("52323865770")&&!receiver.includes("18063705293"));
 check("receipts/per-module-regression",receiver.split("3 * len(verified)").length-1===2&&receiver.includes('"original_stage_receipts": 9,\n        "received_original_requests": 1,'));
 check("review/non-author-gate",receiver.includes('report["reviewer"] != "Native117 /root/native117_retry"')&&receiver.includes('require(len(reviewers) == 2')&&K.two_distinct_non_author_reviewers_required===true);
 check("transport/single-request",P.original_download_limit===1&&P.per_original_download_limit===1&&P.automatic_retry===false&&receiver.split('with api("actions/artifacts/" + str(original["artifact_id"]) + "/zip"').length-1===1);
 check("transport/no-ref-or-proof",P.forbidden_ref_mutation===true&&P.native_processes===0&&P.accepted_proof_replays===0&&eq(P.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 check("workflow/current-prefix",workflow.split(C.prefix).length-1===4&&!workflow.includes(C.baseline_prefix)&&workflow.includes("actions: read")&&workflow.includes("contents: write")&&workflow.includes("cancel-in-progress: false"));
 check("workflow/inactive-copy",P.workflow_path===".github/workflows/research-serotine95-receive-three-fourth-four.yml"&&!Object.keys(f).some(p=>p.startsWith(".github/")));
 check("workflow/old-receiver-blocked",P.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-four-clock-repair.yml")&&eq(P.forbidden_active_workflows,K.forbidden_active_workflows));
 for(const[path,p]of Object.entries(P.input_pins))check("input-pin/"+path,typeof f[path]==="string"&&pin(f[path],p));
 check("input-pin/complete-12",Object.keys(P.input_pins).length===12);
 check("case-pin",P.cases.length===1&&P.cases[0].path===casePath&&pin(f[casePath],P.cases[0].pin));
 check("review/complete-program-pins",pin(receiver,K.receiver_pin)&&pin(validator,K.validator_pin)&&pin(workflow,K.workflow_pin)&&pin(f["RECEIVE_PLAN.json"],K.prepared_plan_pin));
 for(const[path,p]of Object.entries(M.files))check("manifest/"+path,typeof f[path]==="string"&&pin(f[path],p));
 check("manifest/complete",Object.keys(M.files).length===Object.keys(f).length-1&&M.self_excluded===true);
 const tree=I.current_metadata.actual_tree.tree;
 check("actual/source-parent",I.current_metadata.commit.parents.length===1&&I.current_metadata.commit.parents[0].sha===C.parent);
 for(const[path,raw]of Object.entries(f)){const leaf=tree.find(e=>e.path===path),h=H(raw);check("actual-leaf/"+path,leaf?.type==="blob"&&leaf.mode==="100644"&&leaf.size===h.bytes&&leaf.sha===h.git_blob);}
 check("actual/whole-source-count",tree.filter(e=>e.type==="blob").length===Object.keys(f).length);
 check("qualification/no-pool-promotion",A.selected_provider_append_performed===false&&A.prospective_import_provider_count===129&&A.qualification.includes("No accepted object custody is claimed"));
 return {schema:"p196-three-fourth-four-receiver-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,operations:{native:0,original:0,parser:0,archive:0,opaque_body_reads:0,ref_mutations:0}};
}
module.exports={verify};
