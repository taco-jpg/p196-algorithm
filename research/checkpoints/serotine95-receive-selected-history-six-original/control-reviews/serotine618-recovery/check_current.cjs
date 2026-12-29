"use strict";
const {H}=require("./hash_runtime.cjs");
const S=require("./serialization.cjs");
const impl=function check(I,H,S){
 const rows=[],ok=(name,v)=>rows.push({name,passed:!!v}),canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}",eq=(a,b)=>canon(a)===canon(b),J=p=>JSON.parse(I.F[p]),Q=k=>JSON.parse(I.R[k]);
 for(const p of I.currentPins)ok("whole current file "+p.path,eq(H(I.F[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 for(const p of I.referencePins)ok("whole original reference "+p.key,eq(H(I.R[p.key]),p.pin));
 const plan=J("RECEIVE_PLAN.json"),contract=J("binding/REVIEW_CONTRACT.json"),binding=J("binding/ACTUAL_SOURCE_BINDING.json"),delta=J("CONTROL_DELTA.json"),cd=J("CASE_CONSTRUCTION_DELTA.json"),res=Q("result"),c=J("cases/run-52449463788/CASE.json"),scope=Q("actual-frozen-scope"),union=Q("runtime/PROVIDER_UNION141.json"),full=J("FULL_TYPE_INVENTORY.json"),stagePins=J("STAGE_RECORD_BINDINGS.json"),ia=J("INPUT_AUTHORITY.json"),prep=J("PREPARATION_SCOPE.json"),prior=Q("baseline/current-distinct-control");
 ok("actual source root and subtree",binding.source_commit===I.sourceMeta.sha&&binding.source_tree===I.sourceMeta.tree.sha&&binding.preparation_subtree===I.sourceSubtree);
 ok("actual current source cardinality",binding.core_file_count===46&&I.sourceLeaves.length===46&&binding.files.length===46);
 for(const p of binding.files){const a=I.sourceLeaves.find(x=>x.path===p.path);ok("actual source leaf "+p.path,!!a&&a.mode==="100644"&&a.sha===p.git_blob&&a.size===p.bytes&&eq(H(I.F[p.path]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));}
 ok("historical control only reused for literals",prior.status==="PASS"&&prior.checks_failed===0&&prior.source_commit===delta.baseline_source&&prior.receiver_sha256===H(I.R["baseline/receive_originals.py"]).sha256&&prior.validator_sha256===H(I.R["baseline/validate_originals.py"]).sha256);
 for(const [name,section,before,after]of [["receiver",delta.receiver,I.R["baseline/receive_originals.py"],I.F["receive_originals.py"]],["workflow",delta.workflow,I.R["baseline/workflow_candidate.yml.txt"],I.F["workflow_candidate.yml.txt"]],["constructor",cd,I.R["baseline/construction/build_case.cjs"],I.F["construction/build_case.cjs"]]]){
  let s=before;for(const f of section.frames){ok(name+" forward frame "+f.id,s.split(f.before).length-1===f.count);s=s.split(f.before).join(f.after);}ok(name+" complete forward",s===after);
  let back=after;for(const f of section.frames.slice().reverse()){ok(name+" inverse frame "+f.id,back.split(f.after).length-1===f.count);back=back.split(f.after).join(f.before);}ok(name+" complete inverse",back===before);
 }
 ok("exact frame inventory",delta.receiver.frames.length===11&&delta.workflow.frames.length===2&&cd.frames.length===3);
 for(const p of ["validate_originals.py","NativeGate.stage.py.txt","construction/serialization.cjs"])ok("literal inherited "+p,I.F[p]===I.R["baseline/"+p]);
 ok("producer stage and record exact",I.R["runtime/controller"].includes(I.F["NativeGate.stage.py.txt"])&&I.R["runtime/controller"].includes(stagePins.original_record_function.text)&&eq(H(stagePins.original_record_function.text),stagePins.original_record_function.pin));
 ok("plan inactive",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
 ok("current source bound contract",contract.reviewed_source_commit===I.sourceMeta.sha&&contract.report_schema==="p196-one-bundle-selected-history-six-receiver-control-review-v1"&&contract.author==="recovery-independent /root/receiver_review"&&contract.two_distinct_non_author_reviewers_required===true);
 for(const [key,path]of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"]])ok("current contract pin "+key,eq(contract[key],H(I.F[path])));
 for(const [path,pin]of Object.entries(plan.input_pins))ok("plan full input "+path,eq(pin,H(I.F[path])));
 const workflowNames=new Set(I.workflows.map(x=>".github/workflows/"+x.path));
 ok("current and conflicting workflows absent",!workflowNames.has(plan.workflow_path)&&plan.forbidden_active_workflows.every(x=>!workflowNames.has(x)));
 ok("six activation fields exact",eq(delta.unchanged_six_activation_fields,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
 ok("fixed original identity",eq(res.identity,{head:"c9abd32628607fbbf39b015ea4c280e31d41c06b",run_id:52449463788,job_id:162251725975,run_attempt:1})&&c.original.head===res.identity.head&&c.original.run_id===res.identity.run_id&&c.original.job_id===res.identity.job_id&&c.original.run_attempt===1&&c.original.artifact_id===18114422655);
 ok("saved acceptance exact",res.transcript_valid===true&&res.checks_passed===703&&res.checks_failed===0&&res.accepted_module_count===6&&res.accepted_endpoint_count===11&&res.full_cohort_native_acceptance===false&&res.original_job_conclusion==="failure");
 ok("partial partition retained",eq(c.original_partition,res.partition)&&eq(ia.formal_result.partition,res.partition)&&c.original_conclusion==="failure"&&c.full_cohort_acceptance_present===false&&res.partition.failed.length===1&&res.partition.unattempted.length===1);
 ok("selected first six only",eq(plan.module_order,res.verified_accepted_modules)&&eq(c.providers.map(p=>p.module),res.verified_accepted_modules)&&eq(scope.targets.slice(0,6).map(t=>t.module),res.verified_accepted_modules)&&scope.targets.length===8);
 ok("all original scope and type maps literal",I.F["cases/run-52449463788/ORIGINAL_SCOPE.json"]===I.R["actual-frozen-scope"]&&I.F["FULL_TYPE_INVENTORY.json"]===I.R["runtime/FULL_TYPE_INVENTORY.json"]&&eq(c.original_scope,scope)&&full.modules.length===8&&full.modules.reduce((n,p)=>n+p.endpoints.length,0)===19);
 ok("six eleven eighteen fortyfive scope",plan.group_count===1&&plan.selected_module_count===6&&plan.full_endpoint_count===11&&plan.selected_member_count===45&&c.selected_member_count===45);
 ok("one exact case pin",plan.cases.length===1&&eq(plan.cases[0].pin,H(I.F["cases/run-52449463788/CASE.json"])));
 ok("exact141 objects",union.providers.length===141&&eq(c.expected_old_objects,res.complete_expected_old_objects)&&eq(c.expected_old_objects,Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]))));
 ok("141 actual context distinct global snapshot",c.original_old_module_count===141&&ia.original_old_module_count===141&&ia.prospective_received_provider_count===147&&ia.global_reusable_provider_count===144&&ia.prospective_global_after_custody_admission===150);
 ok("single current archive latch",c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&c.archive_latch.owner==="Root95"&&plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false);
 ok("prior original and archive latches closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&prep.prior_R202_receiving.state==="CLOSED_SPENT1");
 const allStages=S.stageRecords(I.R.result),selected=allStages.records.filter(x=>res.verified_accepted_modules.includes(x.record.module)),caseNums=S.parseNumbers(I.F["cases/run-52449463788/CASE.json"]).numbers,caseMap=new Map(caseNums.map(x=>[JSON.stringify(x.path),x.token]));
 ok("eighteen complete PASS records",selected.length===18&&selected.every(x=>x.record.status==="PASS")&&selected.reduce((n,x)=>n+x.numbers.length,0)===246&&stagePins.original_numeric_token_count===246);
 ok("failed seventh excluded from current receipts",allStages.records.some(x=>x.name==="07-compile"&&x.record.status!=="PASS")&&!selected.some(x=>x.name==="07-compile")&&stagePins.unselected_failed_stage==="07-compile");
 const available=Object.fromEntries(union.providers.map(p=>[p.module,{source:{bytes:p.source.bytes,sha256:p.source.sha256},object:{bytes:p.object.bytes,sha256:p.object.sha256}}])),selectedNames=new Set(res.verified_accepted_modules),interfaces=[],members=new Set(Object.values(c.shared_member_paths));let edges=0,internal=0,known=0;
 for(let i=0;i<c.providers.length;i++){
  const p=c.providers[i],t=scope.targets[i],a=res.accepted[i],short=p.module.split(".").at(-1),source=I.F["cases/run-52449463788/sources/"+short+".lean.txt"],audit=I.F["cases/run-52449463788/audits/"+short+".lean.txt"],type=full.modules.find(x=>x.module===p.module),stages=selected.filter(x=>x.record.module===p.module);
  ok(p.module+"/actual accepted record",eq(p.accepted_record,a)&&a.module===p.module&&a.status==="STANDALONE_ACCEPTED_MODULE"&&a.source_commit===c.original.head&&a.original_source_packet_commit===c.original_source_packet_commit);
  ok(p.module+"/source audit and whole origin pins",eq(H(source),p.source)&&eq(H(audit),p.audit)&&source===I.R["target"+(i+1)+"/source"]&&audit===I.R["target"+(i+1)+"/audit"]);
  ok(p.module+"/source object record",a.source_bytes===p.source.bytes&&a.source_sha256===p.source.sha256&&eq(a.object,p.object)&&a.dependency_context_sha256===c.dependency_context_sha256);
  ok(p.module+"/all interface maps literal",eq(p.full_type,type)&&eq(p.full_type,res.full_type_inventory.modules.find(x=>x.module===p.module))&&eq(p.endpoints,a.endpoints));
  const pub=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],ex=[...audit.matchAll(/^example\b/gm)];
  ok(p.module+"/declaration and example inventories",eq(pub.map(x=>p.module+"."+x[1]),p.endpoints)&&ex.length===p.endpoints.length);
  for(let j=0;j<p.endpoints.length;j++){
   const ep=p.endpoints[j],raw=source.slice(pub[j].index+pub[j][0].length,source.indexOf(":=",pub[j].index)),exp=audit.slice(ex[j].index+ex[j][0].length,audit.indexOf(":=",ex[j].index)),args=type.argument_order[ep],vec=typeof args==="string"?args.trim().split(/\s+/):args;
   ok(ep+"/exact full raw public audit types",raw===type.raw_public_types[ep]&&exp===type.raw_expanded_types[ep]&&raw.trim()===type.full_public_types[ep]&&exp.trim()===type.full_expanded_types[ep]&&raw.trim()===exp.trim());
   ok(ep+"/complete ordered caller",vec.length===type.explicit_argument_counts[ep]&&audit.replace(/\s+/g," ").includes("exact "+ep+" "+vec.join(" ")));
   ok(ep+"/standard accepted axioms",Array.isArray(a.observed_axioms[ep])&&a.observed_axioms[ep].every(x=>["propext","Classical.choice","Quot.sound"].includes(x))&&new Set(a.observed_axioms[ep]).size===a.observed_axioms[ep].length);
   interfaces.push({module:p.module,endpoint:ep,raw_public:H(raw),raw_expanded:H(exp),argument_order:vec,explicit_argument_count:vec.length});
  }
  ok(p.module+"/original import order",eq((source.match(/^import .+$/gm)||[]).map(x=>x.slice(7)),p.imports)&&eq(p.imports,t.imports));
  ok(p.module+"/full dependency pairs",eq(Object.keys(p.direct_dependency_pins).sort(),p.imports.slice().sort())&&p.imports.every(dep=>eq(p.direct_dependency_pins[dep],available[dep])));
  edges+=p.imports.length;internal+=p.imports.filter(x=>selectedNames.has(x)).length;
  for(const [role,path]of Object.entries(p.member_paths)){if(members.has(path))throw Error("duplicate member");members.add(path);ok(p.module+"/member "+role,!path.startsWith("/")&&!path.split("/").includes("..")&&!path.includes("\\")&&!path.includes("\0"));}
  ok(p.module+"/seven member roles",Object.keys(p.member_paths).length===7&&p.original_target_index===i+1);
  ok(p.module+"/three saved stage bodies",stages.length===3&&eq(p.saved_stage_records,stages.map(x=>x.record)));
  for(let j=0;j<stages.length;j++){
   const st=stages[j],pin=H(st.serialized),receipt=a.stage_receipts[j],expectedName=String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][j];
   ok(st.name+"/exact saved receipt hash",st.name===expectedName&&receipt.name===expectedName&&receipt.status==="PASS"&&pin.sha256===receipt.sha256&&eq(stagePins.serialized_record_pins.find(x=>x.name===st.name),{name:st.name,...pin}));
   ok(st.name+"/numeric tokens through CASE",st.numbers.every(n=>caseMap.get(JSON.stringify(["providers",i,"saved_stage_records",j,...n.path]))===n.token));
   ok(st.name+"/complete direct objects",eq(st.record.direct_dependency_bindings,Object.fromEntries(p.imports.map(dep=>[dep,available[dep].object]))));
   ok(st.name+"/complete original source map",eq(st.record.source_hashes_before,Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256])))&&eq(st.record.source_hashes_before,st.record.source_hashes_after));
   ok(st.name+"/clean accepted stage flags",st.record.returncode===0&&st.record.failure===null&&st.record.warning_seen===false&&st.record.timed_out===false&&st.record.interrupted===false);
   known+=pin.bytes;
  }
  const ar=H(S.pyDump(a));ok(p.module+"/complete accepted record serialization",eq(stagePins.serialized_accepted_record_pins.find(x=>x.module===p.module),{module:p.module,...ar}));
  known+=p.source.bytes+p.audit.bytes+p.object.bytes+ar.bytes;available[p.module]={source:{bytes:p.source.bytes,sha256:p.source.sha256},object:p.object};
 }
 ok("twelve complete dependency pairs five internal",edges===12&&internal===5);
 ok("eleven complete interfaces fortyfive unique members",interfaces.length===11&&members.size===45);
 ok("exact selected cap arithmetic",known===13851341&&c.limits.max_selected_total_bytes===known+3*1048576&&c.limits.max_object_bytes===4453568&&c.limits.max_total_uncompressed_bytes===134217728);
 const artifact=Q("artifact_catalog").artifacts.find(x=>x.id===18114422655);
 ok("exact ZIP and inner caps",c.original.zip_bytes===14252742&&c.original.tar_bytes===14321732&&artifact.digest==="sha256:"+c.original.zip_sha256&&artifact.size_in_bytes===c.original.zip_bytes&&eq(res.original_inner_bundle,{member:c.original.tar_member,bytes:c.original.tar_bytes,sha256:c.original.tar_sha256,mode:"standalone"}));
 ok("input authority mirrors full original",eq(ia.expected_old_objects,c.expected_old_objects)&&eq(ia.verified_accepted_modules,res.verified_accepted_modules)&&eq(ia.selected_artifact,artifact));
 ok("separate pure-review operations",plan.native_processes===0&&plan.accepted_proof_replays===0&&plan.forbidden_ref_mutation===true&&eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"]));
 const receiver=I.F["receive_originals.py"];
 ok("latch persisted before authenticated archive",receiver.indexOf('record_state()\n    archive_path')<receiver.indexOf('with api("actions/artifacts/"')&&receiver.includes('{"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1}'));
 ok("existing distinct current author exclusion",receiver.includes('report["reviewer"] != "recovery-independent /root/receiver_review"')&&receiver.includes('require(len(reviewers) == 2, "Distinct non-author controls")'));
 ok("existing additive no-overwrite publication",receiver.includes('suffix in ("git/blobs", "git/trees", "git/commits")')&&receiver.includes('"Receiving publication would overwrite"'));
 return{schema:"p196-selected-history-six-independent-recovery-checks-v1",checks_passed:rows.filter(x=>x.passed).length,checks_failed:rows.filter(x=>!x.passed).length,checks:rows,full_interfaces:interfaces,scope:{modules:6,endpoints:11,pass_receipts:18,members:45,context:141,prospective_context:147,dependency_pairs:edges,internal_dependency_pairs:internal,exact_numeric_tokens:246},operations:{receiver:0,validator:0,case_constructor:0,transcript_parser:0,archive:0,opaque:0,native:0,accepted_proof_replay:0,ref:0},native_acceptance_created:false,portable_custody_claimed:false,p196_status:"UNDECIDED"};
};
module.exports={check:I=>impl(I,H,S)};
