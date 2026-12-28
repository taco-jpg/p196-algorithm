function pyJSON(v,key=null,level=0){const pad=n=>" ".repeat(n*2);const str=x=>JSON.stringify(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));if(v===null||typeof v==="boolean")return JSON.stringify(v);if(typeof v==="string")return str(v);if(typeof v==="number"){if(!Number.isFinite(v))throw Error("nonfinite");const raw=JSON.stringify(v);return ["elapsed_seconds","aggregate_wall_seconds"].includes(key)&&Number.isInteger(v)?raw+".0":raw;}if(Array.isArray(v))return v.length?"[\n"+v.map(x=>pad(level+1)+pyJSON(x,null,level+1)).join(",\n")+"\n"+pad(level)+"]":"[]";const keys=Object.keys(v).sort();return keys.length?"{\n"+keys.map(k=>pad(level+1)+str(k)+": "+pyJSON(v[k],k,level+1)).join(",\n")+"\n"+pad(level)+"}":"{}";}
"use strict";
function stable(x) {
  if (Array.isArray(x)) return "[" + x.map(stable).join(",") + "]";
  if (x && typeof x === "object") return "{" + Object.keys(x).sort().map(k => JSON.stringify(k) + ":" + stable(x[k])).join(",") + "}";
  return JSON.stringify(x);
}
const eq = (a, b) => stable(a) === stable(b);
const pair = x => ({bytes:x.bytes,sha256:x.sha256});
const pin = x => ({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
function blocks(s) {
  const d = [...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b/gm)];
  return Object.fromEntries(d.map((m,i) => [m[1],s.slice(m.index,d[i+1]?.index ?? s.length)]));
}
function check(texts,H) {
  const checks = [];
  const ck = (id,pass) => checks.push({id,pass:!!pass});
  const get = name => { if(typeof texts[name] !== "string") throw Error("Missing whole input "+name); return texts[name]; };
  const json = name => JSON.parse(get(name));
  const p="current/",caseDir="cases/run-52289908648/";
  const plan=json(p+"RECEIVE_PLAN.json"),cas=json(p+caseDir+"CASE.json");
  const contract=json("binding/CURRENT_REVIEW_CONTRACT.json"),binding=json("binding/binding/ACTUAL_SOURCE_BINDING.json");
  const delta=json(p+"CONTROL_DELTA.json"),fn=json(p+"FUNCTION_BINDINGS.json"),manifest=json(p+"CURRENT_FILE_MANIFEST.json");
  const exception=json(p+"TRANSPORT_EXCEPTION.json"),authority=json(p+"INPUT_AUTHORITY.json"),stageBindings=json(p+"STAGE_RECORD_BINDINGS.json");
  const source=get(p+"receive_originals.py"),baseline=get("baseline/receive_originals.py");
  const workflow=get(p+"workflow_candidate.yml.txt"),baseWorkflow=get("baseline/workflow_candidate.yml.txt");
  const result=json("authority/result"),input=json("authority/input"),union=json("authority/union");
  const controller=get("authority/controller"),scope=json("authority/scope"),oldCase=json("baseline/CASE.json");
  const expected=["P196.Actual196NongrowthAdjacency.NongrowingReturnObstructions","P196.Actual196NongrowthAdjacency.FiveTwoNineReturnFrontier"];
  const core="04b0d6cd9dc2746272772bcf128c976ad66ed8b6";
  const prefix="research/checkpoints/serotine95-receive-task19-task26-carry-original";
  ck("actual-current-source",binding.source_commit===core && contract.reviewed_source_commit===core);
  ck("actual-parent",binding.source_parent==="ec81c7c24f5baebc7c3b05ce5781e927be9de00e");
  ck("actual22-core-leaves",Object.keys(binding.core_files).length===22 && binding.actual_git_leaves.length===22);
  ck("actual-parent-only-prefix-addition",binding.actual_parent_delta.length===3 && binding.actual_parent_delta.every(x=>x.only_expected) && binding.actual_parent_delta[2].before===null);
  for(const [name,origin] of Object.entries(binding.core_files)) {
    const actual=H(get(p+name)),leaf=binding.actual_git_leaves.find(x=>x.path===name);
    ck("core-pin:"+name,eq(actual,pin(origin)));
    ck("core-origin:"+name,origin.commit===core && origin.path===prefix+"/"+name);
    ck("actual-leaf:"+name,leaf?.type==="blob" && leaf.mode==="100644" && leaf.size===actual.bytes && leaf.sha===actual.git_blob);
  }
  ck("manifest-self-excluded",manifest.manifest_self_excluded && Object.keys(manifest.files).length===21 && !manifest.files["CURRENT_FILE_MANIFEST.json"]);
  for(const [name,value] of Object.entries(manifest.files)) ck("manifest:"+name,eq(value,H(get(p+name))));
  ck("exact14-runtime-inputs",Object.keys(plan.input_pins).length===14);
  for(const [name,value] of Object.entries(plan.input_pins)) ck("runtime-input:"+name,eq(value,H(get(p+name))));
  for(const [field,name] of [["receiver_pin","receive_originals.py"],["validator_pin","validate_originals.py"],["workflow_pin","workflow_candidate.yml.txt"],["prepared_plan_pin","RECEIVE_PLAN.json"],["transport_exception_pin","TRANSPORT_EXCEPTION.json"],["stage_pin","NativeGate.stage.py.txt"]])
    ck("contract-pin:"+field,eq(contract[field],H(get(p+name))));
  ck("unarmed-plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING" && ["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null));
  ck("six-activation-fields",eq(json(p+"ACTIVATION_INTENT.json").allowed_plan_field_changes,["status","activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"]));
  ck("exact1-2-6-17",plan.group_count===1 && plan.selected_module_count===2 && plan.full_endpoint_count===6 && plan.selected_member_count===17 && eq(plan.module_order,expected));
  ck("case-path-pin",plan.cases.length===1 && plan.cases[0].path===caseDir+"CASE.json" && eq(plan.cases[0].pin,H(get(p+caseDir+"CASE.json"))));
  let fwd=baseline,inv=source;
  for(const f of delta.receiver_frames) {ck("forward-frame:"+f.id,fwd.split(f.before).length-1===f.count);fwd=fwd.split(f.before).join(f.after);}
  for(const f of delta.receiver_frames.slice().reverse()) {ck("inverse-frame:"+f.id,inv.split(f.after).length-1===f.count);inv=inv.split(f.after).join(f.before);}
  ck("complete-receiver-forward",fwd===source);ck("complete-receiver-inverse",inv===baseline);
  let wf=baseWorkflow,wi=workflow;
  for(const f of delta.workflow_frames) {ck("workflow-forward:"+f.id,wf.split(f.before).length-1===f.count);wf=wf.split(f.before).join(f.after);}
  for(const f of delta.workflow_frames.slice().reverse()) {ck("workflow-inverse:"+f.id,wi.split(f.after).length-1===f.count);wi=wi.split(f.after).join(f.before);}
  ck("complete-workflow-forward-inverse",wf===workflow && wi===baseWorkflow);
  const bb=blocks(baseline),cb=blocks(source);
  ck("exact26-callables",Object.keys(bb).length===26 && eq(Object.keys(bb),Object.keys(cb)));
  ck("exact4-changed-callables",eq(Object.keys(bb).filter(k=>bb[k]!==cb[k]),["review_gate","publish_group","publish_batch","main"]));
  ck("22-literal-callables",fn.literal_count===22);
  for(const row of fn.functions) {ck("callable-pins:"+row.name,eq(row.before,H(bb[row.name])) && eq(row.after,H(cb[row.name])));ck("callable-claim:"+row.name,row.literal===(bb[row.name]===cb[row.name]));}
  ck("literal14690-validator",get(p+"validate_originals.py")===get("baseline/validate_originals.py") && H(get(p+"validate_originals.py")).git_blob==="a8167954ca8451bdab4cc1f75341918e0f822349");
  const si=controller.indexOf("    def stage("),sj=controller.indexOf("\n    def ",si+1);
  ck("actual-stage5290-literal",controller.slice(si,sj+1)===get(p+"NativeGate.stage.py.txt") && get(p+"NativeGate.stage.py.txt")===get("baseline/NativeGate.stage.py.txt") && H(get(p+"NativeGate.stage.py.txt")).bytes===5290);
  ck("actual-record-serialization",controller.includes('(json.dumps(value,indent=2,sort_keys=True)+"\\n").encode()'));
  ck("two-receipt-multipliers-three",(source.match(/"original_stage_receipts": 3 \* len\(verified\)/g)||[]).length===2);
  ck("batch-receipts-six",cb.publish_batch.includes('"original_stage_receipts": 6,'));
  ck("persist-before-one-transfer",cb.receive.indexOf('"original_download_requests": 1')<cb.receive.indexOf('with api("actions/artifacts/"') && (cb.receive.match(/with api\("actions\/artifacts\/"/g)||[]).length===1);
  ck("no-retry",plan.automatic_retry===false && cb.receive.includes('"UNKNOWN_NO_RETRY"') && cb.main.includes('"FAILED_NO_AUTOMATIC_RETRY"'));
  ck("only-current-original-id",source.includes("ORIGINAL_IDS = ((52289908648, 18048615761),)") && !source.includes("52270398887") && !source.includes("18038643782"));
  ck("non-author-current-controls",source.includes('report["reviewer"] != "Native117 /root/native117_retry"') && source.includes('require(len(reviewers) == 2'));
  ck("program-actual-prefix",source.includes('PREFIX = "'+prefix+'"') && !source.includes("research/checkpoints/serotine95-receive-task19-task26-original"));
  ck("four-workflow-actual-prefixes",workflow.split(prefix).length-1===4 && !workflow.includes("research/checkpoints/serotine95-receive-task19-task26-original"));
  ck("initial-prefix-failure-disclosed",json(p+"CURRENT_SOURCE_CORRECTION.json").prior_author_reproduction.failed===1 && json(p+"CURRENT_SOURCE_CORRECTION.json").superseded_source==="d1cd0d50490a6046533b448bb3a40cbc98ce2b54");
  ck("workflow-current-prefix",workflow.includes(prefix+"/receive_originals.py") && workflow.includes(prefix+"/validate_originals.py") && !workflow.includes("task33"));
  ck("workflow-resources-literal",["timeout-minutes: 12","ulimit -v 1048576","ulimit -s 65536","ulimit -t 180","timeout --signal=TERM --kill-after=10s 600","actions: read","contents: write","persist-credentials: false"].every(x=>workflow.includes(x)&&baseWorkflow.includes(x)));
  ck("old-workflow-exclusions-preserved",json("baseline/RECEIVE_PLAN.json").forbidden_active_workflows.every(x=>plan.forbidden_active_workflows.includes(x)));
  ck("native-and-receiver-forbidden",plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-next-history.yml") && plan.forbidden_active_workflows.includes(".github/workflows/research-serotine95-receive-task33.yml"));
  ck("exception-status",exception.schema==="p196-task19-task26-explicit-transport-exception-v1" && exception.status==="ROOT_AUTHORIZED_ADDITIONAL_SINGLE_TRANSFER");
  ck("exception-current-original",eq(exception.original,cas.original));
  const prior={owner:"Root95",requests:1,state:"CLOSED_SPENT1",artifact_id:18048615761,saved_file_id:"file_0000000090009230bcb1a68cff3c14d5",saved_filename:"P196_Task19_Task26_Original_52289908648.zip"};
  ck("closed-prior-acquisition",eq(exception.prior_archive_tool_acquisition,prior) && eq(cas.prior_archive_tool_acquisition,prior));
  ck("separate-receiver-latch",cas.archive_latch.state==="UNREQUESTED0" && cas.archive_latch.requests===0 && cas.archive_latch.maximum_requests===1 && cas.archive_latch.scope==="THIS_AUTHORIZED_RECEIVER_TRANSFER_ONLY");
  ck("exact-extra-transfer",exception.authorized_receiver_transfer.endpoint==="actions/artifacts/18048615761/zip" && exception.authorized_receiver_transfer.maximum_requests===1 && exception.authorized_receiver_transfer.transport==="STANDARD_GITHUB_TOKEN_ACTIONS_READ" && exception.authorized_receiver_transfer.automatic_retry===false);
  ck("combined-maximum-two",exception.combined_archive_transfer_limit===2 && cas.combined_archive_transfer_limit===2 && plan.combined_archive_transfer_limit===2 && plan.prior_archive_tool_requests===1 && plan.original_download_limit===1);
  ck("exception-mandatory-pin",cas.transport_exception_sha256===H(get(p+"TRANSPORT_EXCEPTION.json")).sha256 && eq(plan.input_pins["TRANSPORT_EXCEPTION.json"],H(get(p+"TRANSPORT_EXCEPTION.json"))));
  for(const name of ["publish_group","publish_batch"]) {
    ck("output-accounting:"+name,cb[name].includes('"prior_archive_tool_requests": 1, "combined_archive_transfers": 2'));
    ck("output-exception-origin:"+name,cb[name].includes('"path": PREFIX + "/TRANSPORT_EXCEPTION.json"'));
    ck("output-local-count-qualification:"+name,cb[name].includes("received_original_requests is receiver-local; prior tool1 plus receiver1 is combined2"));
  }
  for(const field of ["prior_archive_tool_requests","authorized_receiver_archive_requests","combined_archive_transfer_limit","transport_exception_sha256"])
    ck("mandatory-review-field:"+field,contract.required_report_fields.includes(field) && cb.review_gate.includes('report["'+field+'"]'));
  ck("original-terminal-parser-closed",cas.original_terminal_latch==="CLOSED_SPENT1" && cas.saved_parser_latch==="CLOSED_SPENT1" && exception.original_terminal_latch==="CLOSED_SPENT1" && exception.saved_parser_latch==="CLOSED_SPENT1");
  ck("no-signed-url",Object.entries(texts).filter(([k])=>k.startsWith(p)).every(([,s])=>!(/https:\/\/sdmntpr|[?&]sig=/.test(s))));
  ck("author-zero-endpoint-actions",authority.original_archive_requests_by_author===0 && authority.original_log_reads_by_author===0 && authority.original_parser_invocations_by_author===0 && authority.opaque_body_reads_by_author===0 && authority.native_processes===0 && authority.ref_mutations===0);
  ck("not-zero-global-payload-claim",authority.prior_archive_tool_acquisition.requests===1 && authority.authorized_receiver_archive_requests===1 && authority.combined_archive_transfer_limit===2);

  ck("formal-accepted-prefix",result.transcript_valid===true && result.checks_passed===284 && result.checks_failed===0 && result.accepted_module_count===2 && result.accepted_endpoint_count===6 && result.native_stage_count===7);
  ck("saved-input-no-original",input.log===null);
  ck("actual-run-job-head",result.identity.run_id===52289908648 && result.identity.job_id===161710630535 && result.identity.run_attempt===1 && result.identity.head==="a21c69eb3ff94f73a0d2d0f5f33b56c194b34487");
  ck("result-input-identity",eq(result.identity,input.identity));
  ck("actual-native-failure",result.original_job_conclusion==="failure" && result.original_metadata.run.status==="completed" && result.original_metadata.run.conclusion==="failure" && result.original_metadata.job.status==="completed" && result.original_metadata.job.conclusion==="failure");
  ck("case-original-identity",cas.original.run_id===result.identity.run_id && cas.original.job_id===result.identity.job_id && cas.original.head===result.identity.head && cas.original.run_attempt===1 && cas.original_conclusion==="failure");
  ck("exact-inner-bundle",cas.original.tar_bytes===9940084 && cas.original.tar_sha256==="fd74060f304157a25f1f26dccaff2029d6a1ef65143e634c38c372cd35cd09d4" && eq(result.original_inner_bundle,{member:cas.original.tar_member,bytes:cas.original.tar_bytes,sha256:cas.original.tar_sha256,mode:"standalone"}));
  ck("exact-outer-bundle",cas.original.zip_bytes===9912806 && cas.original.zip_sha256==="6428d34fd388f043759baf9feb1d7a01c60168a8bc6b250a674fac0e2c1e4bbc" && cas.original.artifact_id===18048615761 && cas.original.artifact_name==="serotine95-affine-nine-consumers-bundle-52289908648-1");
  ck("artifact-expectation-not-api-receipt",json(p+"ARTIFACT_EXPECTATION.json").actual_metadata_read_by_preparation===false && json(p+"ARTIFACT_EXPECTATION.json").status==="EXPECTED_PINNED_METADATA_RECEIVER_WILL_VERIFY_ACTUAL");
  ck("actual-source-controller-pin",cas.original_source_packet_commit==="d228a14fbc07cd71a9f4c1fc372935c48759ceb6" && result.source_core===cas.original_source_packet_commit && eq(pin(authority.source_packet),H(controller)));
  ck("whole-frozen-scope",eq(cas.original_scope,input.scope) && eq(cas.original_scope,scope) && get(p+caseDir+"ORIGINAL_SCOPE.json")===get("authority/scope") && eq(cas.original_scope_pin,H(get("authority/scope"))));
  ck("complete-original3-14-9-124",scope.targets.length===3 && scope.new_module_count===3 && scope.new_endpoint_count===14 && scope.new_native_stages===9 && scope.old_module_count===124);
  ck("failed-partition-retained",eq(cas.original_partition,result.partition) && eq(cas.original_accepted_records,result.accepted) && eq(cas.original_partition.accepted,expected) && cas.original_partition.failed.length===1 && cas.original_partition.failed[0].endsWith(".OneFiveThirteenNineReturnFrontier") && cas.original_partition.unattempted.length===0);
  ck("no-full-cohort-promotion",cas.full_cohort_acceptance_present===false && result.full_cohort_native_acceptance===false);
  ck("complete-original124",union.provider_count===124 && union.source_object_files===248 && union.providers.length===124 && cas.original_old_module_count===124 && Object.keys(cas.expected_old_objects).length===124);
  ck("exact-result-old-map",eq(cas.expected_old_objects,result.complete_expected_old_objects));
  const available={};
  for(const row of union.providers) {ck("historical-object:"+row.module,eq(pair(row.object),cas.expected_old_objects[row.module]));available[row.module]={source:pair(row.source),object:pair(row.object)};}
  ck("original124-map-baseline-literal",eq(cas.expected_old_objects,oldCase.expected_old_objects));
  ck("selected-providers-not-old",expected.every(m=>!available[m]));
  const sourceMap=Object.fromEntries(scope.targets.map(t=>[t.module,t.source_sha256]));
  const objects=Object.fromEntries(scope.targets.map(t=>[t.module,null]));
  const members=new Set(Object.values(cas.shared_member_paths)),serialized=[];
  let known=0,endpointCount=0;
  ck("shared-member-contract",eq(cas.shared_member_paths,{dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json"}));
  for(let i=0;i<cas.providers.length;i++) {
    const pr=cas.providers[i],a=result.accepted_authority[i],short=pr.module.split(".").at(-1);
    const src=get(p+caseDir+"sources/"+short+".lean.txt"),aud=get(p+caseDir+"audits/"+short+".lean.txt");
    const record=pr.accepted_record,type=pr.full_type;
    ck("selected-module:"+i,pr.module===expected[i] && pr.original_target_index===i+1 && scope.targets[i].module===pr.module);
    ck("source-authority:"+short,eq(H(src),pin(a.source_origin)) && eq(pr.source_authority,a.source_origin) && src===get("authority/source"+i));
    ck("audit-authority:"+short,eq(H(aud),pin(a.audit_origin)) && eq(pr.audit_authority,a.audit_origin) && aud===get("authority/audit"+i));
    ck("source-current-a4:"+short,pr.source_authority.commit==="a4f09476a9f76f606b7750b5ff665245da360efa");
    ck("original-audit-origin:"+short,pr.audit_authority.commit===(i===0?"d4dd47094b774c9f434dda4784121108ee850c91":"6a45e6791ab74083a49796523cf9e9dec8ee854a"));
    ck("source-pin:"+short,eq(pr.source,H(src)) && record.source_bytes===pr.source.bytes && record.source_sha256===pr.source.sha256);
    ck("audit-pin:"+short,eq(pr.audit,H(aud)));
    ck("object-pin:"+short,eq(pr.object,record.object) && eq(pr.object,a.object));
    ck("accepted-record:"+short,eq(record,result.accepted[i]) && eq(record,a.accepted_record) && record.status==="STANDALONE_ACCEPTED_MODULE" && record.source_commit===cas.original.head && record.original_source_packet_commit===cas.original_source_packet_commit);
    ck("no-invented-canonical-authority:"+short,pr.accepted_key===null && pr.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT" && record.trace===null && record.canonical_replay_key===null && !record.canonical_verifier_invoked && !record.ledger_written);
    ck("record-process-boundary:"+short,record.old_module_builds===0 && record.old_module_replays===0 && record.old_mathematical_credit===0);
    ck("full4-maps:"+short,eq(type,a.full_type_inventory));
    ck("complete-endpoint-contract:"+short,eq(pr.endpoints,record.endpoints) && eq(pr.endpoints,type.endpoints) && record.explicit_imported_types===pr.endpoints.length);
    ck("all4-map-keys:"+short,["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"].every(k=>eq(Object.keys(type[k]).sort(),pr.endpoints.slice().sort())));
    const imports=[...src.matchAll(/^import ([^\r\n]+)$/gm)].map(x=>x[1]);
    ck("exact-imports:"+short,eq(imports,pr.imports) && eq(imports,a.imports) && eq(Object.keys(pr.direct_dependency_pins).sort(),imports.slice().sort()));
    for(const dep of imports) ck("same-direct-pair:"+short+":"+dep,!!available[dep] && eq(available[dep],pr.direct_dependency_pins[dep]));
    const examples=[...aud.matchAll(/^example(?=\s)/gm)].map(m=>aud.slice(m.index+7,aud.indexOf(":=",m.index+7)));
    ck("complete-explicit-audit:"+short,examples.length===pr.endpoints.length);
    for(let j=0;j<pr.endpoints.length;j++) {
      const ep=pr.endpoints[j],name=ep.slice(pr.module.length+1);
      const m=src.match(new RegExp("(^|\\n)theorem "+name+"(?=\\s)","m")),at=m?m.index+m[0].length:-1;
      const raw=at>=0?src.slice(at,src.indexOf(":=",at)):null;
      ck("source-rawtype:"+ep,raw===type.raw_public_types[ep]);
      ck("audit-rawtype:"+ep,examples[j]===type.raw_expanded_types[ep]);
      ck("full-trimmed-types:"+ep,raw?.trim()===type.full_public_types[ep] && examples[j]?.trim()===type.full_expanded_types[ep]);
      ck("same-type:"+ep,type.full_public_types[ep]===type.full_expanded_types[ep]);
      ck("record-axioms:"+ep,Array.isArray(record.observed_axioms[ep]) && new Set(record.observed_axioms[ep]).size===record.observed_axioms[ep].length && record.observed_axioms[ep].every(x=>["Classical.choice","Quot.sound","propext"].includes(x)));
    }
    endpointCount+=pr.endpoints.length;
    const mp=pr.module.replaceAll(".","/"),n=String(i+1).padStart(2,"0");
    ck("original-member-paths:"+short,eq(pr.member_paths,{source:"actual-target-files/"+mp+".lean",object:"actual-target-files/"+mp+".olean",audit:"original-target-inputs/"+pr.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+pr.module+".json",compile_receipt:"stages/"+n+"-compile.json",replay_receipt:"stages/"+n+"-replay.json",audit_receipt:"stages/"+n+"-audit.json"}));
    for(const name of Object.values(pr.member_paths)) {ck("unique-safe-member:"+name,!members.has(name) && !name.startsWith("/") && !name.split("/").includes(".."));members.add(name);}
    ck("three-saved-stages:"+short,pr.saved_stage_records.length===3 && record.stage_receipts.length===3);
    const after={...objects,[pr.module]:pr.object};
    for(let j=0;j<3;j++) {
      const s=pr.saved_stage_records[j],kind=["compile","replay","audit"][j],name=n+"-"+kind;
      const marked=a.original_stage_records[j],copy={...marked};delete copy.name;
      ck("marker-name-only-removed:"+name,marked.name===name && eq(s,copy));
      const serializedPin=H(pyJSON(s)+"\n"),receipt=record.stage_receipts[j];serialized.push({name,status:s.status,...serializedPin});known+=serializedPin.bytes;
      ck("receipt-whole-byte-hash:"+name,receipt.name===name && receipt.status==="PASS" && receipt.sha256===serializedPin.sha256);
      ck("formal-receipt-binding:"+name,a.original_stage_record_bindings[j].name===name && a.original_stage_record_bindings[j].receipt_sha256===serializedPin.sha256 && a.original_stage_record_bindings[j].checks_passed===true);
      ck("stage-pass:"+name,s.module===pr.module && s.kind===kind && s.status==="PASS" && s.returncode===0 && s.failure===null && !s.warning_seen && !s.timed_out && !s.interrupted);
      ck("all3-source-maps:"+name,eq(s.source_hashes_before,sourceMap) && eq(s.source_hashes_after,sourceMap));
      ck("same-object:"+name,eq(s.object_hashes_before,j===0?objects:after) && eq(s.object_hashes_after,after));
      ck("direct-object-bindings:"+name,eq(s.direct_dependency_bindings,Object.fromEntries(imports.map(d=>[d,available[d].object]))));
      ck("same-context:"+name,s.dependency_context_sha256===cas.dependency_context_sha256 && record.dependency_context_sha256===cas.dependency_context_sha256);
      ck("strict-command:"+name,kind==="replay"?eq(s.command,[record.checker.path,"-v",pr.module]):eq(s.command.slice(1,5),["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]));
      ck("strict-environment:"+name,s.cwd===cas.runtime.context_path && s.environment.LEAN_PATH===cas.runtime.context_path && s.environment.LC_ALL==="C" && s.environment.LEAN_NUM_THREADS==="1" && s.environment.KERNEL_REPLAY_JOBS==="1" && s.environment.KERNEL_REPLAY_BATCH_SIZE==="1");
      ck("strict-resources:"+name,s.address_space_limit_bytes===8589934592 && s.cpu_affinity.length===1 && Number.isInteger(s.cpu_affinity[0]) && s.cpu_affinity[0]>=0 && Number.isFinite(s.elapsed_seconds) && s.elapsed_seconds>=0 && s.elapsed_seconds<=1200 && Number.isFinite(s.aggregate_wall_seconds) && s.aggregate_wall_seconds>=0 && s.aggregate_wall_seconds<=1200);
      ck("log-hash-only:"+name,/^[0-9a-f]{64}$/.test(s.log_sha256) && !Object.hasOwn(s,"log"));
    }
    Object.assign(objects,after);available[pr.module]={source:pair(pr.source),object:pr.object};
    known+=pr.source.bytes+pr.audit.bytes+pr.object.bytes+H(pyJSON(record)+"\n").bytes;
  }
  ck("selected2-6-17",endpointCount===6 && cas.providers.length===2 && members.size===17);
  ck("six-serialized-receipts",eq(serialized,stageBindings.serialized_record_pins) && serialized.length===6);
  ck("exact14-nonshared-byte-total",known===3826087 && authority.caps.known_selected_nonshared_bytes===known);
  ck("derived-selected-cap",cas.limits.max_selected_total_bytes===known+3*1048576 && cas.limits.max_selected_total_bytes===6971815);
  ck("exact-object-cap",cas.limits.max_object_bytes===Math.max(...cas.providers.map(p=>p.object.bytes)) && cas.limits.max_object_bytes===1931536);
  ck("exact-archive-caps",cas.limits.max_zip_bytes===cas.original.zip_bytes && cas.limits.max_zip_uncompressed_bytes===cas.original.tar_bytes && cas.limits.max_tar_gzip_bytes===cas.original.tar_bytes);
  ck("other-caps-literal",["max_metadata_bytes","max_tar_members","max_total_uncompressed_bytes","max_zip_members"].every(k=>cas.limits[k]===oldCase.limits[k]));
  ck("proof-resources-literal",eq(cas.runtime,oldCase.runtime) && cas.runtime.address_space_limit_bytes===8589934592 && cas.runtime.max_native_wall_seconds===1200);
  ck("custody-still-pending",binding.receiver_executed===false && binding.new_carrier_origins===null);
  const failures=checks.filter(x=>!x.pass).map(x=>x.id);
  return {schema:"p196-task19-task26-receiver-author-checks-v1",status:failures.length?"FAIL":"PASS",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,qualification:"Fresh ordinary source, data and transport-accounting checks only. No original/parser/archive/object/native/ref action or old suite replay."};
}

module.exports={check,pyJSON};
