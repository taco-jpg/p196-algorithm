function verifyRemainingTwoCurrent391HostSource(I,U){
"use strict";
const checks=[];
function ok(label,value,detail){checks.push({label,pass:!!value,...(detail===undefined?{}:{detail})});}
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pin(r){return {bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};}
function ref(r){return typeof r==="string"?r:r.computed_git_blob||r.git_blob;}
function W(r){const p=ref(r),v=I.pool[p];if(!v||typeof v.body!=="string")throw Error("Missing complete source "+p);return v;}
function B(r){return W(r).body;}
function J(r){return JSON.parse(B(r));}
function block(text,name,indent=""){const first=indent+"def "+name+"(",a=text.indexOf(first);if(a<0)throw Error("Missing Python source block "+name);const stops=[text.indexOf("\n"+indent+"def ",a+first.length),text.indexOf("\nclass ",a+first.length),text.indexOf("\ndef ",a+first.length),text.indexOf("\nif __name__",a+first.length)].filter(x=>x>=0);return text.slice(a,stops.length?Math.min(...stops):text.length);}
function includes(label,text,spans){for(const span of spans)ok(label+" :: "+span,text.includes(span));}
ok("exact source-only input schema",I.schema==="p196-remaining2-current391-host-source-input-v1");
for(const [id,v]of Object.entries(I.pool)){const got=U.rawIdentity(U.utf8Encode(v.body,33554432));ok("whole UTF-8/Git/SHA body "+id,eq(got,pin(v.record))&&got.computed_git_blob===id);}
const H=B(I.selected.host),S=J(I.selected.spec),F=B(I.selected.workflow),A=J(I.selected.inactive);
const C=B(I.component.controller),N=J(I.component.scope),NI=J(I.component.inactive),P=J(I.producer.spec);
const AUTH=J(I.authority.root_final),PEER=J(I.authority.peer),REVIEW=J(I.component.author_review);
const transport=B(I.helpers.transport),runtime=B(I.helpers.runtime);
ok("final host scope schema",S.schema==="p196-critical-ancestry-remaining2-current391-host-spec-v1");
ok("bound past parent state matches literal require_parent entry",S.state==="ROOT_BOUND_CURRENT391_FIRST_PREFIX_FOR_REMAINING_TWO"&&block(H,"require_parent").includes('spec["state"] == "'+S.state+'"'));
ok("past authority and component closure both ready",S.root_authority_source_pending===false&&S.component_source_files_pending===false);
ok("current activation remains inactive",A.state==="INACTIVE_SOURCE_ONLY");
for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])ok("current activation NULL "+k,A[k]===null);
for(const [k,v]of Object.entries(S.future))ok("current spec future NULL "+k,v===null);
ok("native current14 slots remain NULL",Object.values(NI).filter(v=>v===null).length===14);
ok("host SPEC_GIT exact selected spec",H.includes('SPEC_GIT = "'+ref(I.selected.spec)+'"'));
ok("workflow exact selected host/spec pins",F.includes('= "'+ref(I.selected.host)+'"')&&F.includes('= "'+ref(I.selected.spec)+'"'));
ok("inactive exact selected quartet",A.controller_git_blob===ref(I.selected.host)&&A.spec_git_blob===ref(I.selected.spec)&&A.workflow_git_blob===ref(I.selected.workflow));
ok("native runtime selected exactly",eq(S.component.controller,pin(I.component.controller))&&eq(S.component.scope,pin(I.component.scope))&&eq(S.component.inactive_binding,pin(I.component.inactive)));
ok("native source author record selected exactly",eq(S.component.native_source_review_record,pin(I.component.author_review)));
ok("native source schema/status joins",REVIEW.schema===S.component.native_source_review_schema&&REVIEW.status===S.component.native_source_review_status);
for(const key of ["controller","scope","inactive"])ok("native author selected "+key,eq(pin(REVIEW.selected[key]),pin(I.component[key])));
ok("native group1200 unchanged",eq(N.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(S.native_group_caps,N.native_group_caps));
ok("native measured history charge3/201/152",eq(N.prior_native_costs,{attempts:3,wall_seconds:201,cpu_seconds:152})&&eq(S.native_prior_debits,N.prior_native_costs));
ok("nominal1800/8GiB/oneCPU limits literal",N.limits.overall_wall_seconds===1800&&N.limits.overall_cpu_seconds===1800&&N.limits.virtual_memory_bytes===8589934592&&N.limits.one_cpu===true&&N.limits.threads===1&&eq(S.native_limits,N.limits));
ok("only remaining2/4/15/6",eq([N.targets.length,N.counts.new_full_endpoints,N.counts.explicit_arguments,N.counts.native_stages],[2,4,15,6])&&eq(S.component.native_counts,N.counts));
ok("scope helper exact final parent authenticator",N.helpers.some(r=>r.path==="helpers/accepted391_parent.py"&&eq(pin(r.record),pin(I.component.parent_helper))));
ok("fixed first completed module absent from fresh target set",N.targets.every(t=>t.module!=="P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"));
ok("exact initial/final context2/5->2/9->4/11",eq([N.counts.retained_parent_objects,N.counts.retained_parent_context_files,N.counts.initial_context_objects,N.counts.initial_context_files,N.counts.final_context_objects,N.counts.final_context_files],[2,5,2,9,4,11]));
ok("zero accepted dependency native reruns",["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits"].every(k=>N.counts[k]===0)&&S.counts.accepted_dependency_native_runs===0);
ok("Root final authority schema/state",AUTH.schema==="p196-critical-ancestry-remaining2-current391-root-authority-v1"&&AUTH.state==="ROOT_AND_PEER_REVIEWED_CURRENT391_FIRST_TRIPLE_ONLY");
ok("final b6fe authority fills native and host root roles",ref(I.authority.root_final)==="b6fe6400cfa719ab471bea1ef00a966f88e44662"&&eq(pin(N.parent391.root_admission_record),pin(I.authority.root_final))&&eq(S.parent.root_admission_record,pin(I.authority.root_final)));
ok("historical2736 review remains inside authority",ref(AUTH.root_admission_record)==="2736dd6038fefafaae814ae3b6b3135e5886979c"&&!S.source_files.some(r=>ref(r)==="2736dd6038fefafaae814ae3b6b3135e5886979c"));
ok("final independent scoped authority exact",eq(pin(N.parent391.independent_review_record),pin(I.authority.peer))&&eq(S.parent.independent_review_record,pin(I.authority.peer))&&eq(pin(AUTH.independent_review_record),pin(I.authority.peer)));
ok("authority first prefix only",AUTH.full_batch_admission===false&&AUTH.accepted_prefix.full_endpoints===2&&AUTH.accepted_prefix.arguments===12&&AUTH.failed_stage==="04-compile");
ok("original archive stays unrequested/unheld",AUTH.current_primary_requests===0&&AUTH.archive_body_held===false&&AUTH.binding_body_held===false&&S.parent.archive_body_held===false&&S.parent.binding_body_held===false);
ok("only current391 archive identity",eq(S.parent.artifact,{id:17990323326,bytes:2446947588,sha256:"61b2081ddda15417fa3a8576edb115a7701a6bbd7d070c6cd2969362d6d705e5"}));
ok("exact current391 payload417 plus binding418",S.parent.payload_files===417&&S.parent.regular_files===418&&AUTH.payload_files===417&&AUTH.regular_files===418);
ok("exact current391 original primary binding",ref(S.parent.primary_binding_record)==="8cfb6e7133ae23a5e3722c9400a690991cef171d"&&eq(S.parent.primary_binding_record,pin(AUTH.primary_binding_record)));
const expectedExecution={...AUTH.execution};ok("native parent full execution exact",eq(N.parent391.execution,expectedExecution));
ok("host parent full execution exact",["source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion"].every(k=>S.parent[k]===expectedExecution[k]));
ok("genuine exact decimal lexemes retained",eq(AUTH.measured_current_cost_lexemes,{wall_seconds:"29.500465899999995",measured_child_cpu_seconds:"7.043462"}));
ok("positive ceilings retain original charges",eq(AUTH.previous_charged_native_costs,{attempts:2,wall_seconds:171,cpu_seconds:144})&&eq(AUTH.current_conservative_charge,{attempts:1,wall_seconds:30,cpu_seconds:8})&&eq(AUTH.charged_prior_native_costs,N.prior_native_costs)&&AUTH.charged_integers_are_measurements===false);
ok("exact remaining shared budget",eq(AUTH.remaining_native_budget,{wall_seconds:999,cpu_seconds:1048}));

function mapPins(m){return Object.fromEntries(Object.entries(m).map(([k,v])=>[k,pin(v)]));}
const declaredProducer=Object.fromEntries(P.source_files.map(r=>[r.path,pin(r)]));
declaredProducer[P.workflow.controller_path]=pin(I.producer.host);
declaredProducer[P.workflow.spec_path]=pin(I.producer.spec);
declaredProducer[P.workflow.inactive_path]=pin(I.producer.workflow);
ok("exact32 inherited producer source rows reconstructed",Object.keys(declaredProducer).length===32&&eq(declaredProducer,S.producer.source_records));
ok("executed391 producer selected identities",["host","spec","workflow"].every(k=>eq(S.producer[k],pin(I.producer[k]))));
ok("source snapshots use literal flattened producer writer",S.producer.source_snapshot_mode==="FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"&&B(I.producer.host).includes('self.out/"source"/relative.replace("/","__")')&&H.includes('"source/"+relative.replace("/","__")'));
const sourcePaths=new Set(S.source_files.map(r=>r.path));
ok("exact15 supplied /18 preflight /19 runtime rows",S.source_file_count===15&&S.source_preflight_count===18&&S.source_files.length===15&&I.runtime_files.length===19);
ok("unique19 runtime paths",new Set(I.runtime_files.map(r=>r.path)).size===19);
for(const row of S.source_files){
 ok("selected runtime body complete "+row.path,eq(pin(row),pin(W(row).record)));
 ok("selected source path in runtime map "+row.path,I.runtime_files.some(r=>r.path===row.path&&eq(pin(r.record),pin(row))));
}
ok("two literal reviewed host helpers",eq(S.transport.record,pin(I.helpers.transport))&&eq(S.runtime_helper.record,pin(I.helpers.runtime))&&ref(I.helpers.transport)==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5"&&ref(I.helpers.runtime)==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
ok("helper declared paths supplied exactly",sourcePaths.has(S.transport.path)&&sourcePaths.has(S.runtime_helper.path));
ok("native final ten files plus author review supplied",S.source_files.filter(r=>r.path.startsWith(S.component.directory+"/")).length===11&&sourcePaths.has(S.component.native_source_review_file));
for(const row of N.helpers.concat(N.authority_files)){
 ok("native helper/authority source closure "+row.path,S.source_files.some(r=>r.path===S.component.directory+"/"+row.path&&eq(pin(r),pin(row.record))));
}
for(const row of N.targets){
 for(const role of ["source","audit"]){
  const r=row[role];
  ok("literal component "+role+" "+row.module,S.source_files.some(x=>x.path===S.component.directory+"/"+r.path&&eq(pin(x),pin(r)))&&eq(pin(W(r).record),pin(r)));
 }
 ok("exact target source selection declared "+row.module,S.component.source_input_map.some(r=>r.component_path===row.source.path&&eq(pin(r.record),pin(row.source))));
 ok("exact target audit selection declared "+row.module,S.component.source_input_map.some(r=>r.component_path===row.audit.path&&eq(pin(r.record),pin(row.audit))));
}
ok("only four repository texts selected",S.component.source_input_map.length===4);
ok("full3+1 endpoint interface remains5+5+0+5",eq(N.targets.flatMap(r=>r.full_statements.map(x=>x.explicit_arguments)),[5,5,0,5]));
ok("two remaining imports bind accepted first then fresh second",eq(N.targets.map(t=>t.imports),[["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"],["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"]]));
ok("allowed ordinary axioms stay component-owned",eq(N.allowed_axioms,J(I.producer.native_scope).allowed_axioms)&&N.allowed_axioms.every(x=>["propext","Quot.sound","Classical.choice"].includes(x)));
const accepted=mapPins(AUTH.accepted_context),scopeAccepted=mapPins(N.parent391.accepted_context);
ok("exact accepted five context byte identities",Object.keys(accepted).length===5&&Object.keys(accepted).filter(x=>x.endsWith(".olean")).length===2&&eq(accepted,scopeAccepted)&&eq(accepted,mapPins(S.accepted_context)));
ok("first object exact accepted391 binary identity",eq(accepted["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.olean"],{bytes:1447048,computed_git_blob:"596afec2d235f46a41f5f87beb8604f7ee561567",sha256:"4fc6e842cae129b85f542beac301f95ee92ac111641736c1fce866754cd2fd74"}));
ok("Foundation source and object remain literal",ref(accepted["P196/Foundations/LychrelDigitSums.lean"])==="8a865176625283648a8a20dd2411ed77670eb0a2"&&ref(accepted["P196/Foundations/LychrelDigitSums.olean"])==="63f80c5d3211e3835241337b7622593246519fb3");
ok("failed second and unstarted third texts excluded from restored prefix",eq([...AUTH.excluded_uncompiled_context_paths].sort(),[...S.excluded_uncompiled_context_paths].sort())&&S.excluded_uncompiled_context_paths.length===4&&S.excluded_uncompiled_context_paths.every(p=>!(p in accepted)));
ok("complete original stage03 body preserved",AUTH.original_stage03_original.body===B(I.authority.stage03)&&eq(pin(AUTH.original_stage03_original.record),pin(I.authority.stage03)));
const stageParsed=U.parseLosslessJSON(B(I.authority.stage03)),stage=stageParsed.value;
ok("lossless original nine-file epoch remains exact before/after",stage.status==="PASS"&&stage.kind==="audit"&&Object.keys(stage.context_after).length===9&&eq(stage.context_before,stage.context_after));
ok("native epoch tokens remain lossless",stageParsed.number_tokens.length>0&&B(I.authority.stage03).includes('"mtime_ns"'));
const stageBytes=mapPins(stage.context_after);
ok("complete nine-file original byte projection",eq(stageBytes,mapPins(S.original_stage03_byte_projection)));
ok("five-file subset and four excluded paths exactly partition original epoch",eq(Object.keys(stageBytes).sort(),[...Object.keys(accepted),...S.excluded_uncompiled_context_paths].sort())&&Object.entries(accepted).every(([p,r])=>eq(stageBytes[p],r)));
const oldNames=new Set(["attempt-result.json","compiler-before-native.json","critical-ancestry3-foundation-validation.json"]);
for(const name of ["01-compile","02-replay","03-audit","04-compile"]){
 for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])oldNames.add("stages/"+name+"/"+tail);
 for(const pre of ["stage-inputs","stage-results"])oldNames.add(pre+"/"+name+".json");
}
for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])oldNames.add("stages/compiler-before-native/"+tail);
ok("all31 exact old native members and no after-compiler fabrication",oldNames.size===31&&eq([...oldNames].sort(),Object.keys(S.parent.native_original_records).sort())&&eq(mapPins(S.parent.native_original_records),mapPins(AUTH.native_original_records))&&eq(mapPins(N.parent391.native_original_records),mapPins(AUTH.native_original_records)));
const oldSeparate=["receipts/current-component-binding.json","receipts/foundation-copy.original.json"];
ok("both separate old391 originals exact",eq(Object.keys(S.parent.separate_original_records).sort(),oldSeparate.sort())&&eq(mapPins(S.parent.separate_original_records),mapPins(AUTH.separate_original_records))&&eq(mapPins(N.parent391.separate_original_records),mapPins(AUTH.separate_original_records)));
const direct=[...Object.keys(accepted).map(n=>"context/"+n),...[...oldNames].map(n=>"originals/native/"+n),...oldSeparate.map(n=>"originals/host/"+n),"authority/root-admission.json","authority/independent-review.json","authority/host-current391-input-validation.json"];
ok("exact native41 input paths with no four fresh text copies",direct.length===41&&new Set(direct).size===41&&eq(direct.sort(),[...N.direct_input_paths].sort())&&N.targets.every(t=>!direct.includes("context/"+t.context_source)&&!direct.includes("context/"+t.context_audit)));
const freshNames=new Set(N.output_contract.extra_native_members);
for(const phase of ["before-native","after-native"]){
 const name="compiler-"+phase;freshNames.add(name+".json");
 for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])freshNames.add("stages/"+name+"/"+tail);
}
const stages=[];
for(let n=1;n<=6;n++){
 const name=String(n).padStart(2,"0")+"-"+["compile","replay","audit"][(n-1)%3];stages.push(name);
 for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])freshNames.add("stages/"+name+"/"+tail);
 for(const pre of ["stage-inputs","stage-results"])freshNames.add(pre+"/"+name+".json");
}
ok("exact49 current native member set and six serial stages",freshNames.size===49&&eq(stages,N.output_contract.native_stage_prefixes)&&N.output_contract.success_raw_members===49&&S.output_raw_contract.native_members===49);
ok("exact three current native extras",eq([...N.output_contract.extra_native_members].sort(),["accepted391-parent-validation.json","critical-ancestry3-remaining2-acceptance.json","attempt-result.json"].sort()));
ok("separate2 originals stay outside49",S.output_raw_contract.separate_host_binding_members===2&&S.output_raw_contract.native_raw_members_added_by_host===0&&S.host_binding_export.native_raw_members_added===0);
ok("current input receipt schema/status is literal native consumer",S.input_validation.schema==="p196-critical-ancestry3-current391-input-validation-v1"&&S.input_validation.status==="WHOLE391_AUTHENTICATED_ACCEPTED_FIRST_CONTEXT_2_OBJECTS_5_FILES_SELECTED"&&B(I.component.parent_helper).includes('"'+S.input_validation.schema+'"')&&B(I.component.parent_helper).includes('"'+S.input_validation.status+'"'));
ok("current input receipt has exact direct/export locations",S.input_validation.input_member==="authority/host-current391-input-validation.json"&&S.input_validation.export_member==="receipts/host-current391-input-validation.json");
const pre=block(H,"source_preflight"), req=block(H,"require_parent"),run=block(H,"run","    ");
ok("past authority entry precedes environment and any metadata",pre.indexOf("require_parent(spec)")>=0&&pre.indexOf("require_parent(spec)")<pre.indexOf("h.current_environment(spec)")&&run.indexOf("require_parent(self.spec)")<run.indexOf("self.current_job(token)"));
ok("current activation gate precedes component or any network",pre.indexOf('"Inactive current activation"')<pre.indexOf("component = verified_module(")&&!pre.includes(".current_job(")&&!pre.includes(".acquire("));
includes("source applicability and final native-role guards",pre,[
 'native_pin(scope["parent391"]["root_admission_record"]) == native_pin(p["root_admission_record"])',
 'native_pin(scope["parent391"]["independent_review_record"]) == native_pin(p["independent_review_record"])',
 'scope["parent391"]["execution"] == authority["execution"]',
 'set(scope["direct_input_paths"])',
 'cfg["native_source_review_file"] in records',
 'review["schema"] == cfg["native_source_review_schema"]',
 'review["status"] == cfg["native_source_review_status"]',
 'scope["output_contract"]["success_raw_members"] == spec["counts"]["success_native_originals"]'
]);
ok("clean two-path activation and immutable sources remain enforced",pre.includes('len(delta) == 5')&&pre.includes('{w["active_path"]:"A",w["activation_path"]:"M"}')&&pre.includes('h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b""'));
ok("same selected repo native class only",H.includes("self.component.Actual196AncestryRemainingTwo(self.scope,self.scope_raw,binding,raw)")&&!H.includes("Actual196Ancestry3("));
ok("direct route invokes exactly one metadata and one new archive intake",run.indexOf("self.current_job(token)")<run.indexOf("self.acquire(token)")&&run.indexOf("self.acquire(token)")<run.indexOf("self.authenticate_current391(path)")&&H.split("self.acquire(token)").length===2);
ok("no historical extraction implementation retained",!H.includes("TimedSeekReader")&&!/def authenticate_retained/.test(H)&&!H.includes("extract_runtime_and_foundation_only")&&!H.includes("ZipFile(view"));
ok("whole archive physical path is current391",S.paths.archive==="original/current391-primary.zip"&&H.includes('"whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"])'));

const authBlock=block(H,"authenticate_current391","    "),parentBlock=block(H,"validate_preserved_current391","    ");
includes("complete current391 ZIP and byte authentication",authBlock,[
 'len(members) == p["regular_files"] == 418',
 'len(files) == b["copied_files"] == 417',
 'set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}',
 'self.stream_member(archive,members[prefix+name],projected(record),destination)',
 'safe_relative(name)','members[prefix+name].file_size == record["bytes"]',
 'self.validate_preserved_current391(files,b)',
 'file_record(path,p["artifact"]["bytes"],tick=self.remaining)',
 'self.current_parent_authenticated = True'
]);
includes("direct destination selection",authBlock,[
 'if name == runtime_member:','elif name in accepted_members:','elif name in selected:',
 'not any(name.endswith(".zip") for name in selected)',
 'self.spec["limits"]["selected_parent_snapshot_bytes"]',
 'destination = self.out/self.spec["paths"]["input_staging_directory"]/"context"/accepted_members[name]'
]);
ok("only whole current391 is physically retained",S.paths.archive==="original/current391-primary.zip"&&S.paths.partial==="original/UNVERIFIED-current391-primary.zip"&&S.paths.runtime_zip==="runtime-cache/exact-r95.zip");
ok("historical custody roles are metadata only",Object.entries(S.producer.custody_role_fields).every(([k])=>B(I.producer.host).includes('"'+k+'"'))&&!authBlock.includes("extractfile(")&&!authBlock.includes("ZipFile(view"));
includes("parent outcome and failure truthfulness",parentBlock,[
 'result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"',
 'result["component_started"] is True and result["component_closed"] is True',
 'attempt["last_started_stage"] == "04-compile"','["PASS","PASS","PASS","FAILED"]',
 'attempt["completed_prefix_requires_separate_root_and_peer_admission"] is True',
 '"child/evidence/compiler-after-native.json" not in files',
 'failed["process"] is None and failed["context_after"] is None',
 'process["returncode"] == 1 and process["timed_out"] is False',
 'stage_raw == self.authority["original_stage03_original"]["body"].encode("utf-8")',
 'self.original_stage03_context = stage["context_after"]'
]);
const parentSourceKeys=[...parentBlock.matchAll(/source\["([^"]+)"\]/g)].map(m=>m[1]);
ok("current391 source reader keys exist in literal writer",parentSourceKeys.every(k=>B(I.producer.host).includes('"'+k+'"')));
const parentResultKeys=[...new Set([...parentBlock.matchAll(/result\["([^"]+)"\]/g)].map(m=>m[1]))],oldClose=block(B(I.producer.host),"close","    ");
for(const key of parentResultKeys)ok("literal current391 host-result field "+key,oldClose.includes('"'+key+'"'));
for(const key of [...new Set([...parentBlock.matchAll(/attempt\["([^"]+)"\]/g)].map(m=>m[1]))])ok("literal current391 native attempt field "+key,B(I.producer.native_controller).includes('"'+key+'"'));
const rtBlock=block(H,"materialize_runtime","    ");
includes("local R95 extraction only",rtBlock,[
 'self.current_parent_authenticated and self.runtime_archive_record is not None',
 'object.__new__(r95.RuntimeBootstrap)','adapter.extract_runtime(runtime_path)',
 'inventory["host_runtime_provider_request_attempts"] == 0',
 'self.runtime_materialization["regular_file_count"] == 4672',
 'adapter.runtime_receipt["manifest_record"]["sha256"]'
]);
ok("same exact runtime source/ZIP/manifest/caps",eq(S.runtime,N.runtime)&&eq(S.runtime_archive_record,pin(AUTH.runtime_zip_record))&&eq(S.runtime_archive_record,pin(N.parent391.exact_runtime_zip_record))&&S.runtime.regular_file_count===4672);
ok("one current physical archive within4GiB",S.parent.artifact.bytes<S.limits.parent_max_archive_bytes&&S.limits.parent_max_archive_bytes===4294967296&&S.limits.parent_expanded_bytes===4294967296);
ok("finite input selection and output envelope",S.limits.selected_parent_snapshot_bytes===67108864&&S.limits.collection_total_bytes===4294967296&&S.limits.collection_file_limit===4096&&S.limits.minimum_free_bytes_before_intake===12884901888);
ok("bounded configured payload does not assert future size",S.producer.payload_byte_cap===4294967296&&S.future.output_artifact===null&&S.future.output_binding===null);
const directBlock=block(H,"prepare_direct_inputs","    "),bindingBlock=block(H,"prepare_component_binding","    ");
includes("exact direct41 preservation and atomic materialization",directBlock,[
 'len(self.input_manifest) == 40',
 '"authority/root-admission.json","root_admission_file","root_admission_record"',
 '"authority/independent-review.json","independent_review_file","independent_review_record"',
 '"original_stage03_context":self.original_stage03_context',
 '"root_admission_record":native_pin(p["root_admission_record"])',
 '"current391_authority_record":native_pin(p["root_admission_record"])',
 'len(seen) == 41','os.rename(staging,self.inputs)'
]);
const receiptText=directBlock.slice(directBlock.indexOf("        receipt = {"),directBlock.indexOf('        member = self.spec["input_validation"]'));
const receiptKeys=[...receiptText.matchAll(/"([^"\n]+)"\s*:/g)].map(m=>m[1]);
ok("exact43 current input-validation fields",receiptKeys.length===43&&new Set(receiptKeys).size===43);
const parentHelper=B(I.component.parent_helper),consumerValidationKeys=[...new Set([...parentHelper.matchAll(/\bvalidation\["([^"]+)"\]/g)].map(m=>m[1]))];
for(const key of consumerValidationKeys)ok("native consumer current receipt field supplied "+key,receiptKeys.includes(key));
const bindingText=bindingBlock.slice(bindingBlock.indexOf("        binding = {"),bindingBlock.indexOf("        require(set(binding)"));
const bindingKeys=[...bindingText.matchAll(/"([^"\n]+)"\s*:/g)].map(m=>m[1]);
ok("exact24 current component binding keys",bindingKeys.length===24&&new Set(bindingKeys).size===24&&eq(bindingKeys.sort(),Object.keys(NI).sort()));
includes("current binding physical carrier and authority joins",bindingBlock,[
 '"current_carrier_record":native_pin(self.archive_record)',
 '"whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"])',
 '"host_input_validation_record":native_pin(self.host_input_validation_record)',
 '"root_parent_admission_record":native_pin(self.spec["parent"]["root_admission_record"])',
 '"independent_parent_review_record":native_pin(self.spec["parent"]["independent_review_record"])',
 '"provider_requests_by_component":0,"accepted_dependency_native_runs":0',
 '"current_native_prior_attempts":3','require(set(binding) == set(inactive)'
]);
ok("no new Foundation-copy original is invented",!bindingBlock.includes("foundation_copy_receipt_record")&&!directBlock.includes('new_json(self.out/"receipts/foundation-copy'));
const execute=block(H,"execute_component","    ");
includes("one selected native component and complete custody protection",execute,[
 'gate = self.component.Actual196AncestryRemainingTwo',
 'self.out/self.spec["paths"]["archive"]',
 'gate.protected_inputs[str(path)] = self.g.file_record(path,limit)',
 'gate.run()','gate.close_receipt(failure)',
 'set(gate.raw_exporter.completed) == expected_raw','len(expected_raw) == 49'
]);
ok("only one current native run and close site",execute.split("gate.run()").length===2&&execute.split("gate.close_receipt(failure)").length===2);
ok("no native subprocess or accepted-source compiler in host",!H.includes("subprocess.")&&!H.includes("lean4checker ")&&!H.includes("gate.stage("));
const exportBlock=block(H,"export_original_component_binding"),cfg=S.host_binding_export;
ok("separate original binding/input schema exact",cfg.schema==="p196-critical-ancestry-remaining2-host-original-binding-input-export-v1"&&exportBlock.includes('cfg["schema"] == "'+cfg.schema+'"'));
ok("separate prefix and transfer IDs literal",cfg.prefix==="ANCESTRY_REMAINING2_HOST_BINDING"&&cfg.first_transfer_id===9400000000&&exportBlock.includes('cfg["prefix"] == "'+cfg.prefix+'"')&&exportBlock.includes('cfg["first_transfer_id"] == 9400000000'));
ok("only present two originals and genuine missing semantics",eq(cfg.members,["receipts/current-component-binding.json","receipts/host-current391-input-validation.json"])&&exportBlock.includes("missing.append(member)")&&exportBlock.includes('if not path.exists() and not path.is_symlink():')&&exportBlock.includes('"missing_originals_synthesized": 0'));
ok("binding export finite byte/time caps",cfg.maximum_files===2&&cfg.per_file_bytes===1048576&&cfg.total_original_bytes===2097152&&cfg.console_bytes===4194304&&cfg.chunk_raw_bytes===12288&&cfg.chunk_base64_bytes===16384&&cfg.wall_seconds===20);
ok("exact separate export success status",exportBlock.includes('"BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED"'));
includes("complete original-byte export",exportBlock,['record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)','identity(raw) == record','emit("BEGIN", header)','emit("CHUNK",','emit("COMPLETE",','emit("EXPORT",']);

const collector=block(H,"collect");
includes("collector failure custody and measured counter distinction",collector,[
 'files,unverified,errors,counts = {},{},[],None','counts is not None',
 'export_original_component_binding(spec,out)','os.rename(path,target)',
 '"UNVERIFIED_DIAGNOSTIC_BYTES"','"PARTIAL_OUTPUT_INVENTORY"',
 '"native_acceptance_claimed_by_collector":False','"optional_companion_selected":False',
 '"whole_current391_member":spec["paths"]["archive"] if verified else None',
 '"observed_remaining2_acceptance":files.get("child/evidence/critical-ancestry3-remaining2-acceptance.json")',
 'require(not errors and not unverified'
]);
ok("small counters and separate export precede large hashing",collector.indexOf('"small-request-counter"')<collector.indexOf("export_original_component_binding(spec,out)")&&collector.indexOf("export_original_component_binding(spec,out)")<collector.indexOf("for directory,dirs,names in os.walk(out"));
ok("direct41 collection bijection required",collector.includes('len(required) == receipt["input_file_count"] == 41')&&collector.includes('if name.startswith(input_prefix)} == set(required)'));
ok("collection cannot claim component acceptance",collector.includes('"native_acceptance_claimed_by_collector":False')&&collector.includes('"collector_native_processes":0'));
ok("workflow preserves full primary on every outcome",F.includes("id: collect\n        if: always()")&&F.includes("id: primary\n        if: always()")&&F.includes("include-hidden-files: true")&&F.includes("compression-level: 0"));
ok("workflow current source gate precedes read token",F.indexOf("remaining2_host.py preflight")<F.indexOf("GH_TOKEN:")&&F.includes("ulimit -v 8388608")&&F.includes("timeout --signal=TERM --kill-after=3s 3300s"));
ok("workflow scopes exact component and host directories",F.includes("/"+S.component.directory+"/")&&F.includes("/"+S.workflow.packet_directory+"/"));
ok("workflow has one primary upload and no optional output",F.split("uses: actions/upload-artifact@v4").length===2&&!F.includes("continue-on-error"));
const projectionSites=[
 'expected_record(records[path],projected(record),path)',
 'expected_record(files[member],projected(self.spec["accepted_context"][name]),',
 'projected(self.spec["accepted_context"]["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.lean"]),',
 'projected(self.spec["accepted_context"]["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.olean"]),',
 'expected_record(actual,projected(record),"Direct accepted context "+name)',
 'expected_record(record,projected(self.input_manifest[relative]),"Complete direct input "+relative)',
 'expected_record(files[input_prefix+relative],projected(expected),"Preserved current direct input "+relative)'
];
includes("all seven native-to-transport expected operand projections",H,projectionSites);
ok("inherited transport expected schema remains literal",block(transport,"expected_record").includes('actual["computed_git_blob"] == expected["computed_git_blob"]'));
ok("native context/copy record schema remains git_blob",H.includes('"git_blob": value["computed_git_blob"]')&&Object.values(S.accepted_context).every(r=>typeof r.git_blob==="string"&&!Object.prototype.hasOwnProperty.call(r,"computed_git_blob")));
ok("projection repair complete old uninvoked source retained",I.pool["26242ace0866478c3ab5c42e5761224d6cd08c12"]!==undefined&&I.projection_correction.host_positioned_edits.length===7&&I.projection_correction.unchanged_spec.computed_git_blob===ref(I.selected.spec));
let repaired=B("26242ace0866478c3ab5c42e5761224d6cd08c12");
for(const edit of I.projection_correction.host_positioned_edits){
 const matched=repaired.slice(edit.offset,edit.offset+edit.removed.length)===edit.removed;
 ok("sequential exact projection repair "+edit.offset,matched);
 if(matched)repaired=repaired.slice(0,edit.offset)+edit.inserted+repaired.slice(edit.offset+edit.removed.length);
}
ok("only the seven expected operands changed in final host",repaired===H);
const inv=I.inverse;
ok("complete source derivation inverse schema",inv.schema==="p196-remaining2-current391-host-complete-source-inverse-v1"&&inv.offset_unit==="ECMASCRIPT_UTF16_CODE_UNITS");
ok("all19 inverse runtime paths match selected publication",eq(inv.pairs.map(p=>p.path).sort(),I.runtime_files.map(p=>p.path).sort())&&inv.summary.pairs===19&&inv.summary.derived_pairs===4&&inv.summary.literal_pairs===15);
let countStages=0,countPositions=0;
for(const pair of inv.pairs){
 ok("inverse full before bytes "+pair.path,eq(pin(W(pair.before_body_ref).record),pin(pair.before_record)));
 ok("inverse full after bytes "+pair.path,eq(pin(W(pair.after_body_ref).record),pin(pair.after_record)));
 let text=B(pair.before_body_ref);
 for(const st of pair.stages){
  countStages++;countPositions+=st.positions.length;
  ok("stage before full identity "+pair.path+"/"+st.number,text===B(st.before_body_ref)&&eq(pin(W(st.before_body_ref).record),pin(st.before_record)));
  const original=text;let ordered=true,prev=-1;
  for(const e of st.positions){if(e.before_offset<prev)ordered=false;prev=e.before_offset+e.removed.length;}
  ok("non-overlapping forward spans "+pair.path+"/"+st.number,ordered);
  for(const e of [...st.positions].reverse()){
   const matched=text.slice(e.before_offset,e.before_offset+e.removed.length)===e.removed;
   ok("forward exact span "+pair.path+"/"+st.number+"/"+e.before_offset,matched);
   if(matched)text=text.slice(0,e.before_offset)+e.inserted+text.slice(e.before_offset+e.removed.length);
  }
  ok("forward complete whole output "+pair.path+"/"+st.number,text===B(st.after_body_ref)&&eq(pin(W(st.after_body_ref).record),pin(st.after_record)));
  let reverse=text;
  for(const e of [...st.positions].reverse()){
   const matched=reverse.slice(e.after_offset,e.after_offset+e.inserted.length)===e.inserted;
   ok("reverse exact span "+pair.path+"/"+st.number+"/"+e.after_offset,matched);
   if(matched)reverse=reverse.slice(0,e.after_offset)+e.removed+reverse.slice(e.after_offset+e.inserted.length);
  }
  ok("reverse complete whole input "+pair.path+"/"+st.number,reverse===original);
 }
 ok("pair final identity "+pair.path,text===B(pair.after_body_ref));
 ok("pair selected runtime identity "+pair.path,I.runtime_files.some(r=>r.path===pair.path&&eq(pin(r.record),pin(pair.after_record))));
}
ok("complete28 stage derivation counts",countStages===28&&inv.summary.stages===countStages&&inv.summary.positions===countPositions);
ok("every inverse/input pool body is complete",Object.keys(I.pool).length===inv.summary.full_body_count);
const retainedIds=["53e42c027008371ea6428dce71867be309f89df0","8d547cee32be8085cacaac0bd487c0607027f446","2abd9b038caa51fbf57589fa1ac0d97e37c130f3","a0813981749b0d2f4685f9fde573ffc45a6a70c7","c9cdfbf53c7b2cb05a8f251f1a9de0aef51f1598","dfcfc78fb3e1550d09cffb9eeb88121bf4d897a4","2736dd6038fefafaae814ae3b6b3135e5886979c","26242ace0866478c3ab5c42e5761224d6cd08c12"];
for(const id of retainedIds)ok("complete historical source retained "+id,typeof I.pool[id]?.body==="string");
ok("native author evidence reused rather than replayed",REVIEW.source_gate.status==="PASS"&&REVIEW.source_gate.check_count===565&&I.invocation_policy.historical_source_or_proof_gate_replays===0);
ok("all forbidden execution/acquisition counts remain0",Object.entries(I.invocation_policy).filter(([k])=>k!=="source_gate").every(([,v])=>v===0));
const failures=checks.filter(c=>!c.pass);
return {schema:"p196-remaining2-current391-host-author-source-checks-v1",status:failures.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_ONLY",
 check_count:checks.length,failed_checks:failures,checks,selected:I.selected,
 scope:{fresh_modules:2,full_endpoints:4,arguments:15,stages:6,native_originals:49,separate_originals:2,direct_input_files:41,source_preflight_files:18,runtime_files:19},
 historical_authority:{root:I.authority.root_final,peer:I.authority.peer,stage03:I.authority.stage03},
 native_prior:{attempts:3,wall_seconds:201,cpu_seconds:152},future_execution_unbound:true,
 native_accepted:false,selected_source_or_proof_execution:0,actual_decoder_or_fixture_invocations:0,
 historical_gate_replays:0,provider_original_or_archive_acquisitions:0,ref_mutations:0,
 qualification:"Pure source/data/inverse validation only. Unheld current391 archive, binding and object bytes are not fetched or synthesized; future genuine authentication and native admission remain separate."};
}
