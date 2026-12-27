function checkHighRay28Current395OuterSource(input,U) {
"use strict";
const checks=[],failures=[];
function check(label,ok,detail=null){const row={id:checks.length+1,label,pass:!!ok};if(detail!==null)row.detail=detail;checks.push(row);if(!ok)failures.push(row);}
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
const eq=(a,b)=>same(canonical(a),canonical(b));
const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
const id=raw=>U.rawIdentity(U.utf8Encode(raw,16777216));
const pool=input.inverse.pool;
function body(role){const r=input.selected[role];if(!r)throw Error("Missing selected "+role);const a=pool[r.computed_git_blob];if(!a)throw Error("Missing whole body "+role);return a.body;}
function json(role){return JSON.parse(body(role));}
function has(s,t,label){check(label,s.includes(t));}
function absent(s,t,label){check(label,!s.includes(t));}
function block(s,needle){const start=s.indexOf(needle);if(start<0)throw Error("Missing block "+needle);const lineStart=s.lastIndexOf("\n",start)+1;const indent=start-lineStart+(needle.match(/^ */)||[""])[0].length;let end=s.length;const rest=s.slice(start+needle.length);const rx=/\n( *)(?:def |class )/g;for(const m of rest.matchAll(rx)){if(m[1].length<=indent){end=start+needle.length+m.index;break;}}return s.slice(start,end);}
function lex(s,balanced=true){
 const out=[],stack=[];let i=0;
 while(i<s.length){let c=s[i];if(/\s/.test(c)){i++;continue;}if(c==="#"){while(i<s.length&&s[i]!=="\n")i++;continue;}
 if(c==="'"||c==='"'){const start=i,q=c,triple=s.slice(i,i+3)===c.repeat(3),mark=triple?c.repeat(3):c;i+=mark.length;let val="",closed=false;
  while(i<s.length){if(s[i]==="\\"){val+=s.slice(i,i+2);i+=2;continue;}if(s.slice(i,i+mark.length)===mark){i+=mark.length;closed=true;break;}val+=s[i++];}
  if(!closed)throw Error("Unterminated Python string at "+start);out.push({type:"string",value:val,start,end:i});continue;}
 const start=i;if(/[A-Za-z_]/.test(c)){while(i<s.length&&/[A-Za-z_0-9]/.test(s[i]))i++;out.push({type:"name",value:s.slice(start,i),start,end:i});continue;}
 if(/[0-9]/.test(c)){while(i<s.length&&/[A-Za-z_0-9.]/.test(s[i]))i++;out.push({type:"number",value:s.slice(start,i),start,end:i});continue;}
 i++;out.push({type:"symbol",value:c,start,end:i});
 if(balanced&&"([{".includes(c))stack.push(c);if(balanced&&")]}".includes(c)){const p=stack.pop();if("([{".indexOf(p)!==")]}".indexOf(c))throw Error("Python bracket mismatch at "+start);}
 }
 if(stack.length)throw Error("Unclosed Python bracket");return out;
}
function dict(s,needle){
 const n=s.indexOf(needle);if(n<0)throw Error("Missing dictionary anchor "+needle);const start=s.indexOf("{",n+needle.length);if(start<0)throw Error("Missing dictionary brace "+needle);
 const t=lex(s.slice(start),false);let depth=0,end=null,keys=[];
 for(let i=0;i<t.length;i++){const q=t[i];if(q.type==="symbol"&&"([{".includes(q.value))depth++;
  if(depth===1&&q.type==="string"&&t[i+1]?.value===":")keys.push(q.value);
  if(q.type==="symbol"&&")]}".includes(q.value)){depth--;if(depth===0){end=start+q.end;break;}}}
 if(end===null)throw Error("Unbounded dictionary "+needle);return{keys,body:s.slice(start,end)};
}
function reads(s,name){const rx=new RegExp("\\b"+name+"\\[([\"'])"+"([^\"']+)"+"\\1\\]","g");return [...new Set([...s.matchAll(rx)].map(m=>m[2]))];}
function assertReads(label,reader,name,writerKeys){const keys=new Set(writerKeys);for(const k of reads(reader,name))check(label+"."+k,keys.has(k));}
function apply(raw,positions,forward){let s=raw;const rows=[...positions].sort((a,b)=>(forward?b.before_utf16_offset-a.before_utf16_offset:b.after_utf16_offset-a.after_utf16_offset));for(const p of rows){const at=forward?p.before_utf16_offset:p.after_utf16_offset,old=forward?p.old_text:p.new_text,neo=forward?p.new_text:p.old_text;if(s.slice(at,at+old.length)!==old)throw Error("Inverse span mismatch");s=s.slice(0,at)+neo+s.slice(at+old.length);}return s;}
try {
 check("source input status",input.status==="COMPLETE_SOURCE_INPUT_GENUINE395_BOUND_NO_CURRENT_EXECUTION");
 check("all forbidden execution counters zero",Object.values(input.operations).every(x=>x===0));
 for(const [git,a] of Object.entries(pool)){check("whole pool identity "+git,eq(id(a.body),a.record)&&git===a.record.computed_git_blob);}
 for(const [role,r] of Object.entries(input.selected)){const a=pool[r.computed_git_blob];if(a)check("selected identity "+role,eq(a.record,r));else if(role==="contract")check("selected contract identity",eq(r,input.contract.record));else check("selected whole body exists "+role,false);}
 const groups=[...input.inverse.pairs,...input.inverse.preseal_corrections.flatMap(x=>x.pairs)];
 for(const p of groups){const before=pool[p.before.computed_git_blob],after=pool[p.after.computed_git_blob];check("pair whole bodies "+p.role,!!before&&!!after);if(!before||!after)continue;
  let lastBefore=-1,lastAfter=-1;for(const q of p.positions){check("position source "+p.role+" "+q.before_utf16_offset,before.body.slice(q.before_utf16_offset,q.before_utf16_offset+q.old_text.length)===q.old_text&&after.body.slice(q.after_utf16_offset,q.after_utf16_offset+q.new_text.length)===q.new_text);check("position order "+p.role+" "+q.after_utf16_offset,q.before_utf16_offset>=lastBefore&&q.after_utf16_offset>=lastAfter);lastBefore=q.before_utf16_offset+q.old_text.length;lastAfter=q.after_utf16_offset+q.new_text.length;}
  check("full forward "+p.role,apply(before.body,p.positions,true)===after.body);check("full inverse "+p.role,apply(after.body,p.positions,false)===before.body);}
 const counts=input.inverse.counts,cp=input.inverse.preseal_corrections.flatMap(x=>x.pairs);
 check("runtime inverse counts",counts.runtime_pairs===28&&counts.changed_pairs===5&&counts.literal_pairs===23&&input.inverse.pairs.length===28);
 check("complete positioned counts",counts.positions===input.inverse.pairs.reduce((n,p)=>n+p.positions.length,0)&&counts.correction_pairs===cp.length&&counts.correction_positions===cp.reduce((n,p)=>n+p.positions.length,0)&&counts.pooled_bodies===Object.keys(pool).length);
 const host=body("host"),spec=json("spec"),workflow=body("workflow"),inactive=json("inactive"),authority=json("selectedAuthority"),template=json("authorityTemplate");
 const donor=body("donorHost"),producer=json("donorSpec"),native=body("nativeController"),scope=json("nativeScope"),nativeInactive=json("nativeInactive"),api=json("nativeAPI"),review=json("nativeAuthorReview"),transport=body("transport"),runtimeHelper=body("runtimeHelper");
 const contract=JSON.parse(input.contract.body);
 check("contract complete bytes",eq(id(input.contract.body),input.contract.record));
 check("Python source lexical brackets",lex(host).length>1000);
 check("source closure counts",input.runtime_files.length===28&&spec.source_files.length===24&&spec.source_file_count===24&&spec.source_preflight_count===27);
 check("unique selected paths",new Set(input.runtime_files.map(x=>x.path)).size===28&&new Set(spec.source_files.map(x=>x.path)).size===24);
 const byPath=Object.fromEntries(input.runtime_files.map(x=>[x.path,x]));
 for(const row of input.runtime_files){check("runtime full body "+row.path,eq(pool[row.record.computed_git_blob]?.record,row.record));}
 for(const row of spec.source_files){check("supplied source closure "+row.path,eq(pin(row),byPath[row.path]?.record));}
 for(const row of input.inverse.pairs.filter(p=>p.kind==="literal-copy"))check("literal dependency "+row.path,row.before.computed_git_blob===row.after.computed_git_blob&&row.positions.length===0);
 for(const k of ["host","spec","workflow","inactive"])check("contract selected "+k,eq(contract.selected[k],input.selected[k]));
 check("spec literal host pin",host.includes('SPEC_GIT = "'+input.selected.spec.computed_git_blob+'"'));
 check("workflow exact host/spec",workflow.includes(input.selected.host.computed_git_blob)&&workflow.includes(input.selected.spec.computed_git_blob));
 check("inactive exact quartet",inactive.controller_git_blob===input.selected.host.computed_git_blob&&inactive.spec_git_blob===input.selected.spec.computed_git_blob&&inactive.workflow_git_blob===input.selected.workflow.computed_git_blob);
 check("inactive current authority",inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null);
 check("new actual placeholders",Object.values(spec.future).every(v=>v===null)&&scope.future_current_execution===null&&scope.future_carrier_authority===null&&scope.future_foundation_copy===null);
 check("new cohort zero prior",eq(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0})&&eq(spec.native_prior_debits,scope.prior_native_costs));
 check("new finite group1200",eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(spec.native_group_caps,scope.native_group_caps));
 check("native finite8GiB onecpu audit60",scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1&&scope.limits.per_audit_wall_seconds===60&&scope.limits.cleanup_wall_seconds===3&&scope.limits.default_stack_unchanged===true);
 check("context/full scope",eq(spec.counts,{new_modules:2,full_endpoints:2,explicit_arguments:28,native_stages:6,compiler_observations:2,success_native_originals:49,retained_parent_objects:1,retained_parent_context_files:2,initial_objects:1,initial_context_files:6,final_objects:3,final_context_files:8,direct_input_files:3,accepted_dependency_native_runs:0,other_parent_project_objects:0,older_archive_extractions:0,current_carrier_requests:1,historical_endpoint_requests:0}));
 check("native APIs literal",eq(api.selected,{controller:input.selected.nativeController,scope:input.selected.nativeScope,inactive:input.selected.nativeInactive})&&eq(spec.component.native_counts,scope.counts)&&eq(api.counts,scope.counts));
 check("native source author exact",review.schema===spec.component.native_source_review_schema&&review.status===spec.component.native_source_review_status&&eq(review.selected,{controller:input.selected.nativeController,scope:input.selected.nativeScope,inactive:input.selected.nativeInactive}));
 check("Foundation only native imports",scope.targets.length===2&&scope.infrastructure.length===0&&scope.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])&&t.full_statements.length===1&&t.full_statements[0].explicit_arguments===14));
 const nativeTextRows=scope.targets.flatMap(t=>[t.source,t.audit]);for(const r of nativeTextRows){const row=byPath[spec.component.directory+"/"+r.path];check("literal full source/audit "+r.path,eq(row?.record,pin(r)));}
 check("strict current native selected",input.selected.nativeController.computed_git_blob==="97d26360f6dff4a2b0aa0c25a5feabac55300c01"&&input.selected.nativeScope.computed_git_blob==="29da16565a641849f1e1d11c101d4722abe45d04"&&input.selected.nativeInactive.computed_git_blob==="8426941efc7459f40fd5f9c1f4159f53be9ec0d2");

 const p=spec.parent,a=authority;
 check("bound parent source state",spec.state==="ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"&&spec.root_authority_source_pending===false&&spec.component_source_files_pending===false);
 check("genuine authority raw pin",input.selected.selectedAuthority.computed_git_blob==="8413018e368d9c2ec3210c096802906d55b34f51"&&eq(p.runtime_authority_record,input.selected.selectedAuthority));
 check("historical amended NULL authority preserved",template.state==="INACTIVE_SOURCE_ONLY_CURRENT395_OBSERVATIONS_UNBOUND"&&template.current_execution===null&&template.primary_artifact===null&&template.completed_prefix===null);
 check("genuine authority schema",a.schema==="p196-foundation-high-ray28-current395-runtime-authority-v1"&&a.state==="ROOT_BOUND_GENUINE_CURRENT395_RUNTIME_CUSTODY");
 check("exact parent execution",eq(a.current_execution,{source_commit:p.source_commit,base_commit:p.base_commit,run_id:p.run_id,job_id:p.job_id,attempt:p.attempt,terminal_conclusion:p.terminal_conclusion})&&p.run_id===52152918145&&p.job_id===161267797124&&p.terminal_conclusion==="failure"&&p.attempt===1);
 check("exact physical395 artifact",eq(a.primary_artifact,{...p.artifact,name:p.artifact_name})&&p.artifact.id===17993477506&&p.artifact.bytes===3057620359&&p.artifact.sha256==="4ff88529316eb53d8c3073a6fcde9a21dba6c52abd4ff72b2776ded1a62239b8");
 check("exact original binding observation",eq(a.primary_binding_record,p.primary_binding_record)&&p.primary_binding_record.computed_git_blob==="3235b87707e40654b12a420790de572801a1b363"&&p.payload_files===389&&p.regular_files===390);
 check("exact original activation",eq(a.original_parent_activation_record,p.activation_record)&&p.activation_record.computed_git_blob==="3ccd27e94f117c4cac4b3962ea78573c36a527a7");
 check("artifact-only source/result qualification",a.source_preflight_record===null&&a.host_result_record===null&&a.archive_body_previously_held===false&&a.primary_binding_body_previously_held===false&&p.archive_body_held===false&&p.binding_body_held===false);
 check("parent native nonrequirement",a.native_acceptance_required===false&&p.native_acceptance_required===false&&a.parent_target_objects_authorized===0&&a.historical_archive_extractions===0);
 check("exact current395 direct runtime",eq(a.exact_runtime_zip_record,spec.runtime_archive_record)&&spec.runtime_archive_record.computed_git_blob==="8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68"&&spec.runtime_archive_record.bytes===563141676);
 check("exact Foundation authority",eq(a.foundation_authority,spec.foundation.authority_record)&&eq(a.foundation_context,spec.foundation.context)&&Object.keys(a.foundation_context).length===2);
 check("exact historical producer authority",eq(a.producer,Object.fromEntries(["host","spec","workflow","source_records"].map(k=>[k,spec.producer[k]]))));
 const requiredParent=["root_host_custody_review_record","terminal_jobs_record","terminal_run_record","artifact_metadata_record","current_input_validation_record"];
 for(const k of requiredParent)check("parent complete observation "+k,a[k]&&Number.isSafeInteger(a[k].bytes)&&a[k].bytes>0&&/^[a-f0-9]{40}$/.test(a[k].computed_git_blob)&&/^[a-f0-9]{64}$/.test(a[k].sha256));
 check("inactive selected parent only",inactive.parent_artifact_id===p.artifact.id);
 const loadBlock=block(host,"def load_spec("),parentBlock=block(host,"def require_parent("),authorityBlock=block(host,"def validate_runtime_authority("),preflight=block(host,"def source_preflight(");
 has(parentBlock,'spec["state"] == "ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"',"entry parent state exactly selected");
 has(preflight,"require_parent(spec)","entry requires parent before current preparation");
 check("entry authority before imports and requests",preflight.indexOf("authority = validate_runtime_authority")<preflight.indexOf("component = verified_module"));
 absent(preflight,"GH_TOKEN","preflight no provider token");
 has(host,'a["primary_artifact"] == dict(p["artifact"],name=p["artifact_name"])',"genuine four-field artifact compared exactly");
 has(authorityBlock,'a["source_preflight_record"] is None and a["host_result_record"] is None',"artifact-only fields never fabricated");
 const authorityShape=reads(authorityBlock,"a");for(const key of authorityShape)check("authority reader field "+key,Object.hasOwn(a,key));
 const fixedProducer={...Object.fromEntries(producer.source_files.map(r=>[r.path,pin(r)])),[producer.workflow.controller_path]:input.selected.donorHost,[producer.workflow.spec_path]:input.selected.donorSpec,[producer.workflow.inactive_path]:input.selected.donorWorkflow};
 check("literal producer eighteen-record map",eq(fixedProducer,spec.producer.source_records)&&Object.keys(fixedProducer).length===18);
 check("literal workflow metadata preserved",eq(producer.workflow,spec.producer.workflow)&&!Object.hasOwn(spec.producer.workflow,"computed_git_blob"));
 has(loadBlock,'producer["source_records"][producer["workflow"]["inactive_path"]]["computed_git_blob"]',"workflow record lookup uses actual writer map");
 has(preflight,'spec["producer"]["source_records"][producer_spec["workflow"]["inactive_path"]]',"preflight producer workflow join uses actual record");
 const wr=spec.source_files.find(r=>r.path.endsWith("/producer/current395-workflow.original.yml"));
 check("workflow source row is complete record",eq(pin(wr),input.selected.donorWorkflow));
 check("source scope runtime identical",eq(spec.runtime,producer.runtime)&&eq(spec.runtime,scope.runtime)&&eq(spec.native_limits,scope.limits));
 const authCurrent=block(host,"    def authenticate_current395("),validateOld=block(host,"    def validate_preserved_current395(");
 const oldCollect=block(donor,"def collect("),oldClose=block(donor,"    def close("),oldPreflight=block(donor,"def source_preflight(");
 const oldCollectKeys=dict(oldCollect,"    result =").keys;
 assertReads("current395 collector reader",authCurrent,"b",oldCollectKeys);
 const oldCloseKeys=[...dict(oldClose,'new_json(self.out/"receipts/host-result.json",').keys,"source_commit","base_commit","run_id","attempt"];
 assertReads("current395 host-result reader",validateOld,"result",oldCloseKeys);
 const oldValidationKeys=dict(donor,"        receipt =").keys;
 assertReads("current395 direct validation reader",validateOld,"validation",oldValidationKeys);
 const originalRuntime=block(runtimeHelper,"    def extract_runtime(");
 const materializationKeys=dict(originalRuntime,"        inventory =").keys;
 assertReads("R95 materialization reader",validateOld,"materialization",materializationKeys);
 function kwargs(s,needle){const at=s.indexOf(needle);if(at<0)throw Error("Missing kwargs "+needle);const start=s.indexOf("(",at+needle.length);const ts=lex(s.slice(start),false),out=[];let depth=0;for(let i=0;i<ts.length;i++){const t=ts[i];if(t.type==="symbol"&&"([{".includes(t.value))depth++;if(depth===1&&t.type==="name"&&ts[i+1]?.value==="=")out.push(t.value);if(t.type==="symbol"&&")]}".includes(t.value)){depth--;if(depth===0)break;}}return out;}
 const environmentKeys=dict(block(transport,"def current_environment("),"return ").keys;
 const oldSourceKeys=[...environmentKeys,...kwargs(oldPreflight,"source.update")];
 assertReads("original395 preflight reader",validateOld,"source",oldSourceKeys);
 check("original source count18",spec.producer.selected_source_files===18&&spec.producer.source_records[producer.workflow.controller_path].computed_git_blob===input.selected.donorHost.computed_git_blob);
 for(const [label,s,required] of [["current395 auth",authCurrent,["Whole current395","Current395 complete inventory","Complete current395 payload and ZIP must be an exact bijection"]],["parent original read",validateOld,["Original in-progress observation","Current395 original direct custody result","Current395 original direct-input validation"]]])for(const q of required)has(s,q,label+" guard "+q);
 has(authCurrent,'set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"}',"whole ZIP member bijection");
 has(authCurrent,'for name,record in sorted(files.items()):',"all current payload members streamed");
 has(authCurrent,'actual = self.stream_member(archive,members[prefix+name],projected(record),destination)',"bounded per-member byte authentication");
 has(authCurrent,'name.startswith(("source/","receipts/","metadata/","child/evidence/"))',"bounded complete selected evidence families");
 has(authCurrent,'not any(name.endswith(".zip") for name in selected)',"no selected nested archive copy");
 has(authCurrent,'source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}',"exact flattened producer source projection");
 has(validateOld,'result["current391_authenticated"] is True',"historical current391 result key preserved");
 has(authCurrent,'"observed_current391_input_validation":producer["input_validation_member"]',"historical collector input receipt key preserved");
 has(validateOld,'observed["status"] == "in_progress"',"original job snapshot status preserved");
 has(validateOld,'self.validate_completed_prefix(files)',"completed prefix validation occurs before parent receipt");
 check("current artifact must precede local runtime",block(host,"    def run(self):").indexOf("self.authenticate_current395(path)")<block(host,"    def run(self):").indexOf("self.materialize_runtime()"));
 check("current runtime precedes native",block(host,"    def run(self):").indexOf("self.materialize_runtime()")<block(host,"    def run(self):").indexOf("self.execute_component()"));

 const cpAuthority=a.completed_prefix,priorScope=JSON.parse(input.parent_native_scope_original.body);
 check("whole literal current395 native scope",eq(id(input.parent_native_scope_original.body),input.parent_native_scope_original.record)&&input.parent_native_scope_original.record.computed_git_blob===producer.component.scope.computed_git_blob);
 check("completed395 authority status",cpAuthority.status==="ROOT_AND_INDEPENDENT_ACCEPTED_CURRENT395_GENERIC_PREFIX_ONLY"&&cpAuthority.accepted_objects===3&&cpAuthority.accepted_files===8);
 for(const [k,git] of Object.entries({root_prefix_review_record:"2ba3a2ccce435217f9ee0adb9286c77a28b735ab",independent_review_record:"af23922a20851fa47e3fa306f581cc97a9296c45",original_stage03_record:"12a0f751bd60210c800c74a6bd5bb51a3fc20384"}))check("completed395 exact "+k,cpAuthority[k].computed_git_blob===git);
 check("whole stage03 byte identity",eq(id(cpAuthority.original_stage03_body),cpAuthority.original_stage03_record));
 const stage=U.parseLosslessJSON(cpAuthority.original_stage03_body).value;
 check("whole original epoch lossless equality",U.equalLosslessValues(stage.context_before,stage.context_after));
 check("original stage03 genuine accepted generic audit",stage.schema==="p196-original18-native-stage-v1"&&stage.status==="PASS"&&stage.kind==="audit"&&stage.module===priorScope.targets[0].module&&stage.error===null);
 check("original epoch remains lossless",typeof stage.context_after["P196/Foundations/LychrelDigitSums.lean"].mtime_ns==="object"&&stage.context_after["P196/Foundations/LychrelDigitSums.lean"].mtime_ns.source==="1798396415554364860");
 const first=priorScope.targets[0],failed=priorScope.targets[1],accepted=cpAuthority.accepted_context,ctx=stage.context_after;
 const wanted=[...Object.keys(priorScope.parent391.accepted_context),first.context_source,first.context_audit,first.context_object];
 const excluded=[failed.context_source,failed.context_audit];
 check("exact accepted8 and excluded2 path projection",eq(Object.keys(accepted).sort(),wanted.sort())&&eq(cpAuthority.excluded_uncompiled_context_paths.slice().sort(),excluded.sort())&&Object.keys(ctx).length===10&&eq(Object.keys(ctx).sort(),[...wanted,...excluded].sort()));
 check("failed wrapper object absent from accepted/original epoch",!Object.hasOwn(ctx,failed.context_object)&&!Object.hasOwn(accepted,failed.context_object));
 for(const [name,r] of Object.entries(accepted))check("completed395 exact accepted byte projection "+name,eq(pin(r),pin(ctx[name])));
 for(const [name,r] of Object.entries(priorScope.parent391.accepted_context))check("earlier accepted391 bytes preserved "+name,eq(pin(r),pin(accepted[name])));
 check("completed generic source/audit literal",eq(pin(accepted[first.context_source]),pin(first.source))&&eq(pin(accepted[first.context_audit]),pin(first.audit)));
 check("completed projection exact3 objects",Object.keys(accepted).filter(x=>x.endsWith(".olean")).length===3);
 check("historical ancestry charges separate",eq(cpAuthority.cumulative_native_prior_costs,{attempts:4,wall_seconds:231,cpu_seconds:157})&&eq(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0}));
 const prefixBlock=block(host,"    def validate_completed_prefix(");
 has(prefixBlock,'stage_raw == prefix["original_stage03_body"].encode("utf-8",errors="strict")',"actual archive original stage03 must match raw authority");
 has(prefixBlock,'byte_context(self.parent_context_custody_records) == context',"complete ten-file parent context must match original epoch");
 has(prefixBlock,'failed["context_object"] not in context',"failed wrapper never silently enters accepted custody");
 has(prefixBlock,'"parent_target_objects_installed_into_high_ray28":0',"accepted395 prefix remains outside new native context");
 has(prefixBlock,'"new_mathematical_credit_by_host":0',"custody projection creates no new proof credit");
 const expectedArchiveRoot="p196-critical-ancestry-remaining2-current391-evidence/";
 check("exact parent/output layouts",p.archive_prefix===expectedArchiveRoot&&spec.producer.current_runtime_member==="runtime-cache/exact-r95.zip"&&spec.producer.current_context_prefix==="child/context/"&&spec.paths.archive==="original/current395-primary.zip");
 check("exact retained custody prefix",spec.parent_context_custody.output_prefix==="parent395/context-original/"&&spec.parent_context_custody.installed_into_new_native_context===false&&spec.parent_context_custody.native_admission_claimed===false);
 const runtimeBlock=block(host,"    def materialize_runtime("),directBlock=block(host,"    def prepare_direct_inputs("),bindBlock=block(host,"    def prepare_component_binding("),execute=block(host,"    def execute_component("),run=block(host,"    def run(self):");
 has(runtimeBlock,"object.__new__(r95.RuntimeBootstrap)","literal R95 class adapter");
 for(const k of ["spec","runtime","scope","g","archive_record","out","counts","remaining","event"])check("R95 adapter explicit attribute "+k,new RegExp("\\badapter\\."+k+"\\b").test(runtimeBlock));
 const runtimeFields=[...new Set([...originalRuntime.matchAll(/self\.([A-Za-z_]\w*)/g)].map(m=>m[1]))];
 check("exact extractor adapter fields",eq(runtimeFields.slice().sort(),["spec","runtime","zip_member","remaining","g","scope","out","archive_record","counts","runtime_receipt","event"].sort()));
 has(runtimeHelper,"    def zip_member(","remaining helper method exists on exact class");
 has(runtimeBlock,'adapter.counts = {"runtime_archive_endpoint_request_attempts":0}',"runtime no provider acquisition");
 has(runtimeBlock,"inventory = adapter.extract_runtime(runtime_path)","direct exact runtime local materialization");
 has(directBlock,'for name,expected in self.spec["foundation"]["context"].items():',"only Foundation pair copied");
 has(directBlock,'len(seen) == 3',"complete three-file direct input enforced");
 has(directBlock,'os.rename(staging,self.inputs)',"same-filesystem direct input relocation");
 const copyKeys=dict(directBlock,"        copy =").keys.concat(["source_commit","base_commit","run_id","attempt"]);
 check("literal copy30 constructor key set",copyKeys.length===30&&new Set(copyKeys).size===30&&eq(copyKeys.slice().sort(),scope.foundation_copy_contract.required_fields.slice().sort()));
 check("copy contract schema and zero history",spec.foundation_copy_contract.schema==="p196-foundation-high-ray28-foundation-copy-v1"&&eq(Object.fromEntries(["schema","status","required_fields","qualification"].map(k=>[k,spec.foundation_copy_contract[k]])),scope.foundation_copy_contract));
 absent(directBlock,"compact_fully_authenticated","no false historical compact authentication");
 has(directBlock,'"historical_archive_extractions":0',"copy declares no historical extraction");
 has(directBlock,'"current_native_prior_attempts":0',"copy new cohort prior0");
 const bindingKeys=dict(bindBlock,"        binding =").keys;
 check("native binding exact23 keys",bindingKeys.length===23&&new Set(bindingKeys).size===23&&eq(bindingKeys.slice().sort(),Object.keys(nativeInactive).sort())&&eq(bindingKeys.slice().sort(),api.binding.keys.slice().sort()));
 check("native inactive14 current NULLs",api.binding.current_null_fields.length===14&&api.binding.current_null_fields.every(k=>nativeInactive[k]===null));
 has(bindBlock,"self.component.check_binding(binding,self.scope)","literal native check_binding invoked before use");
 has(execute,"gate = self.component.FoundationHighRay28(self.scope,self.scope_raw,binding,raw)","exact native constructor");
 has(execute,"gate.run()","native run delegation retained");
 has(execute,"gate.close_receipt(failure)","native close delegation retained");
 has(execute,"gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {}","no preinstalled parent target objects");
 check("component binding prepared before native",execute.indexOf("self.prepare_component_binding()")<execute.indexOf("FoundationHighRay28("));
 const protection=dict(execute,"        protected =").body;
 absent(protection,'self.spec["paths"]["archive"]',"whole archive not duplicate registered");
 has(execute,'gate.protected_inputs[str(path)] = actual',"other custody byte+epoch protection");
 const engine=pool["c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a"].body;
 has(engine,"if self.carrier_path is not None:","literal native separate whole-carrier protection");
 has(engine,'file_record(self.carrier_path, old["bytes"]) == old',"literal whole-carrier rehash guard");
 has(native,'self.carrier_path =',"native carrier path assigned");
 has(execute,'set(gate.raw_exporter.completed) == expected_raw',"complete native output success guard");
 has(execute,'not gate.raw_exporter.missing_members and not gate.export_errors',"missing native originals fail closed");
 const members=new Set(scope.output_contract.extra_native_members);
 for(const name of ["compiler-before-native","compiler-after-native"]){members.add(name+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.add("stages/"+name+"/"+tail);}
 for(const name of scope.output_contract.native_stage_prefixes){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.add("stages/"+name+"/"+tail);for(const prefix of ["stage-inputs","stage-results"])members.add(prefix+"/"+name+".json");}
 check("derived native49 exact output API",members.size===49&&eq([...members].sort(),api.output.native_raw_members.slice().sort()));
 check("exact six stage sequence",eq(scope.output_contract.native_stage_prefixes,["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit"]));
 check("separate2 outside native49",scope.output_contract.separate_host_originals_added_to_native===false&&scope.output_contract.separate_host_originals.every(n=>!members.has(n)));
 const exportCfg=spec.host_binding_export,exportBlock=block(host,"def export_original_component_binding(");
 check("separate original protocol",exportCfg.schema==="p196-foundation-high-ray28-host-original-binding-copy-export-v1"&&exportCfg.prefix==="HIGH_RAY28_HOST_BINDING"&&exportCfg.first_transfer_id===9500000000&&eq(exportCfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]));
 check("separate bounded original framing",exportCfg.maximum_files===2&&exportCfg.per_file_bytes===1048576&&exportCfg.total_original_bytes===2097152&&exportCfg.console_bytes===4194304&&exportCfg.chunk_raw_bytes===12288&&exportCfg.chunk_base64_bytes===16384&&exportCfg.wall_seconds===20&&exportCfg.native_raw_members_added===0);
 for(const t of ['"native_raw_members_added": 0','"missing_originals_synthesized": 0','"original_bytes_rewritten": 0'])has(exportBlock,t,"separate honest export "+t);
 check("native source exporter literal",scope.helpers.some(r=>r.record.git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91")||scope.helpers.some(r=>r.record.computed_git_blob==="690777b2d99c3ea6284581dbe5f4f1c423d58e91"));
 has(workflow,"if: always()","failure custody workflow retained");
 has(workflow,"ulimit -v 8388608","strict8GiB wrapper");
 has(workflow,"timeout --signal=TERM --kill-after=3s 3300s","bounded host process");
 has(workflow,"compression-level: 0","no hidden recompression dependency");
 absent(workflow,"compact","primary-only workflow no companion invocation");

 const collect=block(host,"def collect("),close=block(host,"    def close(");
 for(const [s,t,l] of [
 [collect,'os.rename(path,target)',"custody relocation once"],
 [collect,'path.stat().st_dev == out.stat().st_dev',"same filesystem custody"],
 [collect,'fallback.append(str(path))',"honest relocation fallback"],
 [collect,'unverified[member] = {"classification":"UNVERIFIED_DIAGNOSTIC_BYTES"',"unverified bytes retained"],
 [collect,'"status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY"',"complete/partial distinction"],
 [collect,'"native_acceptance_claimed_by_collector":False',"collector no admission"],
 [collect,'"optional_companion_selected":False',"no companion claim"],
 [collect,'"expanded_runtime_upload_required":False',"expanded runtime not uploaded"],
 [collect,'total <= spec["limits"]["collection_total_bytes"]',"finite output byte cap"],
 [collect,'len(files)+len(unverified) < spec["limits"]["collection_file_limit"]',"finite file cap"],
 [collect,'require(not errors and not unverified',"partial inventory rejects success"]
 ])has(s,t,l);
 const bindingOut=dict(collect,"    result ="),closeOut=dict(close,'new_json(self.out/"receipts/host-result.json",');
 check("new custody completed-prefix field",bindingOut.keys.includes("completed_prefix_custody")&&closeOut.keys.includes("completed_prefix_custody"));
 assertReads("current collector copy fields",collect,"copy",scope.foundation_copy_contract.required_fields);
 const runtimeReceiptKeys=dict(validateOld,'self.parent_validation_record = new_json(').keys;
 assertReads("current collector parent receipt fields",collect,"validation",runtimeReceiptKeys);
 const cpKeys=dict(prefixBlock,"        self.completed_prefix_custody =").keys;
 assertReads("current collector completed-prefix fields",collect,"completed_prefix",cpKeys);
 check("single whole current ZIP reader",([...host.matchAll(/zipfile\.ZipFile\s*\(/g)]).length===1);
 for(const t of ["CompactInput(","acquire_runtime(","extractall(","restore_parent("])absent(host,t,"no historical operation "+t);
 has(run,"self.current_job(token)","single current job before intake");has(run,"path = self.acquire(token)","sole current intake");
 check("sole acquisition call site",([...host.matchAll(/self\.acquire\(token\)/g)]).length===1);
 check("transport helper literal",input.selected.transport.computed_git_blob==="cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5");
 check("runtime helper literal",input.selected.runtimeHelper.computed_git_blob==="9508f5a49a780be7e3a6f3bc698c6cf46ebae62c");
 const lim=spec.limits;
 check("finite custody limits",lim.parent_max_archive_bytes===4294967296&&lim.parent_expanded_bytes===4294967296&&lim.collection_total_bytes===4294967296&&lim.parent_regular_files===4096&&lim.collection_file_limit===4096&&lim.collection_wall_seconds===300);
 check("finite prepare/runtime limits",lim.prepare_wall_seconds===1800&&lim.overall_host_wall_seconds===3300&&lim.download_wall_seconds===600&&lim.runtime_total_file_bytes===8589934592&&lim.selected_parent_snapshot_bytes===67108864&&lim.minimum_free_bytes_before_intake===12884901888);
 const plan=input.finite_output_planning,terms=plan.terms;
 const parentBytes=Object.values(ctx).reduce((n,r)=>n+r.bytes,0),foundationBytes=Object.values(spec.foundation.context).reduce((n,r)=>n+r.bytes,0);
 check("output fixed recorded terms",terms.whole_current395===p.artifact.bytes&&terms.exact_runtime===spec.runtime_archive_record.bytes&&terms.original_parent_context===parentBytes&&terms.new_input_and_native_foundation_copies===foundationBytes*2);
 check("output source/snapshot terms",terms.current_source_snapshot===input.runtime_files.reduce((n,r)=>n+r.record.bytes,0)&&terms.parent_snapshot_max===lim.selected_parent_snapshot_bytes);
 const total=Object.entries(terms).filter(([k])=>k!=="collection_cap").reduce((n,[,v])=>n+v,0);
 check("output planning arithmetic",terms.planning_current_native_and_metadata_reserve===268435456&&terms.collection_cap===lim.collection_total_bytes&&total===plan.predicted_planning_envelope_bytes&&terms.collection_cap-total===plan.headroom_bytes&&plan.headroom_bytes>0);
 check("planning not native observation",plan.source_only===true&&plan.actual_output_observed===false&&plan.qualification.includes("not a measured output or a guarantee")&&plan.qualification.includes("fresh size assessment"));
 check("old gates not rerun",input.literal_native_authority.gate614_rerun===false&&input.reused_outer_peer.independent1781_rerun===false);
 check("artifact-only correction history",input.inverse.preseal_corrections.some(g=>g.schema==="p196-high-ray28-preseal-artifact-only-join-correction-v1"));
 check("workflow role correction history",input.inverse.preseal_corrections.some(g=>g.schema==="p196-high-ray28-preseal-workflow-role-correction-v1"));
 check("completed-prefix amendment history",input.inverse.preseal_corrections.some(g=>g.label==="root-authorized-completed-prefix-custody"));
 check("genuine395 binding history",input.inverse.preseal_corrections.some(g=>g.label==="genuine395-authority-and-dependent-source-binding"));
 check("current execution stays unbound",input.observation_policy.current_native_execution_unbound===true&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null);
 return {schema:"p196-foundation-high-ray28-current395-outer-source-checks-v1",status:failures.length?"FAIL_SOURCE_CHECKS":"PASS_SOURCE_DATA_INVERSE_AND_LITERAL_INTERFACE_CHECKS_NATIVE_UNRUN",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,results:checks,
 selected:{host:input.selected.host,spec:input.selected.spec,workflow:input.selected.workflow,inactive:input.selected.inactive,authority:input.selected.selectedAuthority},
 counts:{runtime_files:input.runtime_files.length,supplied_files:spec.source_file_count,preflight_files:spec.source_preflight_count,inverse_runtime_pairs:input.inverse.pairs.length,inverse_positions:counts.positions,history_pairs:counts.correction_pairs,history_positions:counts.correction_positions,native_modules:2,full_endpoints:2,explicit_arguments:28,native_stages:6,native_originals:49,separate_originals:2},
 finite_output_planning:plan,source_only:true,current_execution:null,operations:{python:0,native:0,actual_reader:0,decoder:0,fixtures:0,provider:0,original_requests:0,reference_mutations:0,old_source_gate_reruns:0}};
} catch(error) {
 return {schema:"p196-foundation-high-ray28-current395-outer-source-checks-v1",status:"SOURCE_CHECKER_ERROR",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,failures,results:checks,error:String(error),source_only:true,current_execution:null,operations:{python:0,native:0,actual_reader:0,decoder:0,fixtures:0,provider:0,original_requests:0,reference_mutations:0,old_source_gate_reruns:0}};
}
}
