function verifyActual382PreNativeFailureAndProjectionRepair(input,U) {
 "use strict";
 const checks=[];
 function check(label,ok){if(!ok)throw Error("Actual382 independent diagnostic: "+label);checks.push(label);}
 function norm(r){check("complete identity record",r&&typeof r==="object"&&Number.isSafeInteger(r.bytes)&&r.bytes>=0&&/^[0-9a-f]{64}$/.test(r.sha256));if(r.git_blob!==undefined&&r.computed_git_blob!==undefined)check("Git aliases agree",r.git_blob===r.computed_git_blob);const g=r.computed_git_blob??r.git_blob;check("complete Git identity",/^[0-9a-f]{40}$/.test(g));return{bytes:r.bytes,sha256:r.sha256,computed_git_blob:g};}
 function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object"||Array.isArray(a)!==Array.isArray(b))return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));}
 function same(label,a,b){check(label,eq(a,b));}
 function identity(label,w,git){check(label+" whole body",w&&typeof w.body==="string");const actual=U.rawIdentity(U.utf8Encode(w.body,33554432));same(label+" full identity",actual,norm(w.record));if(git)check(label+" pinned Git",actual.computed_git_blob===git);return actual;}
 const pins={
  "log": "40ac342d5787c786416578b916d225099a7b39cc",
  "run": "9fe2f323c07fc635a203096839371a8eee954f80",
  "jobs": "cbe4d2d5bb8620005f6cc7160a87113486cf113b",
  "artifacts": "00cb7288cfca1ce8e4fa4e23a6c128f1ef0d633b",
  "repair-index": "cfb468f9ae83b29127c253c641dff787fb750083",
  "repair-input": "2b4362cf4eeb51dae767811939df73ce3fab1fa4",
  "repair-review": "59ec2ae3b0c7d918bda8371623c636a947047944",
  "repair-inverse": "0074ef4f09d247df30bb89ba80e326ad359034c2",
  "generic-result": "3fb8681607840b587e296efeacab40a8889b95d4",
  "binding-result": "22985e1f9aeaa00a4e7ec296c86714875f43e7aa",
  "decoder-error1": "c7882730cf0200d2bfb8a7b55d34f695ea2eaaf6",
  "decoder-error2": "3d115380f10a719792c089c5c89da0131a877462",
  "decoder-input": "d2ce0f4613a4686bcd1b9ca8dd0f8f385f525fb5",
  "decoder-amendment": "e568b925650b2453e0f342e190f838b969eb57a6",
  "decoder-intent3": "3a0122c7605a17d8673044fcfc5bfbfeedd4f8db",
  "prior-authority": "b901a450ee3c69af6663bf69816abe8f1a882f0f",
  "root-review": "9403bd4efc429509bf23715a61d8728b35d4a406",
  "root-input": "0192e2314f302e3f8bdc1108e4d69f306ae6f9d1",
  "root-checks": "b6198107f5c6d6d4901f65a9801b3be0cdf7a9ef",
  "source-marker": "ebef220d11a370b9117de60546e518b0987873cd",
  "failure-marker": "4cf6dc38674606191b2e263dbfbdc7e924eed90a",
  "custody-marker": "88c9e3ce82f899a8c05687875c4299b7aa8c398d",
  "corrected-recipe": "8635557bd08d2b0cafd6e0443feb6c18fa244b27",
  "recipe-inverse": "3aee2654cb472c45fab5687fc547f4c213d44211",
  "log-intent": "175f6ade0b004897504a291d3744f27971bc211d",
  "log-closure": "0c378c4c36f13c9208c488e7944cb1d66a57d047",
  "native-controller": "23171a2b62bc9615f18fd5247d7c6cab1a32bf49",
  "native-scope": "2954c40d8094ef00e4cf3baa2aaef87c3f2f3039",
  "native-inactive": "0def1b6c561bbd86a81fb493fc534d6f5deb6f38"
};
 check("fixed diagnostic input schema",input.schema==="p196-actual382-independent-failure-projection-review-input-v1");
 check("source/evidence only mode",input.mode==="SAVED_ORIGINALS_AND_SOURCE_ONLY_NO_SUCCESS_READER_OR_DECODER_INVOCATION");
 same("complete 29-record input set",Object.keys(input.records).sort(),Object.keys(pins).sort());
 for(const key of Object.keys(pins))identity(key,input.records[key],pins[key]);
 identity("literal byte utility",input.utility,"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 const authored=k=>JSON.parse(input.records[k].body);
 const original=k=>U.parseLosslessJSON(input.records[k].body).value;
 const raw=(s)=>U.parseLosslessJSON(s).value;
 const E={source_commit:"be76349951d439fa5634f42cbaede6ced1f0ae8c",base_commit:"74b83e3e71bb571da9b9460922ce34e99cff9ccf",run_id:52132763856,job_id:161203250398,attempt:1,terminal_outcome:"FAILURE"};
 same("actual externally bound execution",input.execution,E);
 for(const[k,v]of Object.entries(input.operation_counts))check("review operation policy "+k,v===0);
 check("proof and infrastructure authorship disclosed",input.authorship_disclosure.prior_repaired_proof_and_native_component_author===true&&input.authorship_disclosure.prior_host508_reviewer===true&&input.authorship_disclosure.independent_of_current_root_diagnostic_author===true);
 const run=original("run"), jobs=original("jobs"), artifacts=original("artifacts"),log=input.records.log.body;
 check("terminal run exact source/run/attempt",run.id===E.run_id&&run.head_sha===E.source_commit&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure");
 check("run exact workflow and head commit",run.path===".github/workflows/serotine90-critical-ancestry3-recovery378.yml"&&run.head_commit.id===E.source_commit);
 check("one terminal job",jobs.total_count===1&&jobs.jobs.length===1);
 const job=jobs.jobs[0];
 check("job matches exact actual run",job.id===E.job_id&&job.run_id===E.run_id&&job.head_sha===E.source_commit&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure");
 check("job display and workflow names",job.name==="Actual196 ancestry three modules six full endpoints"&&job.workflow_name==="Actual196 ancestry retry from failed378 strict Foundation R95");
 const step=n=>job.steps.find(s=>s.number===n);
 for(const n of[1,2,3,5,6])check("completed successful step "+n,step(n)?.status==="completed"&&step(n)?.conclusion==="success");
 check("authentication/execution step failed",step(4)?.status==="completed"&&step(4)?.conclusion==="failure");
 check("one saved output descriptor",artifacts.total_count===1&&artifacts.artifacts.length===1);
 const artifact=artifacts.artifacts[0];
 const output={id:17985147567,name:"critical-ancestry3-recovery378-52132763856-1",bytes:1225176904,sha256:"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"};
 same("output artifact descriptor",{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.replace(/^sha256:/,"")},output);
 check("artifact source/run exact and unexpired when observed",artifact.workflow_run.id===E.run_id&&artifact.workflow_run.head_sha===E.source_commit&&artifact.expired===false);
 const lines=log.split("\n");
 function marker(tag){
  const rows=lines.map((s,i)=>({s,i})).filter(x=>new RegExp("^\\d{4}-\\d{2}-\\d{2}T[^ ]+ "+tag+" ").test(x.s));
  check("one genuine "+tag+" marker",rows.length===1);
  const row=rows[0],body=row.s.slice(row.s.indexOf(tag+" ")+tag.length+1);
  return{line:row.i+1,original_line:row.s+"\n",data:raw(body)};
 }
 const source=marker("ANCESTRY3_RECOVERY378_SOURCE"),failure=marker("ANCESTRY3_RECOVERY378_HOST_FAILURE"),custody=marker("ANCESTRY3_RECOVERY378_CUSTODY"),exported=marker("ANCESTRY3_HOST_BINDING_EXPORT");
 for(const[k,m]of[["source-marker",source],["failure-marker",failure],["custody-marker",custody]])check("saved literal "+k+" equals LOG",input.records[k].body===m.original_line);
 same("source planned scope",{selected:source.data.selected_files,compiles:source.data.new_source_compiles,replays:source.data.same_object_replays,audits:source.data.full_audits,endpoints:source.data.full_endpoints,args:source.data.explicit_arguments},{selected:26,compiles:3,replays:3,audits:3,endpoints:6,args:27});
 check("source gate source/status",source.data.status==="EXACT_SOURCE_GATE_PASSED"&&source.data.source_commit===E.source_commit);
 for(const k of["provider_requests","restored_project_objects","Foundation_restoration","old31_restoration"])check("source preflight zero "+k,source.data[k]===0);
 same("observed inner error marker",failure.data,{message:"'computed_git_blob'",type:"KeyError"});
 check("observed marker order",source.line<failure.line&&failure.line<exported.line&&exported.line<custody.line);
 check("outer traceback exists",log.includes("Traceback (most recent call last):"));
 for(const text of["line 1488, in <module>","line 1484, in main","custody_transport.py\", line 28, in require","RuntimeError: Ancestry3 host failed; whole companion and present original streams are preserved"])check("observed outer traceback "+text,log.includes(text));
 check("no observed inner authenticate_current378 traceback",!log.includes("in authenticate_current378")&&!log.includes("line 702,")&&!log.includes("line 705,"));
 const nativeFrames=lines.filter(s=>/ ORIGINAL18_NATIVE_RAW_(BEGIN|CHUNK|COMPLETE) /.test(s));
 const bindingFrames=lines.filter(s=>/ ANCESTRY3_HOST_BINDING_(BEGIN|CHUNK|COMPLETE) /.test(s));
 check("no native byte frames exported",nativeFrames.length===0);
 check("no current binding/copy byte frames exported",bindingFrames.length===0);
 check("no native attempt marker",!log.includes(" CRITICAL_ANCESTRY3_ATTEMPT "));
 const bindingRecord={bytes:28372,computed_git_blob:"55352a46b5dd3dc81ca2de9fa0a22d1c00967ed5",sha256:"2dfd2e342ff755a3efeedd8a8cbbb1368b0f2f96fdd5e9fd6ae8be01750d14b3"};
 same("complete current custody marker",custody.data,{binding_record:bindingRecord,custody_errors:0,exact_runtime_archive_verified:false,fallback_upload_paths:[],files:84,native_acceptance:false,request_counts:{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1},status:"COMPLETE_OUTPUT_INVENTORY",unverified_files:0,whole_current378_verified:true});
 check("85 upload files agree with 84 payloads plus binding",log.includes("With the provided path, there will be 85 files uploaded")&&custody.data.files+1===85);
 check("exact upload common root",log.includes("The least common ancestor is /home/runner/work/_temp"));
 check("uploaded bytes and digest present",log.includes(String(output.bytes))&&log.includes(output.sha256)&&log.includes(String(output.id)));
 const report=exported.data.report;
 check("current export has exact receipt and schema",exported.data.receipt==="receipts/component-binding-export.json"&&report.schema==="p196-critical-ancestry3-host-original-binding-copy-export-v1");
 check("current export execution exact",report.source_commit===E.source_commit&&report.run_id===String(E.run_id)&&report.attempt==="1");
 check("explicit partial export status",report.status==="PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE");
 same("no reconstructed original files",report.files,{});
 same("both current originals genuinely missing",report.missing_originals,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]);
 same("no export errors",report.export_errors,[]);
 for(const k of["missing_originals_synthesized","native_processes","native_raw_members_added","original_bytes_rewritten","provider_requests","raw_frame_console_bytes","raw_original_bytes_read"])check("export-only counter "+k,report[k]===0);
 check("export claims no native acceptance",report.native_acceptance_claimed===false);
 const repair=authored("repair-input"), inv=authored("repair-inverse"),spec=JSON.parse(repair.spec.body),before=repair.before.body,after=repair.after.body,transport=repair.transport.body;
 for(const[k,p]of Object.entries({before:"b41fb1d3885b58ea5642a230ca7b8829f599f9bd",after:"5de5e53d5ddd3800e5471e04aa7ad24e51d68152",transport:"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5",spec:"a94ba51e8fc3bcdce28e92d2d0fcb9ff0beb36e2",original_binding:"91e81836304bb2d87d0756c5901db1c3efe8e090",original_copy:"638cff9d6eb408cf992dc388143045c0a69b2429"}))identity("repair exact "+k,repair[k],p);
 for(const k of["log","jobs","artifacts"])check("repair input retains whole "+k,repair[k].body===input.records[k].body);
 same("inverse identity bound by repair input",norm(repair.inverse),norm(input.records["repair-inverse"].record));
 check("inverse keeps both complete host bodies",inv.before.body===before&&inv.after.body===after);
 check("exact two source spans",inv.stages.length===2);
 const expectedSpans=[
 {before:'expected_record(value["current_carrier_record"],producer["whole_companion_record"],',after:'expected_record(projected(value["current_carrier_record"]),producer["whole_companion_record"],'},
 {before:'expected_record(original_binding["foundation_copy_receipt_record"],',after:'expected_record(projected(original_binding["foundation_copy_receipt_record"]),'}
 ];
 let restored=before;
 for(let i=0;i<2;i++){const s=inv.stages[i],e=expectedSpans[i];check("span "+i+" exact old/new text",s.before===e.before&&s.after===e.after);check("span "+i+" exact position",Number.isSafeInteger(s.position)&&restored.slice(s.position,s.position+s.before.length)===s.before);check("span "+i+" unique source match",restored.indexOf(s.before)===restored.lastIndexOf(s.before));restored=restored.slice(0,s.position)+s.after+restored.slice(s.position+s.before.length);}
 check("full forward inverse equals repaired source",restored===after);
 for(let i=1;i>=0;i--){const s=inv.stages[i];check("reverse span "+i+" exact position",restored.slice(s.position,s.position+s.after.length)===s.after);restored=restored.slice(0,s.position)+s.before+restored.slice(s.position+s.after.length);}
 check("full reverse inverse equals historical source",restored===before);
 check("only22 added bytes",repair.after.record.bytes-repair.before.record.bytes===22);
 check("transport exact strict identity comparison",transport.includes('def expected_record(actual, expected, label):\n    require(actual["bytes"] == expected["bytes"] and actual["sha256"] == expected["sha256"]\n            and actual["computed_git_blob"] == expected["computed_git_blob"], "Wrong exact bytes: " + label)'));
 check("literal projection accepts both recorded Git names",transport.includes('"computed_git_blob": rec.get("computed_git_blob", rec.get("git_blob"))'));
 check("same literal projected and strict helper aliases",before.includes("require, identity, projected = h.require, h.identity, h.projected")&&before.includes("expected_record, failure_record = h.expected_record, h.failure_record"));
 const oldBinding=raw(repair.original_binding.body),oldCopy=raw(repair.original_copy.body),producer=spec.current_parent_producer;
 for(const[name,value]of[["binding",oldBinding],["copy",oldCopy]]){
  const r=value.current_carrier_record;
  check("old "+name+" carrier has only native Git alias",typeof r.git_blob==="string"&&!Object.prototype.hasOwnProperty.call(r,"computed_git_blob"));
  check("old "+name+" byte/SHA prefix comparison succeeds",r.bytes===producer.whole_companion_record.bytes&&r.sha256===producer.whole_companion_record.sha256);
  same("projected old "+name+" full carrier identity",norm(r),norm(producer.whole_companion_record));
  for(const k of["source_commit","base_commit","run_id","job_id","attempt"])check("old "+name+" preserves historical "+k,value[k]===spec.parent[k]);
  check("historical "+name+" prior0 preserved",value.current_native_prior_attempts===0);
 }
 check("old copy receipt reference uses git_blob only",typeof oldBinding.foundation_copy_receipt_record.git_blob==="string"&&!Object.prototype.hasOwnProperty.call(oldBinding.foundation_copy_receipt_record,"computed_git_blob"));
 same("old binding joins original copy complete identity",norm(oldBinding.foundation_copy_receipt_record),norm(repair.original_copy.record));
 same("projected copy matches frozen producer identity",norm(oldBinding.foundation_copy_receipt_record),norm(producer.separate_original_records["receipts/foundation-copy.original.json"]));
 const hostLines=before.split("\n"),line=s=>hostLines.findIndex(x=>x.includes(s))+1;
 check("inferred first affected source position702",line(expectedSpans[0].before)===702);
 check("inferred second affected source position705",line(expectedSpans[1].before)===705);
 function method(name){const re=new RegExp("^    def "+name+"\\("),a=hostLines.findIndex(s=>re.test(s));check("method exists "+name,a>=0);let b=a+1;while(b<hostLines.length&&!/^    def |^def |^class /.test(hostLines[b]))b++;return hostLines.slice(a,b).join("\n");}
 const runBody=method("run"),authBody=method("authenticate_current378"),execute=method("execute_component"),construct=method("__init__");
 const sequence=["self.current_job(token)","path = self.acquire(token)","self.authenticate_current378(path)","self.materialize_runtime()","self.execute_component()"];
 let pos=-1;for(const s of sequence){const n=runBody.indexOf(s);check("ordered host run "+s,n>pos);pos=n;}
 check("native phase initially false",construct.includes("self.native_phase = False")&&construct.includes("self.component_started = False")&&construct.includes("self.gate = None"));
 check("first bad source read before second",authBody.indexOf(expectedSpans[0].before)<authBody.indexOf(expectedSpans[1].before));
 check("both bad source reads before semantic parent completion",authBody.indexOf(expectedSpans[1].before)<authBody.indexOf("self.current_parent_authenticated = True"));
 check("both bad source reads before virtual companion validation",authBody.indexOf(expectedSpans[1].before)<authBody.indexOf("self.authenticate_retained_companion(view)"));
 check("current native binding constructed only in later execute",execute.indexOf("self.prepare_component_binding()")<execute.indexOf("self.component.Actual196Ancestry3("));
 check("current native gate runs only after construction",execute.indexOf("self.component.Actual196Ancestry3(")<execute.indexOf("gate.run()"));
 check("main preserves failure before outer rethrow",before.includes("host.run()\n    except BaseException as error:\n        failure = failure_record(error)\n    finally:\n        host.close(failure)"));
 check("outer failure message is literal source",before.includes('require(failure is None,"Ancestry3 host failed; whole companion and present original streams are preserved")'));
 check("current host result written as artifact receipt only",method("close").includes('new_json(self.out/"receipts/host-result.json"'));
 check("no claimed inner traceback line in inverse",inv.failure_line_observed===false&&repair.observation_limits.traceback_line_observed===false&&repair.observation_limits.host_result_body_held===false);
 const scope=authored("native-scope"),inactive=authored("native-inactive"),prior=authored("prior-authority");
 const charged={attempts:1,wall_seconds:154,cpu_seconds:141},caps={wall_seconds:1200,cpu_seconds:1200};
 same("host prior remains conservative1/154/141",spec.native_prior_debits,charged);
 same("scope prior remains unchanged",scope.prior_native_costs,charged);
 same("Root prior authority remains unchanged",prior.charged_prior_native_costs,charged);
 same("unchanged1200 group caps",spec.native_group_caps,caps);same("scope1200 group caps",scope.native_group_caps,caps);
 same("target prior history[1,0,0]",scope.targets.map(r=>r.prior_native_attempts),[1,0,0]);
 check("new inactive native history remains1",inactive.current_native_prior_attempts===1);
 check("component controller byte pin unchanged",spec.component.controller.computed_git_blob==="23171a2b62bc9615f18fd5247d7c6cab1a32bf49");
 check("component scope byte pin unchanged",spec.component.scope.computed_git_blob==="2954c40d8094ef00e4cf3baa2aaef87c3f2f3039");
 check("component inactive byte pin unchanged",spec.component.inactive_binding.computed_git_blob==="0def1b6c561bbd86a81fb493fc534d6f5deb6f38");
 same("six source/audit records unchanged",spec.component.source_input_map.map(r=>norm(r.record)),scope.fixed_input_files.map(r=>norm(r)));
 check("planned67 raw output remains unobserved current output",scope.output_contract.success_raw_members===67&&spec.counts.success_native_originals===67&&spec.counts.new_modules===3&&spec.counts.full_endpoints===6&&spec.counts.explicit_arguments===27&&spec.counts.native_stages===9);
 identity("retained original378 attempt",prior.originals.attempt);
 const oldAttempt=raw(prior.originals.attempt.body);
 const lex=v=>typeof v==="object"&&v!==null&&v[U.NUMBER_TAG]==="decimal-or-exponent"?v.source:String(v);
 check("preserved original378 group wall lexeme",lex(oldAttempt.native_costs.current_wall_seconds)==="153.95206555099998");
 check("preserved original378 measured CPU lexeme",lex(oldAttempt.native_costs.current_measured_child_cpu_seconds)==="140.23218999999997");
 function ceilPositive(s){check("exact positive decimal syntax",/^\d+\.\d+$/.test(s));const[a,b]=s.split(".");return Number(BigInt(a)+(BigInt(b)>0n?1n:0n));}
 check("154 is exact conservative ceiling",ceilPositive(lex(oldAttempt.native_costs.current_wall_seconds))===charged.wall_seconds);
 check("141 is exact conservative ceiling",ceilPositive(lex(oldAttempt.native_costs.current_measured_child_cpu_seconds))===charged.cpu_seconds);
 check("charged integers are not measurements",prior.charged_cost_derivation.charged_integers_are_measurements===false);
 same("unchanged finite remaining budget",prior.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059});
 const generic=authored("generic-result"),binding=authored("binding-result");
 same("generic decoder exact LOG",norm(generic.original_log),norm(input.records.log.record));
 same("generic recovered no native originals",generic.files,[]);
 for(const k of["file_count","raw_bytes","begin_records","chunk_records","complete_records"])check("saved generic zero "+k,generic[k]===0);
 for(const k of["empty_members","incomplete_transfers","missing_members","errors","summary_checks","summaries"])same("saved generic empty "+k,generic[k],[]);
 check("generic empty export is not success acceptance",generic.native_acceptance===false&&generic.continuation_acceptance_exported===false);
 same("binding decoder exact LOG",norm(binding.original_log),norm(input.records.log.record));
 same("binding decoder no synthesized files",binding.files,[]);same("binding decoder no incomplete invented transfer",binding.incomplete,[]);
 check("one genuine export report",binding.frame_count===1&&binding.reports.length===1&&binding.raw_bytes===0);
 same("saved separate report equals exact LOG marker",binding.reports[0],exported.data);
 check("binding empty report is not acceptance",binding.native_acceptance===false&&binding.missing_bytes_synthesized===0&&binding.native_raw_members_added===0);
 const error1=authored("decoder-error1"),error2=authored("decoder-error2"),intent3=authored("decoder-intent3"),di=authored("decoder-input"),am=authored("decoder-amendment");
 check("first decoder orchestration failure explicit",error1.attempt===1&&error1.status==="FAILED_BEFORE_LOG_SCAN_MISSING_EXPECTED_LOG_RECORD"&&error1.decoder_result===null);
 check("second decoder orchestration failure explicit",error2.attempt===2&&error2.status==="FAILED_BEFORE_LOG_SCAN_WRAPPER_OBJECT_PASSED_INSTEAD_OF_BODY"&&error2.decoder_result===null);
 check("third corrected call explicit",intent3.attempt===3&&intent3.call==="decodeCriticalAncestry3BindingCopyOriginals(input.original_log.body,U,input.expected)");
 same("third call retains both failed attempts",intent3.prior_failures.map(norm),[norm(input.records["decoder-error1"].record),norm(input.records["decoder-error2"].record)]);
 check("corrected decoder input uses original body",di.original_log.body===log);
 same("required expected.log_record supplied",norm(di.expected.log_record),norm(input.records.log.record));
 check("diagnostic requires no nonexistent pair",di.expected.require_both===false);
 identity("decoder amendment complete before",am.before);identity("decoder amendment complete after",am.after);
 check("decoder amendment after is exact saved input",am.after.body===input.records["decoder-input"].body);
 const diBefore=JSON.parse(am.before.body),diAfter=JSON.parse(am.after.body),logPin=diAfter.expected.log_record;delete diAfter.expected.log_record;
 check("original omission is explicit",!Object.prototype.hasOwnProperty.call(diBefore.expected,"log_record"));same("only decoder input semantic addition",diBefore,diAfter);
 same("added decoder log pin exact",norm(logPin),norm(input.records.log.record));
 const ri=authored("recipe-inverse");identity("recipe complete before",ri.before);identity("recipe complete after",ri.after);
 check("corrected recipe exact body",ri.after.body===input.records["corrected-recipe"].body);
 check("recipe supplies required log identity and body guidance",ri.after.body.includes("attempt:1,log_record:record,require_both:false")&&ri.after.body.includes("pass original_log.body as the log argument"));
 const intent=authored("log-intent"),closure=authored("log-closure");
 same("saved LOG intent exact execution",intent.execution,E);same("saved LOG closure exact execution",closure.execution,E);
 same("closure joins original intent",norm(closure.intent),norm(input.records["log-intent"].record));
 same("closure joins whole LOG",norm(closure.original_log),norm(input.records.log.record));
 check("one actual original LOG acquisition closed",intent.planned_calls===1&&intent.initiated_calls===0&&closure.initiated_calls===1&&closure.completed_calls===1&&closure.original_refetches===0&&closure.status==="CLOSED_ORIGINAL_SAVED_EXACT_READBACK");
 check("no output archive request in closure",closure.current_output_archive_body_requests===0);
 const root=authored("root-review"),rootInput=authored("root-input"),rootChecks=authored("root-checks");
 same("Root exact current execution",root.execution,E);same("Root evidence input execution",rootInput.execution,E);
 same("Root full input and output pins",norm(root.evidence_input_record),norm(input.records["root-input"].record));same("Root saved checks pin",norm(root.source_checks_record),norm(input.records["root-checks"].record));
 for(const k of["log","run","jobs","artifacts"]){check("Root shares exact whole "+k,rootInput.originals[k].body===input.records[k].body);same("Root original "+k+" identity",norm(root.originals[k]),norm(input.records[k].record));}
 check("Root49 saved result compared, not rerun",root.source_checker_invocations===1&&root.source_checks===49&&rootChecks.check_count===49&&rootChecks.checks.length===49);
 same("Root source-order diagnosis exact",root.observed.host_failure,failure.data);
 check("Root has no inner traceback assertion",root.observed.inner_failing_line_in_traceback===false&&rootChecks.inner_source_line_observed_in_traceback===false);
 check("Root zero native is deduction only",root.new_native_attempts===0&&root.new_native_attempt_qualification==="SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"&&rootChecks.new_native_attempt_qualification===root.new_native_attempt_qualification);
 same("Root preserves charged history",root.prior_native_costs,charged);
 check("Root actual readers not invoked",root.actual_readers.outer.invocations===0&&root.actual_readers.native.invocations===0);
 check("Root records generic once and separate three attempts",root.decoders.generic.calls===1&&root.decoders.separate.attempts===3&&root.decoders.separate.successful_scans===1&&root.decoders.separate.files===0&&root.decoders.separate.incomplete===0&&root.decoders.separate.reports===1);
 same("Root empty-decoder outputs exact",norm(root.decoders.generic.result),norm(input.records["generic-result"].record));same("Root separate output exact",norm(root.decoders.separate.result),norm(input.records["binding-result"].record));
 same("Root output metadata exact",root.output.artifact,output);same("Root current binding marker exact",norm(root.output.binding_record),bindingRecord);
 check("Root output remains metadata/custody only",root.output.payload_files===84&&root.output.regular_files===85&&root.output.archive_requests===0&&root.output.archive_body_held===false&&root.output.binding_body_held===false&&root.output.host_result_body_held===false);
 check("no native or P196 admission",root.native_admission===false&&root.accepted_endpoints===306&&root.P196==="UNRESOLVED");
 const result={
  schema:"p196-actual382-independent-failure-projection-checks-v1",
  status:"PASS_SAVED_FAILURE_AND_TWO_SITE_SOURCE_REPAIR_NO_NATIVE_ADMISSION",
  execution:E,observed:{failure:failure.data,outer_traceback:true,inner_traceback_location_observed:false,source_gate_passed:true,native_original_files:0,separate_original_files:0,separate_export_reports:1,missing_current_originals:report.missing_originals,custody:custody.data},
  source_diagnosis:{first_affected_line:702,first_unavoidable_record:"old original378 binding.current_carrier_record",second_affected_line:705,second_site_reached:false,line_qualification:"SOURCE_INFERRED_NOT_OBSERVED_IN_INNER_TRACEBACK",original_git_aliases_preserved:true,repaired_source:repair.after.record,inverse:input.records["repair-inverse"].record,source_bytes_added:22,strict_bytes_sha256_git_comparison_retained:true},
  native:{new_attempts_deduced:0,new_attempt_qualification:"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",measured_current_attempt_counter:null,measured_current_native_wall:null,measured_current_native_cpu:null,charged_prior_native_costs:charged,group_caps:caps,remaining_budget:{wall_seconds:1046,cpu_seconds:1059},new_project_object_credit:0,new_endpoint_credit:0,native_admission:false},
  custody:{artifact:output,binding_record:bindingRecord,payload_files:84,regular_files:85,whole_parent378_observed_verified:true,complete_semantic_parent_authentication_claimed:false,current_archive_requests:0,current_archive_body_held:false,current_binding_body_held:false,current_host_result_body_held:false,recovery_requires_authentication_of_actual_new382_bytes:true},
  orchestration:{original_log_calls:1,original_log_closed:true,generic_decoder_calls_by_root:1,separate_decoder_attempts_by_root:3,separate_successful_scans_by_root:1,root_actual_reader_invocations:0,independent_decoder_invocations:0,independent_actual_reader_invocations:0,independent_native_invocations:0,old_source_suite_reproductions:0,root49_reproductions:0,author44_reproductions:0},
  qualifications:["Source-gate compile/replay/audit numbers are planned scope, not completed native work.","The observed traceback is the outer preservation RuntimeError; inferred inner sites are source findings.","The exporter native_processes=0 describes the exporter; whole-run zero-new-native is a source-order deduction.","The complete-custody marker authenticates physical preservation, not successful semantic dependency admission.","The 154/141 charges are conservative ceilings of original378 group measurements, not new382 measurements.","Prior proof/component and infrastructure authorship is disclosed; this review is independent of the present repair and Root diagnostic authors."],
  authorship_disclosure:input.authorship_disclosure,
  checks
 };
 result.check_count=checks.length;
 return result;
}
