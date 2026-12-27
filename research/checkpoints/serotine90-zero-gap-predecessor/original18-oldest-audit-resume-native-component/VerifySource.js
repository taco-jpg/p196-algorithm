"use strict";
function verifyOriginal356OldestAuditResumeSource(input,U){
 const checks=[];
 function check(id,ok,detail){if(!ok)throw Error("Source check failed: "+id+(detail?": "+detail:""));checks.push({id,status:"PASS"});}
 function canon(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return "["+x.map(canon).join(",")+"]";return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
 const eq=(a,b)=>canon(a)===canon(b), pin=r=>({bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob||r.computed_git_blob});
 function rec(body){return pin(U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)));}
 function at(ref){const x=input.pool[ref];if(!x)throw Error("Missing whole body "+ref);return x;}
 function prov(name){const x=input.provenance[name];return at(x.body_ref);}
 function role(name){const x=input.selected.find(r=>r.role===name);if(!x)throw Error("Missing selected "+name);return at(x.body_ref);}
 function json(body){return U.parseLosslessJSON(body).value;}
 function method(body,name){const a=body.indexOf("    def "+name+"("),b=body.indexOf("\n    def ",a+8);if(a<0)throw Error("Missing method "+name);return body.slice(a,b<0?body.length:b);}
 function ceilDecimal(text){check("decimal-form-"+text,/^\d+(?:\.\d+)?$/.test(text));const [a,b=""]=text.split(".");return Number(BigInt(a)+(b&&/[1-9]/.test(b)?1n:0n));}
 const lex=x=>typeof x==="number"?String(x):x&&x[U.NUMBER_TAG]?x.source:null;
 check("input-schema",input.schema==="p196-original18-oldest-audit-resume-complete-source-input-v1");
 check("source-only-status",input.status==="SOURCE_ONLY_NO_CURRENT_AUDIT_EXECUTION");
 check("all-current-outputs-null",["current_audit_output","current_run","current_admission","future_outer_host"].every(k=>input[k]===null));
 check("no-runtime-provider-or-old-suite-action",Object.values(input.actions).every(x=>x===0));
 check("byte-utility-exact",rec(input.utility.body).git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 for(const [key,x] of Object.entries(input.pool))check("whole-body-"+key,eq(rec(x.body),pin(x.record))&&key===x.record.git_blob);
 check("eight-runtime-bodies",input.selected.length===8&&new Set(input.selected.map(x=>x.path)).size===8);
 for(const row of input.selected)check("selected-"+row.path,eq(pin(row.record),pin(at(row.body_ref).record)));
 for(const [name,p] of Object.entries(input.provenance))check("provenance-"+name,eq(pin(p.record),pin(at(p.body_ref).record)));
 const controller=role("controller").body,scope=JSON.parse(role("scope").body),binding=JSON.parse(role("inactive_binding").body);
 const source=role("unchanged_compiled_source").body,audit=role("corrected_full18_audit").body,row=scope.targets[0];
 const engine=at("c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a").body;
 const exporter=at("690777b2d99c3ea6284581dbe5f4f1c423d58e91").body;
 const repair=JSON.parse(prov("root_audit_repair").body),oldAudit=repair.before.body;
 check("selected-controller-pin",role("controller").record.git_blob==="6d494e5b926c8b71a9022448b24c38aebcb952fa");
 check("selected-scope-pin",role("scope").record.git_blob==="164b834247ad4e7163eb16ce0d80c6c763670dd0");
 check("selected-inactive-pin",role("inactive_binding").record.git_blob==="0bcdccbe7d0fe8f9b7ea979effc433fe29259e70");
 check("compiled-source-literal",rec(source).git_blob==="9a4afcdee918bf435a4b7f03c88b5c27d1ff2167");
 check("old-audit-literal",rec(oldAudit).git_blob==="f8550ed8b47a98f846aef6e4bf49f6e6763fd44a");
 check("corrected-audit-literal",rec(audit).git_blob==="6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea"&&audit===repair.after.body);
 let expected=oldAudit;
 for(const name of ["ZeroGapGrowingNineCorridorFirstDeparture","ZeroGapGrowingNineMirrorTailForcesHighCut"]){
  const a="open "+name+"\n",b="open P196.Actual196NongrowthAdjacency."+name+"\n";
  check("single-open-"+name,expected.split(a).length===2);expected=expected.replace(a,b);
 }
 check("only-two-opens-changed",expected===audit&&oldAudit.split("\n").slice(8).join("\n")===audit.split("\n").slice(8).join("\n"));
 check("root-repair-body-authentication",eq(rec(oldAudit),pin(repair.before.record))&&eq(rec(audit),pin(repair.after.record)));
 check("root-repair-math-unchanged",repair.mathematical_source_changed===false&&repair.repair_native_invocations===0);
 check("corrected40char-inverse-record",row.audit_repair.inverse_git_blob==="c7c1bf0e709671938160555732773a8cb64df150"&&/^[a-f0-9]{40}$/.test(row.audit_repair.inverse_git_blob));
 check("metadata-correction-disclosed",input.metadata_correction.runtime_logic_changed===false&&input.metadata_correction.reason.length>0);
 check("one-target-full18",scope.targets.length===1&&scope.infrastructure.length===0&&row.full_statements.length===1&&row.full_statements[0].explicit_arguments===18);
 const type=row.full_statements[0],ep=row.module+".original88_retained_oldest_actual_predecessor";
 check("endpoint-exact",type.endpoint===ep&&eq(row.endpoints,[ep])&&eq(row.source_axiom_endpoints,[ep]));
 const parse=Function(input.binder_parser+";return parseBinders;")();
 const a=parse(type.public_header,"theorem original88_retained_oldest_actual_predecessor"),b=parse(type.full_header,"example");
 check("complete18-binders",a.names.length===18&&eq(a.names,b.names)&&eq(a.names,type.argument_names));
 check("complete18-types",eq(a.types,b.types)&&eq(a.types,type.argument_types)&&a.result===b.result);
 check("literal-source-public-header",source.split(type.public_header+" := by").length===2);
 check("literal-audit-full-header",audit.split(type.full_header+type.header_delimiter).length===2&&oldAudit.includes(type.full_header+type.header_delimiter));
 check("literal-complete-audit-call",audit.split(type.full_call).length===2&&oldAudit.includes(type.full_call));
 check("full-call-all18-names",type.full_call.replace(/\s+/g," ").trim()==="exact "+ep+" "+a.names.join(" "));
 const imports=t=>[...t.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 check("source-imports-literal",eq(imports(source),row.imports));
 check("audit-only-import",eq(imports(audit),[row.module]));
 check("one-full-example-one-print",([...audit.matchAll(/^example(?:\s|$)/gm)]).length===1&&eq([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),[ep]));
 const inv=input.inverse;
 check("complete-inverse-counts",inv.pair_count===8&&inv.stage_count===13&&inv.position_count===13&&inv.pairs.length===8);
 let stages=0,positions=0;
 for(const p of inv.pairs){
  let current=at(p.before.body_ref).body;
  check("inverse-before-"+p.after_path,eq(rec(current),pin(p.before.record)));
  for(let n=0;n<p.stages.length;n++){
   const s=p.stages[n],old=current;
   check("stage-before-"+p.role+"-"+n,eq(rec(old),pin(s.before_record)));
   let last=-1,delta=0;const inverse=[];
   for(const q of s.positions){check("position-"+p.role+"-"+n+"-"+q.offset,q.offset>=last&&old.slice(q.offset,q.offset+q.before.length)===q.before);inverse.push({offset:q.offset+delta,before:q.after,after:q.before});delta+=q.after.length-q.before.length;last=q.offset+q.before.length;}
   for(const q of [...s.positions].reverse())current=current.slice(0,q.offset)+q.after+current.slice(q.offset+q.before.length);
   check("stage-after-"+p.role+"-"+n,eq(rec(current),pin(s.after_record)));
   let back=current;for(const q of inverse.reverse()){check("inverse-span-"+p.role+"-"+n+"-"+q.offset,back.slice(q.offset,q.offset+q.before.length)===q.before);back=back.slice(0,q.offset)+q.after+back.slice(q.offset+q.before.length);}
   check("stage-reversed-"+p.role+"-"+n,back===old);stages++;positions+=s.positions.length;
  }
  check("pair-after-"+p.after_path,current===at(p.after.body_ref).body&&eq(rec(current),pin(p.after.record)));
 }
 check("inverse-total13-13",stages===13&&positions===13);
 const dec=JSON.parse(prov("original_decoder").body),idx=JSON.parse(prov("original_raw_index").body),raw={},rmap={};
 check("original64-decoder",dec.files.length===64&&dec.file_count===64&&dec.raw_bytes===1400938&&dec.errors.length===0&&dec.missing_members.length===0&&dec.incomplete_transfers.length===0);
 const sf=new Map(scope.original_files.map(x=>[x.member,x])),ix=new Map(idx.files.map(x=>[x.member,x]));
 let total=0;
 for(const f of dec.files){
  const bytes=U.decodeCanonicalBase64(f.base64),r=pin(U.rawIdentity(bytes)),body=U.utf8Decode(bytes);
  check("original-byte-"+f.member,eq(r,pin(f.record))&&eq(r,pin(sf.get(f.member).record))&&eq(r,pin(ix.get(f.member).record))&&!Object.hasOwn(raw,f.member));
  check("original-roundtrip-"+f.member,U.equalBytes(bytes,U.utf8Encode(body,U.LIMITS.logical_record_bytes)));
  raw[f.member]=body;rmap[f.member]=r;total+=bytes.length;
 }
 check("original64-total",Object.keys(raw).length===64&&total===1400938);
 const get=n=>json(raw[n]),p=scope.original356;
 check("all64-materialization-paths",scope.original_files.every(f=>f.path==="originals/"+f.member));
 const attempt=get("attempt-result.json"),c=get("stage-results/07-compile.json"),r=get("stage-results/08-replay.json"),f=get("stage-results/09-audit.json");
 check("original-batch-failed",attempt.status==="FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"&&attempt.last_started_stage==="09-audit"&&attempt.failure!==null);
 check("original-execution-fixed",Object.entries(p.execution).every(([k,v])=>eq(attempt[k],v)));
 check("original-nine-stage-disposition",eq(attempt.completed_stage_records.map(x=>[x.name,x.status]),["01-compile","02-replay","03-audit","04-compile","05-replay","06-audit","07-compile","08-replay","09-audit"].map((name,i)=>[name,i<8?"PASS":"FAILED"])));
 for(const entry of attempt.completed_stage_records)check("original-receipt-"+entry.name,eq(pin(entry.record),rmap["stage-results/"+entry.name+".json"]));
 for(const [name,kind,receipt] of [["07-compile","compile",c],["08-replay","replay",r]]){
  const proc=get("stages/"+name+"/process-result.json"),started=get("stages/"+name+"/started.json"),inputs=get("stage-inputs/"+name+".json");
  check("original-pass-"+name,receipt.status==="PASS"&&receipt.kind===kind&&receipt.module===row.module&&receipt.error===null&&eq(receipt.process,proc));
  check("original-process-"+name,proc.returncode===0&&proc.status==="PASS"&&proc.raw_streams_complete===true&&["timed_out","stream_limit_exceeded","residual_group_after_leader_exit","warning_seen"].every(k=>proc[k]===false));
  check("original-start-"+name,Object.entries(started).every(([k,v])=>["schema","status"].includes(k)||eq(proc[k],v)));
  check("original-command-"+name,eq(receipt.command,proc.command)&&eq(inputs.context_before,receipt.context_before));
  check("original-no-ledger-"+name,receipt.canonical_replay_key===null&&receipt.ledger_written===false&&receipt.trace_synthesized===false);
  for(const stream of ["stdout","stderr"])check("original-stream-"+name+"-"+stream,eq(pin(proc[stream]),rmap["stages/"+name+"/"+stream+".bin"]));
 }
 check("official-original-compile-command",eq(c.command.slice(-3),["-o",row.context_object,row.context_source]));
 check("official-original-replay-command",eq(r.command.slice(-2),["-v",row.module]));
 check("original-lossless-context-chain",eq(c.context_after,r.context_before)&&eq(r.context_before,r.context_after)&&eq(r.context_after,f.context_before));
 const projection=o=>Object.fromEntries(Object.entries(o).map(([k,v])=>[k,pin(v)]));
 check("original-context34-89",Object.keys(r.context_after).length===89&&Object.keys(r.context_after).filter(k=>k.endsWith(".olean")).length===34&&eq(projection(r.context_after),scope.original_context_projection));
 check("original-one-created-object",Object.keys(c.context_after).length===Object.keys(c.context_before).length+1&&Object.entries(c.context_before).every(([k,v])=>eq(v,c.context_after[k]))&&!Object.hasOwn(c.context_before,row.context_object));
 check("compiled-replayed-object-exact",eq(pin(r.context_after[row.context_object]),p.compiled_replayed_object)&&p.compiled_replayed_object.git_blob==="3840a85245f47c491d7218bfc60d121015e8277a");
 check("compiled-source-original-audit",eq(pin(r.context_after[row.context_source]),pin(row.source))&&eq(pin(r.context_after[row.context_audit]),p.failed_audit));
 check("failed09-preserved-null",f.status==="FAILED"&&f.kind==="audit"&&f.module===row.module&&f.process===null&&f.context_after===null&&f.observed_axioms===null);
 const failed=get("stages/09-audit/process-result.json");
 check("failed09-exit1-not-timeout",failed.returncode===1&&failed.status==="FAILED"&&failed.timed_out===false&&failed.raw_streams_complete===true);
 for(const stream of ["stdout","stderr"])check("failed09-stream-"+stream,eq(pin(failed[stream]),rmap["stages/09-audit/"+stream+".bin"]));
 check("oldest-not-originally-accepted",!Object.hasOwn(attempt.accepted_fresh_modules,row.module));
 check("no-original-after-compiler-or-success",!Object.hasOwn(raw,"compiler-after-native.json")&&!Object.hasOwn(raw,"original18-remaining3-acceptance.json"));
 check("original-compiler-exact",get("compiler-before-native.json").status==="EXACT_VERSION_PASSED"&&get("compiler-before-native.json").version===scope.runtime.expected_version);
 check("original-axioms-record",eq(c.observed_axioms,p.compile_observed_axioms)&&eq(Object.keys(c.observed_axioms),[ep])&&eq(c.observed_axioms[ep],["Classical.choice","Quot.sound","propext"]));
 const revised={...scope.original_context_projection,[row.context_audit]:pin(row.audit)};
 check("only-audit-revised-context",eq(revised,scope.revised_context_projection)&&Object.keys(revised).length===89);
 const costs=attempt.retry_cumulative_costs;
 check("prior352-charge-exact",eq(costs.conservative_prior_debit,{wall_seconds:662,cpu_seconds:605}));
 for(const [key,text] of Object.entries(p.observed_cost_decimal_literals))check("cost-lexeme-"+key,lex(costs[key])===text);
 check("observed-prior-ceilings",ceilDecimal(p.observed_cost_decimal_literals.cumulative_charged_wall_seconds)===1000&&ceilDecimal(p.observed_cost_decimal_literals.cumulative_charged_cpu_seconds)===894);
 check("scope-prior1000-894",eq(scope.prior_native_costs,{wall_seconds:1000,cpu_seconds:894}));
 check("scope-group1200",eq(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&scope.limits.overall_wall_seconds===1800&&scope.limits.overall_cpu_seconds===1800);
 check("scope-native-finite-caps",scope.limits.per_audit_wall_seconds===60&&scope.limits.virtual_memory_bytes===8589934592&&scope.limits.one_cpu===true&&scope.limits.threads===1);
 check("input156-shape",eq(scope.input_contract,{context_files:89,context_objects:34,original_files:64,authority_files:3,runtime_zip_files:0,total_files:156,direct_context_root:true,direct_runtime_root:true,whole_current356_retained_once:true,older_archive_extractions:0,original352_or349_zip_required:false,current_archive_provider_requests_by_component:0,runtime_zip_host_owned:true}));
 check("original-parent-root-artifact",p.artifact_id===17969286790&&p.archive_record.bytes===5356322182&&p.archive_record.sha256==="d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce");
 check("fixed-input-source-and-audit",scope.fixed_input_files.every(x=>Object.values(input.pool).some(v=>eq(pin(v.record),pin(x.record||x)))));
 for(const name of row.imports)check("direct-import-object-present-"+name,Object.hasOwn(scope.original_context_projection,name.replaceAll(".","/")+".olean"));
 const bindingNull=["source_commit","base_commit","run_id","job_id","attempt","workflow_name","job_name","root_input_review","parent_authority_status","parent_root_admission_record","parent_independent_review_record","host_parent_validation_record","input_root","runtime_root","whole_current_carrier_custody"];
 check("inactive-all-future-slots-null",bindingNull.every(k=>binding[k]===null));
 check("inactive-parent-exact",eq(binding.parent_execution,p.execution)&&binding.parent_artifact_id===p.artifact_id&&eq(binding.parent_archive_record,p.archive_record));
 check("inactive-control-pins",eq(binding.controller_record,role("controller").record)&&eq(binding.scope_record,role("scope").record));
 check("future-scope-authority-null",p.root_admission_record===null&&p.independent_review_record===null&&p.root_host_custody_review_record===null&&scope.future_current_execution===null&&scope.future_current_carrier===null);
 const root=JSON.parse(prov("final_root_prefix_admission").body),peer=JSON.parse(prov("final_independent_prefix_review").body);
 check("final-historical-prefix-admission",root.schema==="p196-root179-actual356-two-module-scoped-admission-v1"&&root.status==="ACCEPTED_ORIGINAL356_TWO_MODULE_FOUR_ENDPOINT_PREFIX"&&root.accepted_module_count===2&&root.accepted_full_endpoint_count===4&&root.accepted_explicit_arguments===42&&root.accepted_native_stages===6);
 check("final-historical-pending-oldest",root.authority_status==="ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING"&&!Object.hasOwn(root.accepted_modules,row.module));
 check("final-peer-record-bound",prov("final_independent_prefix_review").record.git_blob==="7714a8420c5842cbae920e18a913a8d61069045b"&&eq(pin(root.independent_review),pin(prov("final_independent_prefix_review").record)));
 const run=method(controller,"run"),prep=method(controller,"prepare"),remaining=method(controller,"remaining"),originals=method(controller,"validate_originals");
 check("single-audit-invocation",([...controller.matchAll(/self\.stage\(/g)]).length===1&&run.includes('self.stage(1, "audit", row, "CURRENT356_AUDIT_ONLY_COMPLETION")'));
 check("literal-four-argument-constructor",controller.includes("def __init__(self, scope, scope_raw, binding, binding_raw):")&&controller.includes("super().__init__(scope, scope_raw, binding, binding_raw)"));
 check("binding-before-initialization",controller.indexOf("check_binding(binding, scope)\n    gate, failure")<controller.indexOf("gate = Original18OldestAuditResume("));
 check("runtime-source-hash-before-import",controller.includes("exec(compile(raw, str(path), \"exec\"), module.__dict__)")&&controller.includes("require(actual == expected")&&controller.indexOf("require(actual == expected")<controller.indexOf("exec(compile(raw"));
 check("no-network-import-or-shell",!/\b(?:import requests|import urllib|from urllib|subprocess\.run|os\.system|git fetch|curl )/.test(controller));
 check("direct-roots-disjoint",controller.includes("not roots[0].is_relative_to(roots[1])")&&controller.includes("not roots[1].is_relative_to(roots[0])")&&controller.includes("not any(path.is_relative_to(p) for p in roots)"));
 check("all-direct-inputs-protected",prep.includes("len(expected_paths) == 156 and exact_paths(self.inputs) == expected_paths")&&prep.includes('self.protected_inputs)'));
 check("root-and-peer-full-byte-pins",prep.includes('valid_pin(self.binding[binding_key], binding_key)')&&prep.includes('expected["bytes"] <= self.limits["small_input_bytes"]')&&prep.includes('host["all_original_members_authenticated"] is True'));
 check("original-failure-no-new-post-epoch",originals.includes('failed_rec["process"] is None')&&originals.includes('failed_rec["context_after"] is None'));
 check("original07-08-source-replay-reuse",originals.includes('replay_rec["command"][-2:] == ["-v", row["module"]]')&&originals.includes('compile_rec["context_after"] == replay_rec["context_before"]'));
 check("exact-decimal-native-validation",originals.includes("parse_float=Decimal")&&originals.includes("to_integral_value(rounding=ROUND_CEILING)"));
 check("unchanged-native-budget-cap-before-debit",remaining.indexOf('wall = min(wall, caps["wall_seconds"]')<remaining.indexOf('wall -= prior["wall_seconds"]')&&remaining.indexOf('cpu = min(cpu, caps["cpu_seconds"]')<remaining.indexOf('cpu -= prior["cpu_seconds"]'));
 check("whole-carrier-current-record",prep.includes('self.carrier_path = g.regular_path')&&prep.includes('self.carrier_record = g.file_record')&&prep.includes('g.require_identity(self.carrier_record, s["original356"]["archive_record"], "whole current356")'));
 const protection=method(engine,"protected_unchanged");
 check("existing-separate-whole-carrier-guard",protection.includes("if self.carrier_path is not None:")&&protection.includes('file_record(self.carrier_path, old["bytes"]) == old')&&run.includes("self.protected_unchanged(full=True)"));
 check("no-duplicated-carrier-protected-map",!controller.includes("self.protected_inputs[str(self.carrier_path)]"));
 check("runtime-inventory-local-only",prep.includes("g.runtime_inventory(s, self.runtime, True)")&&!prep.includes("extract_runtime(")&&!prep.includes("materialize_runtime("));
 check("source-unaltered-audit-two-spans",prep.includes('require(raw == source, "Original compiled source bytes changed")')&&prep.includes('require(fixed == revised_audit, "Audit repair changed more than the two opens")'));
 check("restored-epoch-exact34-89",prep.includes("len(self.objects) == 34 and len(self.initial_context) == 89")&&prep.includes('projection(self.initial_context) == s["revised_context_projection"]'));
 check("both-current-compiler-observations",run.includes('self.observed_compiler("before-native")')&&run.includes('self.observed_compiler("after-native")'));
 check("full-audit-axioms-equal-original-compile",run.includes("observed == self.original_compile_axioms")&&method(engine,"stage").includes('require(after == before, "Imported audit changed objects or source bytes")'));
 check("final-context-object-exact-equality",run.includes("final == self.initial_context and self.objects == self.initial_objects")&&run.includes("len(final) == 89 and len(self.objects) == 34"));
 check("single-stage-and-compiler-final-gate",run.includes('len(self.stage_records) == 1')&&run.includes('set(self.compiler_records) == {"before-native", "after-native"}'));
 check("no-completion-with-export-error",run.includes("not self.export_errors and not self.raw_exporter.missing_members"));
 check("current-audit-only-acceptance",run.includes('"completed_module_count": 1')&&run.includes('"completed_full_endpoint_count": 1, "completed_explicit_arguments": 18')&&run.includes('"current_source_compilations": 0, "current_same_object_replays": 0'));
 check("no-ledger-or-new-object",run.includes('"new_object_files": 0')&&run.includes('"canonical_ledger_written": False')&&run.includes('"canonical_ledger_entries_added": 0'));
 check("failed-attempt-no-inferred-completion",method(controller,"close_receipt").includes('"FAILED_NO_CURRENT_AUDIT_COMPLETION"')&&method(controller,"close_receipt").includes('"failed_stage_context_after_is_not_inferred": True'));
 check("measured-current-child-cpu",method(controller,"cumulative_costs").includes("resource.getrusage(resource.RUSAGE_CHILDREN)")&&method(controller,"cumulative_costs").includes('"current_measured_child_cpu_seconds": cpu'));
 const rawNames=[];
 for(const phase of ["before-native","after-native"]){for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawNames.push("stages/compiler-"+phase+"/"+n);rawNames.push("compiler-"+phase+".json");}
 for(const n of ["started.json","process-result.json","stdout.bin","stderr.bin"])rawNames.push("stages/01-audit/"+n);
 rawNames.push("stage-inputs/01-audit.json","stage-results/01-audit.json","oldest-audit-resume-parent-validation.json","oldest-audit-resume-acceptance.json","attempt-result.json");
 check("success-raw19-members",rawNames.length===19&&new Set(rawNames).size===19&&scope.exporter_limits.raw_export_max_files===32&&scope.exporter_limits.raw_export_chunk_bytes===32768);
 check("raw-exporter-protocol-reuse",exporter.includes("ORIGINAL18_NATIVE_RAW_BEGIN")&&exporter.includes("ORIGINAL18_NATIVE_RAW_CHUNK")&&exporter.includes("ORIGINAL18_NATIVE_RAW_COMPLETE"));
 check("explicit-extra-native-members",rawNames.slice(-3).every(n=>controller.includes('"'+n+'"')));
 return {schema:"p196-original18-oldest-audit-resume-author-source-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,selected:{controller:role("controller").record,scope:role("scope").record,inactive:role("inactive_binding").record,source:role("unchanged_compiled_source").record,audit:role("corrected_full18_audit").record},inverse:{pairs:8,stages:13,positions:13},native_scope:{modules:1,endpoints:1,arguments:18,source_compiles:0,replays:0,audits:1,objects:34,context_files:89},success_raw_members:rawNames,authority_qualification:"Historical Root and peer admissions are provenance; future execution/authority binding remains NULL. Oldest is compiled/replayed, not yet full18 accepted.",operations:input.actions,authorship:input.authorship,current_audit_output:null};
}
