function verifyCurrent221Controls(files,descriptor,carrier,sidecar,H,priorSource,priorAudit,lateNotice) {
 const checks=[], traces=[];
 const canon=x=>JSON.stringify(order(x));
 function order(x){if(Array.isArray(x))return x.map(order);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])]));return x;}
 const eq=(a,b)=>canon(a)===canon(b);
 function check(name,ok,evidence){checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});}
 const fp=s=>H.fingerprint(s), J=p=>JSON.parse(files[p]);
 const clone=x=>JSON.parse(JSON.stringify(x));
 const delta=J("EXACT_CONTROLLER_DELTA.json"),runner=files["HOSTED_RUNNER.py"],workflow=files["HOSTED_WORKFLOW.yml.txt"];
 const oldRunner=files["reference/baseline217/HOSTED_RUNNER.py"],oldWorkflow=files["reference/baseline217/HOSTED_WORKFLOW.yml.txt"];
 check("complete65 whole carrier paths",Object.keys(files).length===65&&carrier.body_count===65&&descriptor.body_count===65);
 check("complete descriptor/carrier manifest identity",eq(descriptor.body_manifest,carrier.manifest));
 for(const[path,body]of Object.entries(files))check("whole body "+path,typeof body==="string"&&eq(fp(body),carrier.manifest[path]));
 check("author readback whole count",sidecar.body_count===65&&sidecar.unique_body_count===64&&sidecar.whole_carrier_string_equal===true);
 check("candidate carrier has no executable activation file",!Object.keys(files).some(p=>/(^|\/)ACTIVATION\.json$/.test(p)));
 function replaceExact(s,find,replace,wanted,label){const count=s.split(find).length-1;check(label+" exact occurrence count",count===wanted,{count,wanted});if(count!==wanted)throw Error(label);return s.split(find).join(replace);}
 function textInverse(base,current,ops,label){
  let forward=base;for(const op of ops)forward=replaceExact(forward,op.before,op.after,op.count,label+" forward "+op.label);
  check(label+" complete forward",forward===current);
  let inverse=current;for(const op of [...ops].reverse())inverse=replaceExact(inverse,op.after,op.before,op.count,label+" inverse "+op.label);
  check(label+" complete inverse",inverse===base);
 }
 check("runner15/workflow7 exact groups",delta.runner_operations.length===15&&delta.workflow_operations.length===7);
 check("runner baseline/current full pins",eq(fp(oldRunner),delta.runner_before)&&eq(fp(runner),delta.runner_after));
 check("workflow baseline/current full pins",eq(fp(oldWorkflow),delta.workflow_before)&&eq(fp(workflow),delta.workflow_after));
 textInverse(oldRunner,runner,delta.runner_operations,"runner");
 textInverse(oldWorkflow,workflow,delta.workflow_operations,"workflow");
 function shaped(value,shape){if(Array.isArray(shape)){if(!Array.isArray(value)||value.length!==shape.length)throw Error("array shape");return shape.map((s,k)=>shaped(value[k],s));}if(shape&&typeof shape==="object"){if(!value||typeof value!=="object"||!eq(Object.keys(value).sort(),Object.keys(shape).sort()))throw Error("object shape");return Object.fromEntries(Object.keys(shape).map(k=>[k,shaped(value[k],shape[k])]));}return value;}
 function patch(raw,ops,shape,reverse,label){
  const root=JSON.parse(raw);let validated=0;
  for(const original of reverse?[...ops].reverse():ops){
   const op=reverse?{op:original.op==="add"?"remove":original.op==="remove"?"add":"replace",path:original.path,before:original.after,after:original.before}:original;
   if(!op.path.startsWith("/"))throw Error("non-rooted pointer");
   const parts=op.path.slice(1).split("/").map(k=>k.replace(/~1/g,"/").replace(/~0/g,"~"));let parent=root;
   for(const k of parts.slice(0,-1)){if(parent===undefined||parent===null||!Object.hasOwn(parent,k))throw Error("missing ancestor");parent=parent[k];}
   const key=parts.at(-1),has=Object.hasOwn(parent,key);
   if(op.op!=="add"&&(!has||!eq(parent[key],op.before)))throw Error("preimage "+label+op.path);
   if(op.op==="add"&&!Array.isArray(parent)&&has)throw Error("add overwrite "+label+op.path);
   if(op.op==="remove"){if(Array.isArray(parent))parent.splice(Number(key),1);else delete parent[key];}
   else if(op.op==="add"&&Array.isArray(parent))parent.splice(Number(key),0,clone(op.after));
   else if(op.op==="add"||op.op==="replace")parent[key]=clone(op.after);
   else throw Error("unsupported op");
   validated++;
  }
  traces.push({group:label,direction:reverse?"inverse":"forward",validated_preimages:validated});
  return JSON.stringify(shaped(root,shape),null,2)+"\n";
 }
 check("six metadata groups389 operations",delta.metadata_groups.length===6&&delta.metadata_groups.reduce((n,g)=>n+g.operations.length,0)===389);
 for(const g of delta.metadata_groups){
  check(g.after_path+" old raw pin",eq(fp(files[g.before_path]),g.before_pin));
  check(g.after_path+" new raw pin",eq(fp(files[g.after_path]),g.after_pin));
  check(g.after_path+" complete forward raw",patch(files[g.before_path],g.operations,g.after_shape,false,g.after_path)===files[g.after_path]);
  check(g.after_path+" complete inverse raw",patch(files[g.after_path],g.operations,g.before_shape,true,g.after_path)===files[g.before_path]);
 }
 const input=J("INPUT_BINDINGS.json"),act=J("ACTIVATION.TEMPLATE.json"),ids=J("ACCEPTED_OBJECT_IDENTITIES_50.json"),oldIds=J("reference/baseline217/ACCEPTED_OBJECT_IDENTITIES_49.json");
 const manifest=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),old48=J("reference/ORIGINAL_CLOSED48_MANIFEST.json"),graph=J("SOURCE_IMPORT_CLOSURE.json"),history=J("PRESERVED_HISTORY.json");
 for(const[k,path]of Object.entries(input.pin_paths))check("input whole pin "+k,eq(input.pins[k],fp(files[path])));
 check("same complete source",files["source/OneEightLow111FifteenSixReduction.lean.txt"]===priorSource);
 check("same complete full literal audit",files["source/OneEightLow111FifteenSixReductionAudit.lean.txt"]===priorAudit);
 const literalCount=(priorAudit.match(/^theorem literal_/gm)||[]).length;
 const target=descriptor.target;
 const selected=JSON.parse(runner.match(/^SELECTED_PROVIDERS = (\[[\s\S]*?\n\])\n/m)[1]);
 const targets=JSON.parse(runner.match(/^TARGETS = (\[[\s\S]*?\n\])\n/m)[1]);
 check("sole unchanged core selected",targets.length===1&&targets[0].module==="OneEightLow111FifteenSixReduction"&&eq(targets[0],target)&&eq(input.ordered_targets,targets));
 for(const [kind,body]of [["source",priorSource],["audit",priorAudit]]){
  const imports=[...body.matchAll(/^import ([^\r\n ]+)$/gm)].map(m=>m[1]);
  const ns=body.match(/^namespace ([^\r\n ]+)$/m)[1];
  const commands=body.split("\n").filter(l=>/^#(?:check |print axioms )/.test(l));
  const inventory=commands.map(l=>{const m=l.match(/^#(check|print axioms) ([A-Za-z0-9_.]+)$/);if(!m)throw Error("command");return[m[1]==="check"?"check":"axioms",m[2].startsWith("P196.")?m[2]:ns+"."+m[2]];});
  check(kind+" exact complete imports",eq(imports,target[kind+"_imports"]));
  check(kind+" exact complete commands",eq(commands,target[kind+"_commands"]));
  check(kind+" exact names/order outputs",eq(inventory,target[kind+"_queries"])&&inventory.length===4);
 }
 check("two full literal declarations",literalCount===2&&target.literal_declarations===2);
 check("wrapper26 is not selected",!targets.some(t=>/Q4/.test(t.module))&&descriptor.wrapper26_selected===false&&input.source_scope.wrapper_selected===undefined);
 check("historical50 identities retain all49",ids.objects.length===50&&oldIds.objects.length===49);
 for(let i=0;i<49;i++)check("historical row exact "+oldIds.objects[i].module,eq(ids.objects[i],oldIds.objects[i]));
 check("sole new identity208",ids.objects[49].module==="OneEightLow111ZeroNineFiniteRun");
 check("fixed34 provider subset and exact order",selected.length===34&&new Set(selected).size===34&&eq(selected,graph.topological_order)&&eq(selected,input.provider_selection.selected34));
 check("33 originals plus208",graph.original_selected===33&&selected.at(-1)==="OneEightLow111ZeroNineFiniteRun"&&!selected.includes("HeadTenTransientReflectedCarries")&&!selected.includes("OneEightLow111FifteenNineRepeatLower"));
 const oldMap=Object.fromEntries(old48.objects.map(r=>[r.module,r])),idMap=Object.fromEntries(ids.objects.map(r=>[r.module,r]));
 check("closed34 exact union",manifest.complete===true&&manifest.unresolved.length===0&&eq(manifest.objects.map(r=>r.module),selected)&&manifest.objects.length===34);
 let parts=0,bytes=0;
 for(const row of manifest.objects){
  parts+=row.parts.length;bytes+=row.expected_object.bytes;
  if(row.module!=="OneEightLow111ZeroNineFiniteRun")check("original carrier row exact "+row.module,eq(row,oldMap[row.module]));
  const ident=idMap[row.module];
  check("raw object row joins identity "+row.module,["bytes","sha256","git_blob_sha1","permissions"].every(k=>row.expected_object[k]===ident[k])&&ident.binding_match===true&&ident.symlink===false);
  check("ordered bounded carrier metadata "+row.module,row.parts.every((p,i)=>p.order===i+1&&/^[a-f0-9]{40}$/.test(p.commit)&&/^[a-f0-9]{40}$/.test(p.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(p.sha256)&&p.bytes>0&&!p.path.startsWith("/")&&!p.path.split("/").includes("..")));
 }
 check("exact53 parts74896096 raw bytes",parts===53&&bytes===74896096&&graph.encoded_parts===parts&&graph.total_object_bytes===bytes);
 const imports=graph.accepted_imports,positions=Object.fromEntries(selected.map((m,i)=>[m,i]));
 check("closed manifest graph complete and exact",eq(imports,manifest.accepted_imports)&&eq(Object.keys(imports),selected));
 for(const name of selected)check("topological dependencies "+name,imports[name].every(dep=>dep==="Std"||(positions[dep]!==undefined&&positions[dep]<positions[name])));
 const reached=new Set();function visit(n){if(n==="Std")return;if(reached.has(n))return;if(!imports[n])throw Error("missing imported source");reached.add(n);imports[n].forEach(visit);}
 graph.direct_imports.forEach(visit);
 check("no unreachable extra provider",reached.size===34&&selected.every(n=>reached.has(n)));
 check("core and208 direct graph exact",eq(graph.direct_imports,["OneEightLow111ZeroNineFiniteRun"])&&eq(imports.OneEightLow111ZeroNineFiniteRun,["ActualAncestorPhaseClosure"])&&/^import ActualAncestorPhaseClosure$/m.test(files["accepted208/source/OneEightLow111ZeroNineFiniteRun.lean.txt"]));
 const admission=J("accepted208/ROOT_COMPONENT_ADMISSION.json"),transport=J("accepted208/OBJECT_TRANSPORT.json"),dataBinding=J("accepted208/PROVIDER_CARRIER_DATA_BINDING.json"),newCarrier=manifest.objects.at(-1);
 check("genuine existing208 full admission",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.module==="OneEightLow111ZeroNineFiniteRun"&&admission.full_literal_declarations===2);
 check("same original208 object across4 records",eq(admission.actual_generated_object,transport.original_object)&&eq(transport.original_object,dataBinding.decoded_original)&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>newCarrier.expected_object[k]===transport.original_object[k]));
 check("saved208 source/audit full pins",admission.exact_source===fp(files["accepted208/source/OneEightLow111ZeroNineFiniteRun.lean.txt"]).git_blob_sha1&&admission.exact_audit===fp(files["accepted208/source/OneEightLow111ZeroNineFiniteRunAudit.lean.txt"]).git_blob_sha1);
 check("retained208 complete raw receipt identity",eq(dataBinding.receipt,fp(files["accepted208/LEAN_VERIFICATION.redacted.json"])));
 check("four208 carrier parts join original transport",newCarrier.parts.length===4&&newCarrier.parts.every((p,i)=>["order","path","bytes","sha256","git_blob_sha1"].every(k=>p[k]===transport.parts[i][k]))&&dataBinding.all_four_original_parts_whole===true);
 check("existing208 three actual saved commands",admission.actual_gate_commands.length===3&&eq(admission.actual_gate_commands.map(g=>g.kind),["compile","default_replay","full_literal_audit"])&&admission.actual_gate_commands.every(g=>g.returncode===0));
 check("provider restoration only no rebuilding",act.provider_restoration.accepted_modules===34&&act.provider_restoration.provider_compile_count===0&&act.provider_restoration.provider_replay_count===0&&input.provider_selection.provider_compile_replay_allowed===false);
 const countPins=[["historical",50,'require(len(recorded) == 50'],["selected",34,'require(len(SELECTED_PROVIDERS) == 34'],["carriers",34,'require(len(carriers) == 34'],["restored",34,'require(len(self.provider_paths) == 34'],["finalized",34,'len(self.report["restored_accepted_objects"]) == 34)'],["authority",34,'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 34,']];
 for(const[k,n,needle]of countPins)check("live count "+k,input.count_joins[k]===n&&descriptor.six_live_counts[k]===n&&runner.split(needle).length-1===1);
 function pySpan(s,head,next){const a=s.indexOf(head),b=s.indexOf(next,a+head.length);if(a<0||b<0)throw Error("python selector");return s.slice(a,b);}
 const spans=[["query_parser","def parse_queries(","\nclass Run:"],["stage_cpu_wall_cleanup","    def stage(","    def fetch_source("],["source_pin_gate","    def fetch_source(","    def restore_providers("],["native_environment","    def native_environment(","    def stop_group("],["native_serial_sequence","    def execute(","    def finalize("],["failure_hook","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],["optional_evidence_helper","def emit_public_admitted_evidence(","def main():"]];
 for(const[name,start,end]of spans)check("whole unchanged engine "+name,pySpan(runner,start,end)===pySpan(oldRunner,start,end));
 const priorInput=J("reference/baseline217/INPUT_BINDINGS.json"),priorAct=J("reference/baseline217/ACTIVATION.TEMPLATE.json");
 check("whole runtime map unchanged",files["STANDARD_LIBRARY_PINS.json"]===files["reference/baseline217/STANDARD_LIBRARY_PINS.json"]&&J("STANDARD_LIBRARY_PINS.json").files.length===1471&&eq(input.runtime,priorInput.runtime));
 check("exact unchanged resource envelope",eq(input.resources,priorInput.resources)&&eq(act.limits,priorAct.limits)&&input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.resources.cpu_count===1&&input.resources.memory_bytes===8589934592&&input.resources.stack_bytes===67108864);
 check("same outer750 reserve30 job14",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&act.runner_budget_seconds===750);
 check("actual CPU and wall postexit rejection retained",runner.includes('row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600')&&runner.includes('row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns')&&runner.includes('("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded")'));
 check("compile strict default replay literal strict same object",runner.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]')&&runner.includes('[str(checker), module], source_root, env,')&&runner.includes('require(fingerprint(target) == pin, "New object changed after default replay")')&&runner.includes('require(fingerprint(target) == pin, "New object changed after full literal audit")'));
 check("current runner workflow and template hashes",workflow.split(fp(runner).sha256).length-1===2&&act.approved_runner_sha256===fp(runner).sha256&&act.approved_workflow_sha256===fp(workflow).sha256);
 check("current fixed identity50 pins",runner.includes(fp(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256)&&runner.includes(fp(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).git_blob_sha1)&&workflow.includes(fp(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256)&&act.physical_custody_sha256===fp(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256);
 check("fixed packet/workflow paths",workflow.includes(input.proposed_root)&&input.proposed_root===descriptor.proposed_root&&input.proposed_workflow===descriptor.proposed_workflow&&!workflow.includes("hosted217"));
 check("no candidate source theorem in providers",!selected.includes(target.module)&&!manifest.objects.some(o=>o.module===target.module));
 const peer=J("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json");
 check("reuse genuinely independent Uniform source authority",peer.reviewer==="/root/uniform_gluing"&&peer.author==="/root/cap_continuation"&&peer.status==="PASS_GENUINE_INDEPENDENT_SOURCE_REVIEW"&&peer.genuine_current_review.independent_data_comparisons===90&&peer.genuine_current_review.manual_proof_and_type_assessments===18);
 check("approved core/full audit source-peer pins",peer.candidate.approved_current_sources["draft/OneEightLow111FifteenSixReduction.lean"].git_blob_sha1===target.source_git_sha1&&peer.candidate.approved_current_sources["draft/OneEightLow111FifteenSixReductionAudit.lean"].git_blob_sha1===target.audit_git_sha1);
 check("baseline control genuine Root review reused",J("reference/baseline217/ROOT_CURRENT_CONTROL_REVIEW.json").status==="PASS_CURRENT_DISABLED_CONTROLS_FRESH_ROOT_ACTIVATION_REQUIRED");
 check("source closure assumption correction preserved",J("SOURCE_CLOSURE_SCOPE_CORRECTION.json").extra197_selected===false&&J("SOURCE_CLOSURE_SCOPE_CORRECTION.json").actual_counts.selected===34);
 check("disabled authority task and operative ledger",act.enabled===false&&act.activation_id===null&&act.task===null&&act.approved_task_id===null&&act.approved_preparation_commit===null&&act.current_control_review_pin===null&&act.prior_accounting.all_column50_known_lower_bound_seconds===null);
 check("unset actual dedup checks",act.deduplication.selected_target_scope_checked===false&&act.deduplication.no_other_selected_target_launch_active===false&&act.deduplication.no_observed_selected_target_acceptance===false);
 check("input authority all unset",Object.values(input.authority).every(x=>x===null));
 check("no stated execution occurred",Object.values(input.execution).every(x=>x===0)&&Object.values(descriptor.executions).every(x=>x===0));
 const oldHistory=J("reference/baseline217/PRESERVED_HISTORY.json");
 for(const e of oldHistory.events)check("prior event retained "+e.kind,history.events.some(n=>eq(n,e)));
 check("permanent70705 unknown exactnull",act.prior_accounting.prior_consumed_seconds===null&&act.prior_accounting.all_column50_seconds===null&&act.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&act.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 check("full prior events joined to activation",eq(history.events,act.prior_accounting.historical_evidence)&&history.original153_unchanged===true&&history.raw_native_receipts_reserialized===false);
 check("frozen5133 observation not operative ledger",history.latest_observation.known_lower_bound_seconds==="5133.1741063019926"&&act.latest_root_accounting_observation.known_lower_bound_seconds==="5133.1741063019926"&&input.accounting.fresh_activation_known_lower_bound===null);
 for(const[scope,cost]of [["218","54.266697159"],["219","60.323230198"],["220","53.719123895"]])check("closed"+scope+" cost once",history.events.filter(e=>e.kind.startsWith("actual"+scope+"_")&&e.actual_added_seconds===cost).length===1);
 check("both215 failure and success retained",history.events.some(e=>e.actual_added_seconds==="29.791244346")&&history.events.some(e=>e.actual_added_seconds==="33.720479740"));
 check("actual222 late charge externally qualified",lateNotice.new_observed_lower==="5187.6628288879926"&&lateNotice.added_seconds==="54.488722586"&&lateNotice.current_raw_receipt_fetched===false&&lateNotice.exact_total===null);
 check("optional helper no zero-extra-cost assertion",act.approved_public_evidence_helper.additional_elapsed_cost_zero_claimed===false&&input.accounting.extra_helper_elapsed_zero_claimed===false);
 check("failure hook and optional helper exact current authoritative bodies",fp(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7"&&fp(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df");
 return {schema:"p196-sole221-independent-current-control-comparisons-v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,metadata_preimage_traces:traces,author194_runs:0,old_source_suites:0,old_control_suites:0,native:0,controller:0,helper:0,physical_restore:0,provider_native:0};
}
return verifyCurrent221Controls;