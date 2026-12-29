function review226(f,old,actual,H){
function canon(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return "["+x.map(canon).join(",")+"]";return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";}
const rows=[],c=(name,pass,detail)=>rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),j=p=>JSON.parse(f[p]),eq=(a,b)=>canon(a)===canon(b),pin=H.fingerprint;
const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],br=f["reference/baseline221/HOSTED_RUNNER.py"],bw=f["reference/baseline221/HOSTED_WORKFLOW.yml.txt"],d=j("EXACT_CONTROLLER_DELTA.json"),am=j("EXACT_IDENTITY_AMENDMENT.json"),input=j("INPUT_BINDINGS.json"),t=j("ACTIVATION.TEMPLATE.json"),cm=j("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),g=j("SOURCE_IMPORT_CLOSURE.json"),ids=j("ACCEPTED_OBJECT_IDENTITIES_50.json"),q=j("QUERY_INVENTORY.json");
function apply(s,ops,reverse=false){for(const x of reverse?[...ops].reverse():ops){const a=reverse?x.after:x.before,b=reverse?x.before:x.after;if(s.split(a).length-1!==x.occurrences)throw Error("Span "+x.label);s=s.split(a).join(b);}return s;}
c("whole13-group runner forward",apply(br,d.runner)===r);c("whole13-group runner reverse",apply(r,d.runner,true)===br);
c("whole6-group workflow forward",apply(bw,d.workflow)===w);c("whole6-group workflow reverse",apply(w,d.workflow,true)===bw);
c("exact group counts",d.runner.length===13&&d.workflow.length===6);
const labels=["scope_docstring","packet_root","minimal_provider_selection","sole_target_and_complete_query_contract","selected_count","carrier_count","restored_count","final_restoration_count","authority_provider_count","result_schema","success_status","authority_status","actual_Root_identity_continuity_516_to_797"];
c("only current scope count identity substitutions",eq(d.runner.map(x=>x.label),labels));
c("narrow797 runner exact",apply(old["HOSTED_RUNNER.py"],[am.runner_group])===r&&apply(r,[am.runner_group],true)===old["HOSTED_RUNNER.py"]);
c("narrow797 workflow exact",apply(old["HOSTED_WORKFLOW.yml.txt"],[am.workflow_group])===w&&apply(w,[am.workflow_group],true)===old["HOSTED_WORKFLOW.yml.txt"]);
function met(raw,ops,reverse,shapeRaw){
 let v=JSON.parse(raw);for(const o of reverse?[...ops].reverse():ops){const op=reverse?({replace:"replace",add:"remove",remove:"add"}[o.operation]):o.operation,a=reverse?o.after:o.before,b=reverse?o.before:o.after;let n=v;for(const k of o.path.slice(0,-1))n=n[k];const k=o.path.at(-1);if(o.path.length===0){if(!eq(v,a))throw Error("Metadata root preimage");v=b;continue;}if(op==="add"){if(Object.prototype.hasOwnProperty.call(n,k))throw Error("Metadata existing add");n[k]=b;}else{if(!eq(n[k],a))throw Error("Metadata preimage");if(op==="remove")delete n[k];else n[k]=b;}}
 const shape=JSON.parse(shapeRaw);if(!eq(v,shape))return false;function order(x,s){if(s===null||typeof s!=="object"||Array.isArray(s))return x;return Object.fromEntries(Object.keys(s).map(k=>[k,order(x[k],s[k])]));}return JSON.stringify(order(v,shape),null,2)+"\n"===shapeRaw;
}
for(const [p,x]of Object.entries(d.metadata)){c("complete metadata forward "+p,met(f[x.preimage_path],x.operations,false,f[p]));c("complete metadata reverse "+p,met(f[p],x.operations,true,f[x.preimage_path]));c("metadata before pin "+p,eq(pin(f[x.preimage_path]),x.before));c("metadata after pin "+p,eq(pin(f[p]),x.after));}
for(const [name,path]of [["template","ACTIVATION.TEMPLATE.json"],["input","INPUT_BINDINGS.json"]]){c("identity-only metadata forward "+name,met(old[path],am[name].operations,false,f[path]));c("identity-only metadata reverse "+name,met(f[path],am[name].operations,true,old[path]));}
for(const [path,body]of Object.entries(old)){const current=f[path]===body?path:"history/agent516/"+path;c("original51 body preserved "+path,f[current]===body);}
const chunk=(s,a,b)=>{const i=s.indexOf(a),e=b?s.indexOf(b,i):s.length;if(i<0||e<i)throw Error("Missing chunk "+a);return s.slice(i,e);};
const normalized=apply(r,d.runner,true);
for(const [name,a,b]of [["provider validator","def validate_closed_manifest(","def parse_queries("],["ordered query parser","def parse_queries(","class Run:"],["stage engine and resource accounting","class Run:","def validate_activation("],["current authority gate","def validate_activation(","def emit_leaf_failure_excerpt("],["bounded failed-leaf stdout","def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],["optional postfinal exporter","def emit_public_admitted_evidence(","def main():"],["main finalization signal behavior","def main():",null]])c("whole protected "+name,chunk(normalized,a,b)===chunk(br,a,b));
c("entire runtime/resource constants exact",chunk(r,"STANDARD_PINS = ","class VerificationError")===chunk(br,"STANDARD_PINS = ","class VerificationError"));
c("same actual221 runner at native HEAD",actual.runner===br);
c("same actual221 workflow at native HEAD",actual.workflow===bw);
const activation=JSON.parse(actual.activation);
c("actual221 consumed pins",activation.approved_runner_sha256===pin(br).sha256&&activation.approved_workflow_sha256===pin(bw).sha256&&activation.approved_preparation_commit==="aff34d425c7f9aa55336aadef52f28853402a30c");
c("historical actual agent516 retained",activation.task.agentNumber===516&&activation.task.owner==="bowen");
c("only current actor797 guard",r.split('task["agentNumber"] == 797').length===2&&!r.includes('task["agentNumber"] == 516')&&r.includes('task["owner"] == "bowen"'));
const targetRaw=chunk(r,"TARGETS = ","STANDARD_PINS = ").slice("TARGETS = ".length).trim(),target=input.ordered_targets[0],name="SixElevenFutureSupport",src=f["source/"+name+".lean.txt"],aud=f["source/"+name+"Audit.lean.txt"];
c("no nonPython JSON tokens",!/\b(?:null|true|false)\b/.test(targetRaw.replace(/"(?:[^"\\]|\\.)*"/g,"")));
c("exact sole226 target",eq(JSON.parse(targetRaw),input.ordered_targets)&&input.ordered_targets.length===1&&target.module===name);
c("source exact pin",pin(src).git_blob_sha1==="4c498917fea8f1949c249ce2a4d710ea51549096"&&target.source_git_sha1===pin(src).git_blob_sha1&&eq(target.source_pin,[pin(src).bytes,pin(src).sha256]));
c("full14 audit exact pin",pin(aud).git_blob_sha1==="b735c02f537e0759134d2da9980b7380a31451e2"&&target.audit_git_sha1===pin(aud).git_blob_sha1&&eq(target.audit_pin,[pin(aud).bytes,pin(aud).sha256]));
const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x)),imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
c("all2 frozen source commands",eq(commands(src),target.source_commands)&&eq(target.source_commands,q.source_commands)&&target.source_commands.length===2);
c("all4 frozen audit commands",eq(commands(aud),target.audit_commands)&&eq(target.audit_commands,q.audit_commands)&&target.audit_commands.length===4);
const expectedSource=[["check","P196.Research.SixElevenFutureSupport.same_six_eleven_future_successor_support"],["axioms","P196.Research.SixElevenFutureSupport.same_six_eleven_future_successor_support"]];
const expectedAudit=[...expectedSource,["check","P196.Research.SixElevenFutureSupportAudit.literal_same_six_eleven_future_successor_support"],["axioms","P196.Research.SixElevenFutureSupportAudit.literal_same_six_eleven_future_successor_support"]];
c("every fully qualified query output exact",eq(target.source_queries,expectedSource)&&eq(target.audit_queries,expectedAudit)&&eq(q.source_queries,expectedSource)&&eq(q.audit_queries,expectedAudit)&&q.total_outputs===6);
c("one full14 literal; original26 excluded",q.literal_declarations===1&&(aud.match(/^theorem literal_/gm)||[]).length===1&&eq(q.public_arities,[14])&&eq(q.full_literal_arities,[14])&&input.source_scope.wrapper26_selected===false);
c("source imports Foundation only",eq(imports(src),["P196.Foundations.LychrelDigitSums"])&&eq(target.source_imports,imports(src)));
c("audit imports sole new226",eq(imports(aud),[name])&&eq(target.audit_imports,imports(aud)));
const selected=JSON.parse(chunk(r,"SELECTED_PROVIDERS = ","TARGETS = ").slice("SELECTED_PROVIDERS = ".length)),foundation="P196.Foundations.LychrelDigitSums",basecm=j("reference/baseline221/CLOSED_ACCEPTED_OBJECT_MANIFEST.json");
c("historical50 bytes exact",pin(f["ACCEPTED_OBJECT_IDENTITIES_50.json"]).git_blob_sha1==="56a87fbf7ba048dd1130848a384589ca3c82dc26"&&ids.objects.length===50);
c("exact minimal one-provider union",eq(selected,[foundation])&&eq(g.topological_order,selected)&&eq(g.direct_imports,selected)&&eq(g.accepted_imports,{[foundation]:["Std"]})&&eq(cm.accepted_imports,g.accepted_imports)&&cm.objects.length===1&&cm.objects[0].module===foundation);
c("current Foundation row equals accepted baseline",eq(cm.objects[0],basecm.objects.find(x=>x.module===foundation)));
const obj=cm.objects[0].expected_object,identity=ids.objects.find(x=>x.module===foundation);
c("raw Foundation original pin",obj.bytes===13922984&&obj.sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"&&obj.permissions===420&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>obj[k]===identity[k]));
c("eleven original parts retained",cm.objects[0].parts.length===11&&g.encoded_parts===11&&input.provider_selection.encoded_parts===11);
c("known encoded and object totals",cm.objects[0].parts.reduce((n,x)=>n+x.bytes,0)===input.provider_selection.encoded_total_bytes&&g.total_object_bytes===13922984&&input.provider_selection.total_object_bytes===13922984);
c("historical49 other providers excluded",g.excluded_historical_modules.length===49&&g.excluded_historical_modules.every(x=>x!==foundation)&&eq([...g.excluded_historical_modules].sort(),ids.objects.filter(x=>x.module!==foundation).map(x=>x.module).sort()));
const six={historical:50,selected:1,carriers:1,restored:1,finalized:1,authority:1},count=j("COUNT_JOIN_EVIDENCE.json");
c("all metadata count joins",Object.entries(six).every(([k,v])=>input.count_joins[k]===v&&count[k]===v));
const guards=[
["historical",'require(len(recorded) == 50 and len({row["module"] for row in recorded}) == 50,'],
["selected","require(len(SELECTED_PROVIDERS) == 1 and len(set(SELECTED_PROVIDERS)) == 1 and"],
["carriers",'require(len(carriers) == 1 and len({row["module"] for row in carriers}) == 1 and'],
["restored","require(len(self.provider_paths) == 1,"],
["finalized",'len(self.report["restored_accepted_objects"]) == 1)'],
["authority",'"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 1,']];
for(const [k,s]of guards)c("actual current "+k+" count guard",r.split(s).length===2);
c("complete closure disabled",cm.complete===true&&cm.unresolved.length===0&&cm.activation_enabled===false&&eq(cm.target_order,[name]));
c("template accepted1 zero repeats",t.provider_restoration.accepted_modules===1&&t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0);
c("source selected parent not rebuilt",input.provider_selection.provider_compile_replay_allowed===false&&input.provider_selection.current_physical_presence_claimed===false&&input.provider_selection.Std_from_unchanged_runtime===true);
for(const [k,path]of Object.entries(input.pin_paths))c("current complete input pin "+k,typeof f[path]==="string"&&eq(pin(f[path]),input.pins[k]),path);
c("template current runner workflow pins",t.approved_runner_sha256===pin(r).sha256&&t.approved_workflow_sha256===pin(w).sha256);
c("template current manifest and identity pins",eq(t.closed_manifest_pin,[pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256])&&t.physical_custody_sha256===pin(f["ACCEPTED_OBJECT_IDENTITIES_50.json"]).sha256&&cm.physical_custody_sha256===t.physical_custody_sha256);
c("template fresh authority unset",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.approved_task_id===null&&t.task===null&&t.current_control_review_pin===null);
c("input authority unset",Object.values(input.authority).every(x=>x===null));
c("operative accounting unset",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null&&input.accounting.fresh_activation_known_lower_bound===null);
const sp=j("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"),bp=j("reference/baseline221/INDEPENDENT_CURRENT_CONTROL_REVIEW.json"),ad=j("reference/actual221/ROOT_COMPONENT_ADMISSION.json");
c("genuine170/18 source authority reused",sp.independent_current_comparisons===170&&sp.independent_proof_assessments===18&&eq(sp.source_bindings["draft/SixElevenFutureSupport.lean"],pin(src))&&eq(sp.source_bindings["draft/SixElevenFutureSupportAudit.lean"],pin(aud)));
c("genuine actual baseline current control authority",bp.review.current_independent_DATA_comparisons===433&&bp.review.failed===0&&bp.review.manual_assessments===14);
c("actual221 three-gate executed baseline",ad.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&ad.native.run_id===52504854872&&ad.actual_gate_commands.length===3&&ad.actual_gate_commands.every(x=>x.returncode===0));
c("opaque complete native receipt preserved",pin(f["reference/actual221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798");
const hist=j("PRESERVED_HISTORY.json"),oh=j("reference/baseline221/PRESERVED_HISTORY.json");
c("all inherited history events exact",eq(hist.events.slice(0,oh.events.length),oh.events));
c("actual221 wrapper charged once in frozen history",hist.events.filter(x=>x.kind==="actual221_admitted_execution_baseline_unique_cost").length===1&&hist.events.find(x=>x.kind==="actual221_admitted_execution_baseline_unique_cost").wrapper_seconds==="285.339314226");
c("pending223 not treated as zero or admitted",input.accounting.pending223.wrapper_cost_seconds===null&&input.accounting.pending223.cost_already_added===false);
c("exact totals and70705 remain unknown",input.accounting.exact_total===null&&input.accounting.old70705==="INTERRUPTED_UNKNOWN"&&input.accounting.unknown_remainder==="UNQUANTIFIED"&&t.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN");
c("Root must supply latest223 charge",t.activation_instructions.includes("including later223 charge")&&input.accounting.latest_observed_known_lower_bound==="5473.0021431139926");
c("all physical resources and budgets unchanged",eq(input.resources,j("reference/baseline221/INPUT_BINDINGS.json").resources)&&eq(t.limits,j("reference/baseline221/ACTIVATION.TEMPLATE.json").limits)&&input.resources.cpu_seconds===600&&input.resources.wall_seconds===600&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
c("whole approved evidence helper same",pin(f["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&pin(f["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
c("fixed runtime map same",pin(f["STANDARD_LIBRARY_PINS.json"]).git_blob_sha1==="126f9d68aa9f8272cb7c16646e0fdd74ff7ca6e6");
c("fixed paths and result schema agree",r.includes('PACKET = "'+input.proposed_root+'"')&&r.includes('"'+input.native_result_schema+'"')&&w.includes(input.proposed_root)&&w.includes(input.proposed_workflow));
c("scope success and authority labels exact",r.includes('"PASS_SIX_ELEVEN_FUTURE_SUPPORT_CORE"')&&r.includes('"ROOT_APPROVED_SIX_ELEVEN_FUTURE_SUPPORT_CORE_ACCEPTED_OBJECTS_ONLY"'));
c("workflow permissions remain minimal",w.includes("permissions: {}")&&w.includes("timeout-minutes: 14"));
c("no candidate edit to source or runtime",d.source_edits===false&&d.standard_runtime_edits===false&&d.helper_edits===false);
return {schema:"p196-sole226-independent-current-control-checks-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_DISABLED_CONTROLS":"FAIL_CURRENT_CONTROLS",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,qualification:"Independent current DATA comparisons, not execution of author231/57, source170/18, baseline suites or Python/native. The actual221 control files were separately whole-read at the admitted native HEAD. Raw native receipt remains opaque."};
}
