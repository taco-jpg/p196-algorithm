function check225(f,H,J){
const rows=[],c=(n,p)=>rows.push({name:n,pass:!!p}),j=p=>JSON.parse(f[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=H.fingerprint;
const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],br=f["reference/baseline223/HOSTED_RUNNER.py"],bw=f["reference/baseline223/HOSTED_WORKFLOW.yml.txt"],d=j("EXACT_CONTROLLER_DELTA.json"),input=j("INPUT_BINDINGS.json"),t=j("ACTIVATION.TEMPLATE.json"),g=j("SOURCE_IMPORT_CLOSURE.json"),cm=j("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=j("ACCEPTED_OBJECT_IDENTITIES_52.json"),q=j("QUERY_INVENTORY.json"),counts=j("COUNT_JOIN_EVIDENCE.json");
function apply(s,ops,reverse=false){for(const x of reverse?[...ops].reverse():ops){const a=reverse?x.after:x.before,b=reverse?x.before:x.after;if(s.split(a).length-1!==x.count)throw Error("Exact preimage "+x.label);s=s.split(a).join(b);}return s;}
c("whole runner forward",apply(br,d.runner_operations)===r);c("whole runner reverse",apply(r,d.runner_operations,true)===br);
c("whole workflow forward",apply(bw,d.workflow_operations)===w);c("whole workflow reverse",apply(w,d.workflow_operations,true)===bw);
c("exact16 and7 groups",d.runner_operations.length===16&&d.workflow_operations.length===7);
for(const x of d.metadata_operations){c("metadata forward "+x.path,J(filesafe(x.before_path),x,false)===f[x.path]);c("metadata inverse "+x.path,J(f[x.path],x,true)===filesafe(x.before_path));}
function filesafe(p){if(typeof f[p]!=="string")throw Error("Missing "+p);return f[p];}
const chunk=(s,a,b)=>{const i=s.indexOf(a),e=b?s.indexOf(b,i):s.length;if(i<0||e<i)throw Error("Missing chunk");return s.slice(i,e);};
c("all runtime and resource constants exact",chunk(r,"STANDARD_PINS = ","class VerificationError")===chunk(br,"STANDARD_PINS = ","class VerificationError"));
const labels=["current225_docstring","scope_paths_schema","packet225","recorded52_pin","selected36","sole225_target","recorded52","selected36_guard","carriers36","restored36","finalized36","authority36","scope_status","identity_filename52","identity_label","actual_successor797_guard"];
c("only exact authorized adaptation labels",eq(d.runner_operations.map(x=>x.label),labels));
const norm=apply(r,d.runner_operations,true);
for(const [a,b]of [["def validate_closed_manifest(","def parse_queries("],["def parse_queries(","class Run:"],["class Run:","def validate_activation("],["def validate_activation(","def emit_leaf_failure_excerpt("],["def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("],["def emit_public_admitted_evidence(","def main():"],["def main():",null]])c("complete protected span "+a,chunk(norm,a,b)===chunk(br,a,b));
c("actual797 owner guard only",r.split('task["owner"] == "bowen" and task["agentNumber"] == 797 and').length===2&&!r.includes('task["agentNumber"] == 516'));
const m="OneEightLow111FifteenSixFiniteZeroReduction",src=f["source/"+m+".lean.txt"],aud=f["source/"+m+"Audit.lean.txt"],target=input.ordered_targets[0];
const traw=chunk(r,"TARGETS = ","STANDARD_PINS = ").slice(10).trim();
c("no bare JSON literals in Python",!/\b(?:null|true|false)\b/.test(traw.replace(/"(?:[^"\\]|\\.)*"/g,"")));
c("sole exact225 target",eq(JSON.parse(traw),input.ordered_targets)&&input.ordered_targets.length===1&&target.module===m);
c("unchanged source225",eq(pin(src),q.source)&&pin(src).git_blob_sha1==="eafec4b7ab1ac6832338f1ef6ce59ed361f901e6");
c("unchanged full18 audit",eq(pin(aud),q.audit)&&pin(aud).git_blob_sha1==="9e0bfce7ea25132c960e441ca4e5b30a0345425b");
const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\s/.test(l)),imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm),x=>x[1]);
c("all source commands",eq(commands(src),target.source_commands)&&target.source_commands.length===2);
c("all audit commands",eq(commands(aud),target.audit_commands)&&target.audit_commands.length===2);
c("all4 output expectations",q.total_outputs===4&&["source","audit"].every(k=>target[k+"_commands"].every((line,i)=>{const x=/^#(check|print axioms) ([A-Za-z0-9_]+)$/.exec(line);return x&&target[k+"_queries"][i][0]===(x[1]==="check"?"check":"axioms")&&target[k+"_queries"][i][1]==="P196.Research."+m+(k==="audit"?"LiteralAudit":"")+"."+x[2];})));
c("one complete18 literal",target.literal_declarations===1&&(aud.match(/^theorem literal_/gm)||[]).length===1&&eq(q.public_arities,[18])&&eq(q.full_literal_arities,[18]));
c("exact two source imports",eq(imports(src),["OneEightLow111FifteenSixReduction","OneEightLow111TripleNineFiniteRun"])&&eq(imports(src),target.source_imports));
c("sole audit import",eq(imports(aud),[m]));
const oldcm=j("reference/baseline223/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldids=j("reference/baseline223/ACCEPTED_OBJECT_IDENTITIES_50.json"),oldg=j("reference/baseline223/SOURCE_IMPORT_CLOSURE.json");
c("all50 old identities unchanged",ids.objects.length===52&&eq(ids.objects.slice(0,50),oldids.objects));
c("all34 old carriers unchanged",cm.objects.length===36&&eq(cm.objects.slice(0,34),oldcm.objects));
const selected=JSON.parse(chunk(r,"SELECTED_PROVIDERS = ","TARGETS = ").slice("SELECTED_PROVIDERS = ".length));
c("exact36 provider order",selected.length===36&&new Set(selected).size===36&&eq(selected,g.topological_order)&&eq(selected,cm.objects.map(x=>x.module))&&eq(selected.slice(0,34),oldg.topological_order));
c("all old graph edges retained",Object.entries(oldg.accepted_imports).every(([k,v])=>eq(g.accepted_imports[k],v))&&eq(cm.accepted_imports,g.accepted_imports));
const seen=new Set(),active=new Set();let bad=false;
function visit(n){if(n==="Std")return;if(active.has(n)||!g.accepted_imports[n]){bad=true;return;}if(seen.has(n))return;active.add(n);for(const p of g.accepted_imports[n]){visit(p);if(p!=="Std"&&selected.indexOf(p)>=selected.indexOf(n))bad=true;}active.delete(n);seen.add(n);}
target.source_imports.forEach(visit);
c("minimal reachable36 with no gaps cycles",!bad&&seen.size===36&&selected.every(x=>seen.has(x))&&!selected.includes(m));
for(const row of cm.objects){const id=ids.objects.find(x=>x.module===row.module);c("exact identity "+row.module,!!id&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===row.expected_object[k])&&id.binding_match===true&&id.symlink===false);const prev=oldcm.objects.find(x=>x.module===row.module);if(prev)c("unchanged original carrier "+row.module,eq(row,prev));}
c("66 encoded parts",cm.objects.reduce((n,x)=>n+x.parts.length,0)===66&&g.encoded_parts===66);
c("79280168 decoded bytes",cm.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===79280168&&g.total_object_bytes===79280168);
for(const [n,name,run,parts]of [[221,"OneEightLow111FifteenSixReduction",52504854872,9],[223,"OneEightLow111TripleNineFiniteRun",52509992196,4]]){
 const a=j("accepted"+n+"/ROOT_COMPONENT_ADMISSION.json"),tr=j("accepted"+n+"/OBJECT_TRANSPORT.json"),row=cm.objects.find(x=>x.module===name);
 c("actual three-gate parent"+n,a.module===name&&a.native.run_id===run&&a.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&a.actual_gate_commands.length===3&&a.actual_gate_commands.every(x=>x.returncode===0));
 c("actual same original object"+n,["bytes","sha256","git_blob_sha1","permissions"].every(k=>a.actual_generated_object[k]===row.expected_object[k]&&tr.original_object[k]===row.expected_object[k]));
 c("parent original source audit"+n,pin(f["accepted"+n+"/source/"+name+".lean.txt"]).git_blob_sha1===a.exact_source&&pin(f["accepted"+n+"/source/"+name+"Audit.lean.txt"]).git_blob_sha1===a.exact_audit);
 c("parent source import208"+n,eq(imports(f["accepted"+n+"/source/"+name+".lean.txt"]),["OneEightLow111ZeroNineFiniteRun"]));
 c("parent admission pin"+n,["bytes","sha256","git_blob_sha1","mode"].every(k=>row.admission[k]===pin(f["accepted"+n+"/ROOT_COMPONENT_ADMISSION.json"])[k]));
 c("opaque parent receipt pin"+n,["bytes","sha256","git_blob_sha1","mode"].every(k=>row.admission.actual_receipt[k]===pin(f["accepted"+n+"/LEAN_VERIFICATION.redacted.json"])[k]));
 c("all original ordered parts"+n,row.encoding==="base64"&&row.parts.length===parts&&row.parts.every((p,i)=>p.order===i+1&&Object.entries(tr.parts[i]).every(([k,v])=>eq(p[k],v))&&p.commit===row.admission.commit));
 c("no invented physical presence"+n,ids.objects.find(x=>x.module===name).exists===null&&row.provenance.original48_member===false);
}
const six={historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36};
c("six counts exact",eq(input.count_joins,six)&&eq(counts.counts,six)&&counts.gates.length===6);
for(const x of counts.gates)c("actual count guard "+x.name,x.count===six[x.name]&&r.split(x.selector).length===2&&r.split("\n")[x.line-1]===x.text);
c("complete sole225 closed manifest disabled",cm.complete===true&&cm.unresolved.length===0&&cm.activation_enabled===false&&eq(cm.target_order,[m]));
c("template exact runner workflow pins",t.approved_runner_sha256===pin(r).sha256&&t.approved_workflow_sha256===pin(w).sha256);
c("template exact identity and closed pins",t.physical_custody_sha256===pin(f["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256&&cm.physical_custody_sha256===t.physical_custody_sha256&&eq(t.closed_manifest_pin,[pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
c("36 restored zero provider stages",t.provider_restoration.accepted_modules===36&&t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0);
c("template fresh authority unset",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.approved_task_id===null&&t.task===null&&t.current_control_review_pin===null);
c("input fresh authority unset",Object.values(input.authority).every(x=>x===null));
c("actor797 constraint is not a grant",t.required_actual_actor.owner==="bowen"&&t.required_actual_actor.agentNumber===797&&t.required_actual_actor.task===null&&t.required_actual_actor.fence===null&&t.required_actual_actor.expiresAt===null);
for(const [key,path]of Object.entries(input.pin_paths))c("current input pin "+key,typeof f[path]==="string"&&eq(pin(f[path]),input.pins[key]));
const act=j("reference/baseline223/ACTUAL_ACTIVATION.json"),peer=j("reference/baseline223/INDEPENDENT_CONTROL_REVIEW.json"),sp=j("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json");
c("actual223 consumed baseline pins",act.approved_runner_sha256===pin(br).sha256&&act.approved_workflow_sha256===pin(bw).sha256&&act.approved_preparation_commit==="b4127f7ba458f410d93cca903aa9be36d0ce73fa");
c("genuine baseline558/14 authority",peer.independent_comparisons.passed===558&&peer.independent_comparisons.failed===0&&peer.manual_assessments===14);
c("genuine source137/13 exact bytes",sp.independent_current_comparisons.passed===137&&sp.independent_current_comparisons.failed===0&&sp.manual_assessments.length===13&&eq(sp.candidate.source,pin(src))&&eq(sp.candidate.full_literal_audit,pin(aud)));
c("full18 source authority4 outputs",eq(sp.public_arities,[18])&&eq(sp.full_literal_arities,[18])&&sp.required_outputs.source===2&&sp.required_outputs.literal===2&&sp.required_outputs.total===4);
c("raw221 receipt opaque",pin(f["accepted221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798");
c("raw223 receipt opaque",pin(f["accepted223/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="808a1b4cc89c7a68aed58a4dd69dcf514546a306");
const hist=j("PRESERVED_HISTORY.json"),oh=j("reference/baseline223/PRESERVED_HISTORY.json");
c("whole prior event prefix retained",eq(hist.events.slice(0,oh.events.length),oh.events)&&hist.events.length===oh.events.length+1);
c("new223 charge exactly once",hist.events.filter(x=>x.kind==="actual223_admitted_executed_control_baseline_and_reused_provider").length===1&&hist.events.at(-1).actual_added_seconds==="35.858915028"&&j("accepted223/ROOT_COMPONENT_ADMISSION.json").cost.actual_whole_wrapper_seconds==="35.858915028");
function units(s){const [a,b=""]=s.split(".");return BigInt(a)*10n**13n+BigInt(b.padEnd(13,"0"));}
c("known lower arithmetic",units("5473.0021431139926")+units("35.858915028")===units("5508.8610581419926"));
c("exact totalsnull and unknown70705 retained",input.accounting.known_lower_bound_seconds==="5508.8610581419926"&&input.accounting.exact_total_seconds===null&&input.accounting.old70705==="INTERRUPTED_UNKNOWN"&&input.accounting.unknown_remainder==="UNQUANTIFIED");
c("operative ledger unset and complete history",t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null&&t.prior_accounting.all_column50_known_lower_bound_seconds===null&&eq(t.prior_accounting.historical_evidence,hist.events));
c("resource limits and budgets unchanged",eq(t.limits,j("reference/baseline223/ACTIVATION.TEMPLATE.json").limits)&&eq(input.resources,j("reference/baseline223/INPUT_BINDINGS.json").resources)&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
c("approved helper bytes unchanged",pin(f["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&pin(f["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
c("current paths and schema agree",r.includes('PACKET = "'+input.proposed_root+'"')&&r.includes('"schema": "'+input.native_result_schema+'"')&&w.includes(input.proposed_root)&&w.includes(input.proposed_workflow));
c("current success and approval labels",r.includes('"PASS_FIFTEEN_SIX_FINITE_ZERO_REDUCTION_CORE"')&&r.includes('"ROOT_APPROVED_FIFTEEN_SIX_FINITE_ZERO_REDUCTION_CORE_ACCEPTED_OBJECTS_ONLY"'));
c("preparation performed no native action",Object.values(input.execution).every(x=>x===0));
return {schema:"p196-sole225-recovered-author-current-observations-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_DATA_ONLY":"FAIL_CURRENT_DATA_ONLY",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,qualification:"Current author DATA comparison only after reset and Root-authorized797 guard change. No proof/native/controller/helper/provider execution or broad old-suite rerun. Opaque native receipts remain text."};}
