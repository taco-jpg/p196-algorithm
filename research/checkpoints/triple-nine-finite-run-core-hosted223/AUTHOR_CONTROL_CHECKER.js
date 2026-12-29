function checkSole223Controls(files,H,applyJsonDelta){
 const rows=[],json=p=>JSON.parse(files[p]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,pass,detail){rows.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});}
 const r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],baseR=files["reference/baseline221/HOSTED_RUNNER.py"],baseW=files["reference/baseline221/HOSTED_WORKFLOW.yml.txt"];
 const input=json("INPUT_BINDINGS.json"),t=json("ACTIVATION.TEMPLATE.json"),delta=json("EXACT_CONTROLLER_DELTA.json"),graph=json("SOURCE_IMPORT_CLOSURE.json"),closed=json("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ident=json("ACCEPTED_OBJECT_IDENTITIES_50.json"),q=json("QUERY_INVENTORY.json"),counts=json("COUNT_JOIN_EVIDENCE.json"),hist=json("PRESERVED_HISTORY.json"),oldHist=json("reference/baseline221/PRESERVED_HISTORY.json");
 const target=input.ordered_targets[0],module="OneEightLow111TripleNineFiniteRun",src=files["source/"+module+".lean.txt"],aud=files["source/"+module+"Audit.lean.txt"];
 function spans(s,ops,reverse=false){for(const o of reverse?[...ops].reverse():ops){const a=reverse?o.after:o.before,b=reverse?o.before:o.after,n=s.split(a).length-1;if(n!==o.count)throw Error("Span preimage "+o.label);s=s.split(a).join(b);}return s;}
 check("whole runner forward",spans(baseR,delta.runner_operations)===r);
 check("whole runner reverse",spans(r,delta.runner_operations,true)===baseR);
 check("whole workflow forward",spans(baseW,delta.workflow_operations)===w);
 check("whole workflow reverse",spans(w,delta.workflow_operations,true)===baseW);
 check("five runner and five workflow groups",delta.runner_operations.length===5&&delta.workflow_operations.length===5);
 for(const d of delta.metadata_operations){check("metadata forward "+d.path,applyJsonDelta(files[d.before_path],d,false)===files[d.path]);check("metadata reverse "+d.path,applyJsonDelta(files[d.path],d,true)===files[d.before_path]);}
 const slice=(s,a,b)=>s.slice(s.indexOf(a),b?s.indexOf(b,s.indexOf(a)):undefined);
 check("complete provider manifest validator unchanged",slice(r,"def validate_closed_manifest(","def parse_queries(")===slice(baseR,"def validate_closed_manifest(","def parse_queries("));
 check("complete actual query parser unchanged",slice(r,"def parse_queries(","class Run:")===slice(baseR,"def parse_queries(","class Run:"));
 const norm=s=>s.replaceAll("triple-nine-finite-run-core","fifteen-six-reduction-core").replaceAll("TRIPLE_NINE_FINITE_RUN_CORE","FIFTEEN_SIX_REDUCTION_CORE");
 check("whole Run stage/restoration/accounting engine unchanged except fixed scope labels",norm(slice(r,"class Run:","def validate_activation("))===slice(baseR,"class Run:","def validate_activation("));
 check("whole activation guards unchanged except fixed approval scope",norm(slice(r,"def validate_activation(","def emit_leaf_failure_excerpt("))===slice(baseR,"def validate_activation(","def emit_leaf_failure_excerpt("));
 check("whole failed leaf excerpt unchanged",slice(r,"def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence(")===slice(baseR,"def emit_leaf_failure_excerpt(","def emit_public_admitted_evidence("));
 check("whole optional admitted-evidence helper unchanged",slice(r,"def emit_public_admitted_evidence(","def main():")===slice(baseR,"def emit_public_admitted_evidence(","def main():"));
 check("whole finalization/cancellation invocation unchanged",slice(r,"def main():")===slice(baseR,"def main():"));
 check("all resource constants unchanged",slice(r,"STANDARD_PINS = ","class VerificationError")===slice(baseR,"STANDARD_PINS = ","class VerificationError"));
 const rawTargets=slice(r,"TARGETS = ","STANDARD_PINS = ").slice("TARGETS = ".length).trim();
 check("TARGETS has no bare JSON null/true/false",!/\b(?:null|true|false)\b/.test(rawTargets.replace(/"(?:[^"\\]|\\.)*"/g,"")));
 check("exact sole target metadata",eq(JSON.parse(rawTargets),input.ordered_targets)&&input.ordered_targets.length===1&&target.module===module);
 check("source current Root-reviewed bytes",eq(H.fingerprint(src),q.source)&&target.source_git_sha1==="1669f82625870172489f8cfa35913797ae4d1935"&&q.source.bytes===15314);
 check("audit current Root-reviewed bytes",eq(H.fingerprint(aud),q.audit)&&target.audit_git_sha1==="0ade32dc97595f2caf3edfad33de9adbfbd87e2c"&&q.audit.bytes===10881);
 const commands=s=>s.split("\n").filter(l=>/^#(?:check|print axioms)\s/.test(l));
 check("all six frozen source commands",eq(commands(src),target.source_commands)&&target.source_commands.length===6);
 check("all six frozen literal commands",eq(commands(aud),target.audit_commands)&&target.audit_commands.length===6);
 check("twelve ordered query expectations",target.source_queries.length===6&&target.audit_queries.length===6&&q.total_outputs===12);
 check("all query names and kinds correspond to frozen commands",["source","audit"].every(kind=>target[kind+"_commands"].every((line,n)=>{const m=/^#(check|print axioms) ([A-Za-z0-9_]+)$/.exec(line);return m&&target[kind+"_queries"][n][0]===(m[1]==="check"?"check":"axioms")&&target[kind+"_queries"][n][1]==="P196.Research."+module+(kind==="audit"?"LiteralAudit":"")+"."+m[2];})));
 check("three complete literal declarations",target.literal_declarations===3&&(aud.match(/^theorem literal_/gm)||[]).length===3);
 check("exact17 public/literal source authority retained",eq(q.public_arities,[17,17,17])&&eq(q.full_literal_arities,[17,17,17]));
 check("both anonymous diagnostics remain in same source",(src.match(/^example\s*:/gm)||[]).length===2&&src.includes("namespace P196.Research.OneEightLow111TripleNineLocalCompatibility")&&q.embedded_anonymous_examples===2&&q.separate_diagnostic_target===false);
 const imports=s=>Array.from(s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 check("sole source import accepted208",eq(imports(src),["OneEightLow111ZeroNineFiniteRun"])&&eq(target.source_imports,imports(src)));
 check("sole literal import current223",eq(imports(aud),[module])&&eq(target.audit_imports,imports(aud)));
 const oldClosed=json("reference/baseline221/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldGraph=json("reference/baseline221/SOURCE_IMPORT_CLOSURE.json");
 check("all34 carrier rows unchanged",eq(closed.objects,oldClosed.objects));
 check("entire accepted import graph unchanged",eq(graph.accepted_imports,oldGraph.accepted_imports)&&eq(closed.accepted_imports,oldClosed.accepted_imports));
 check("historical50 identity blob unchanged",H.fingerprint(files["ACCEPTED_OBJECT_IDENTITIES_50.json"]).git_blob_sha1==="56a87fbf7ba048dd1130848a384589ca3c82dc26"&&ident.objects.length===50);
 const selected=JSON.parse(slice(r,"SELECTED_PROVIDERS = ","TARGETS = ").slice("SELECTED_PROVIDERS = ".length));
 check("complete unchanged selected34 order",selected.length===34&&eq(selected,graph.topological_order)&&eq(selected,closed.objects.map(x=>x.module))&&eq(selected,oldGraph.topological_order));
 const visiting=new Set(),seen=new Set();let cycle=false,gap=false,order=true;
 function visit(n){if(n==="Std")return;if(visiting.has(n)){cycle=true;return;}if(seen.has(n))return;if(!graph.accepted_imports[n]){gap=true;return;}visiting.add(n);for(const k of graph.accepted_imports[n]){visit(k);if(k!=="Std"&&selected.indexOf(k)>=selected.indexOf(n))order=false;}visiting.delete(n);seen.add(n);}
 for(const n of target.source_imports)visit(n);
 check("exact same reachable minimal closure",!cycle&&!gap&&order&&seen.size===34&&selected.every(x=>seen.has(x)));
 check("221 leaf excluded from selected providers",!selected.includes("OneEightLow111FifteenSixReduction")&&!closed.objects.some(x=>x.module==="OneEightLow111FifteenSixReduction"));
 for(const row of closed.objects){
  const prior=oldClosed.objects.find(x=>x.module===row.module),id=ident.objects.find(x=>x.module===row.module),p=row.expected_object;
  check("unchanged accepted row "+row.module,eq(row,prior));
  check("recorded object pin "+row.module,!!id&&p.bytes===id.bytes&&p.sha256===id.sha256&&p.git_blob_sha1===id.git_blob_sha1&&p.permissions===id.permissions);
 }
 check("all53 encoded parts unchanged",closed.objects.reduce((n,x)=>n+x.parts.length,0)===53);
 check("total decoded bytes unchanged",closed.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===74896096);
 const six={historical:50,selected:34,carriers:34,restored:34,finalized:34,authority:34};
 check("all six current count joins",eq(input.count_joins,six)&&eq(counts.counts,six));
 for(const g of counts.gates)check("exact current count guard "+g.name,r.split(g.selector).length===2&&r.split("\n")[g.line-1]===g.actual_statement&&g.count===six[g.name]);
 check("carrier target restricted to223",eq(closed.target_order,[module])&&closed.complete===true&&closed.unresolved.length===0&&closed.activation_enabled===false);
 check("template restoration count34 and repeats0",t.provider_restoration.accepted_modules===34&&t.provider_restoration.provider_compile_count===0&&t.provider_restoration.provider_replay_count===0);
 check("template whole runner/workflow pins",t.approved_runner_sha256===H.fingerprint(r).sha256&&t.approved_workflow_sha256===H.fingerprint(w).sha256);
 const cp=H.fingerprint(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]);
 check("template current closed manifest pin",eq(t.closed_manifest_pin,[cp.bytes,cp.sha256]));
 check("all template authority remains absent",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.approved_task_id===null&&t.task===null&&t.current_control_review_pin===null);
 check("all input authority remains absent",Object.values(input.authority).every(x=>x===null));
 check("current operative accounting unset",t.prior_accounting.all_column50_known_lower_bound_seconds===null&&t.prior_accounting.prior_consumed_seconds===null&&t.prior_accounting.all_column50_seconds===null);
 for(const [key,path] of Object.entries(input.pin_paths))check("current complete input pin "+key,typeof files[path]==="string"&&eq(H.fingerprint(files[path]),input.pins[key]),path);
 check("input activation template pin is current",eq(input.pins.activation_template,H.fingerprint(files["ACTIVATION.TEMPLATE.json"])));
 check("source and helper sources never edited",files["PUBLIC_EVIDENCE_EXPORT.py"].includes("StoppedBySignal")&&input.source_scope.source_edited===false);
 const admission=json("reference/baseline221/ROOT_COMPONENT_ADMISSION.json"),act=json("reference/baseline221/ACTUAL_ACTIVATION.json"),peer=json("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json");
 check("actual221 admitted three-gate executed baseline",admission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&admission.native.run_id===52504854872&&admission.actual_gate_commands.length===3&&admission.actual_gate_commands.every(x=>x.returncode===0));
 check("actual221 activation bound this baseline runner",act.approved_runner_sha256===H.fingerprint(baseR).sha256&&act.approved_workflow_sha256===H.fingerprint(baseW).sha256&&act.approved_preparation_commit==="aff34d425c7f9aa55336aadef52f28853402a30c");
 check("actual221 raw large-integer receipt preserved opaque",H.fingerprint(files["reference/baseline221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798");
 check("genuine Root source peer exact current source",peer.status==="PASS_SOURCE_ONLY_NATIVE_PENDING"&&eq(peer.candidate.source,H.fingerprint(src))&&eq(peer.candidate.full_literal_audit,H.fingerprint(aud))&&peer.independent_comparisons.passed===68&&peer.independent_comparisons.failed===0&&peer.manual_assessments.length===15);
 check("source peer includes both diagnostics and12 outputs",peer.embedded_diagnostic_examples===2&&peer.required_outputs===12&&peer.native_admission===false);
 check("complete inherited history event prefix",eq(hist.events.slice(0,oldHist.events.length),oldHist.events)&&hist.events.length===oldHist.events.length+2);
 check("new221 charge exactly once",hist.events.filter(x=>x.kind==="actual221_admitted_executed_control_baseline").length===1&&hist.events.at(-1).actual_added_seconds==="285.339314226");
 check("prior222 charge exactly once",hist.events.filter(x=>x.kind==="actual222_component_admission_unique_cost_Root_report").length===1&&hist.events.at(-2).actual_added_seconds==="54.488722586");
 function units(s,d=13){const [a,b=""]=s.split(".");if(b.length>d)throw Error("Decimal width");return BigInt(a)*10n**BigInt(d)+BigInt(b.padEnd(d,"0"));}
 check("exact new lower bound arithmetic",units("5187.6628288879926")+units("285.339314226")===units("5473.0021431139926"));
 check("latest observation qualified lower bound only",input.accounting.known_lower_bound_seconds==="5473.0021431139926"&&input.accounting.exact_total_seconds===null&&input.accounting.old70705==="INTERRUPTED_UNKNOWN"&&input.accounting.unknown_remainder==="UNQUANTIFIED");
 check("fresh template and input resource limits unchanged",eq(t.limits,json("reference/baseline221/ACTIVATION.TEMPLATE.json").limits)&&eq(input.resources,json("reference/baseline221/INPUT_BINDINGS.json").resources)&&input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14);
 check("original fixed repository and branch unchanged",r.includes('REPOSITORY = "taco-jpg/p196-algorithm"')&&r.includes('BRANCH = "p196-custody/f86-v163-recovery"'));
 check("new paths and result schema agree",r.includes('PACKET = "'+input.proposed_root+'"')&&r.includes('"schema": "'+input.native_result_schema+'"')&&w.includes(input.proposed_workflow)&&w.includes(input.proposed_root));
 check("new approved status remains scope-specific",r.includes('"ROOT_APPROVED_TRIPLE_NINE_FINITE_RUN_CORE_ACCEPTED_OBJECTS_ONLY"')&&r.includes('"PASS_TRIPLE_NINE_FINITE_RUN_CORE"'));
 check("zero actual action by this preparation",Object.values(input.execution).every(x=>x===0));
 return {schema:"p196-sole223-author-current-control-observations-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_DATA_ONLY":"FAIL_CURRENT_DATA_ONLY",checks:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,qualification:"Fresh current adapter DATA comparisons only. No old control/source suite, controller, helper, compiler, checker, physical restore, executor probe or workflow was executed."};
}
