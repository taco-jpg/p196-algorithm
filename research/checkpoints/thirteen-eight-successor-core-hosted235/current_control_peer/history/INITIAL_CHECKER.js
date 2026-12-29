function reviewCurrent235(input,H){
 const {files:f,descriptor:d,index:idx,readback:rb,raws,actual232,rootSource,rootAudit,rootSourcePeer}=input;
 const rows=[]; const canon=x=>JSON.stringify(H.canon(x));
 const eq=(a,b)=>canon(a)===canon(b);
 function check(name,pass,detail){rows.push({name,pass,...(detail===undefined?{}:{detail})});}
 function pinEq(a,b){return !!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);}
 function pin(name,body,want){const got=H.fingerprint(body);check(name,pinEq(got,want),{actual:got,expected:want});return got;}
 const parse=p=>JSON.parse(f[p]);
 const delta=parse("EXACT_CONTROLLER_DELTA.json"),meta=parse("EXACT_METADATA_DELTA.json"),bindings=parse("INPUT_BINDINGS.json"),activation=parse("ACTIVATION.TEMPLATE.json");
 const query=parse("QUERY_INVENTORY.json"),manifest=parse("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),baseManifest=parse("reference/baseline232/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),graph=parse("SOURCE_IMPORT_CLOSURE.json");
 pin("complete indexed current packet",raws.index,d.complete_carrier_index);
 pin("complete current readback",raws.readback,d.readback);
 check("complete unique current member set",Object.keys(f).length===idx.body_count&&new Set(idx.members.map(x=>x.path)).size===idx.body_count&&idx.members.length===rb.members.length);
 const manifestPins={};
 for(const row of idx.members){
   const got=H.fingerprint(f[row.path]);manifestPins[row.path]=got;
   const rr=rb.members.find(x=>x.path===row.path);
   check("current whole body and readback:"+row.path,pinEq(got,row)&&pinEq(got,rr));
 }
 check("actual executed232 runner whole body",f["reference/baseline232/HOSTED_RUNNER.py"]===actual232.runner);
 check("actual executed232 workflow whole body",f["reference/baseline232/HOSTED_WORKFLOW.yml.txt"]===actual232.workflow);
 check("actual executed232 activation remains historical",f["reference/actual232/ORIGINAL_ACTIVATION.json"]===actual232.activation);
 pin("actual232 runner pin",actual232.runner,d.executed_baseline.actual_head_runner);
 pin("actual232 workflow pin",actual232.workflow,d.executed_baseline.actual_head_workflow);
 pin("actual232 activation pin",actual232.activation,d.executed_baseline.original_activation);
 for(const [kind,path,baseline,wanted] of [
   ["runner","HOSTED_RUNNER.py",actual232.runner,6],
   ["workflow","HOSTED_WORKFLOW.yml.txt",actual232.workflow,4]]){
   const groups=delta[kind+"_groups"];check(kind+" exact group count",groups.length===wanted);
   let forward=baseline;for(const g of groups){
     const n=forward.split(g.before).length-1;check(kind+" forward span:"+g.id,n===g.occurrences);
     forward=forward.split(g.before).join(g.after);
   }
   check(kind+" whole forward equals current",forward===f[path]);
   let inverse=f[path];for(const g of groups.slice().reverse()){
     const n=inverse.split(g.after).length-1;check(kind+" inverse span:"+g.id,n===g.occurrences);
     inverse=inverse.split(g.after).join(g.before);
   }
   check(kind+" whole inverse recovers actually executed body",inverse===baseline);
 }
 const approvedRunnerIds=["new_target_purpose","fresh_packet","corrected235_source_full_audit_queries_and_genuine_authority","fresh_result_schema","fresh_pass_status","fresh_required_approval_status"];
 const approvedWorkflowIds=["fresh_title_and_step_description","fresh_all_scoped_slug_locations","fresh_packet_numeric_scope","new_runner_sha256"];
 check("six runner changes limited to reviewed constants",eq(delta.runner_groups.map(x=>x.id),approvedRunnerIds));
 check("four workflow changes limited to reviewed labels and pins",eq(delta.workflow_groups.map(x=>x.id),approvedWorkflowIds));
 const targets=JSON.parse(f["HOSTED_RUNNER.py"].split("\n").find(x=>x.startsWith("TARGETS = ")).slice("TARGETS = ".length));
 check("one target and identical complete target metadata",targets.length===1&&eq(targets,bindings.ordered_targets)&&targets[0].module==="OneEightLow111ThirteenEightSuccessor");
 const t=targets[0];
 pin("corrected exact source",f["source/"+t.module+".lean.txt"],d.source);
 pin("unchanged full literal audit",f["source/"+t.module+"Audit.lean.txt"],d.full_audit);
 check("source equals Root published corrected source",f["source/"+t.module+".lean.txt"]===rootSource);
 check("audit equals Root published full audit",f["source/"+t.module+"Audit.lean.txt"]===rootAudit);
 check("genuine206/18 source report equals published bytes",f["reference/peer235/INDEPENDENT_SOURCE_REVIEW.json"]===rootSourcePeer);
 check("source and audit target pins current",eq(t.source_pin,[d.source.bytes,d.source.sha256])&&t.source_git_sha1===d.source.git_blob_sha1&&eq(t.audit_pin,[d.full_audit.bytes,d.full_audit.sha256])&&t.audit_git_sha1===d.full_audit.git_blob_sha1);
 check("original public/full17 interfaces retained",eq(bindings.source_scope.public_arities,[17,17])&&eq(bindings.source_scope.full_literal_arities,[17,17])&&eq(query.public_arities,[17,17])&&eq(query.full_literal_arities,[17,17]));
 for(const kind of ["source","audit"]){
   const body=f["source/"+t.module+(kind==="audit"?"Audit":"")+".lean.txt"];
   const commands=body.split("\n").map(x=>x.trim()).filter(x=>/^#(?:check|print axioms)\s/.test(x));
   const imports=body.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
   check(kind+" exact four source commands",commands.length===4&&eq(commands,t[kind+"_commands"])&&eq(commands,query[kind+"_commands"]));
   check(kind+" complete four expected parsed outputs",t[kind+"_queries"].length===4&&eq(t[kind+"_queries"],query[kind+"_queries"]));
   check(kind+" exact imports",eq(imports,t[kind+"_imports"])&&eq(imports,query[kind+"_imports"]));
 }
 check("sole already admitted228 direct dependency",eq(t.source_imports,["OneEightLow111SmallSurvivorSuccessor"]));
 check("all eight output counts agree",query.ordered_outputs===8&&bindings.source_scope.source_outputs===4&&bindings.source_scope.audit_outputs===4&&bindings.source_scope.total_outputs===8&&t.literal_declarations===2);
 check("current full literal description matches actual17400 and17/17",/17400/.test(query.full_literal_gate)&&/17\/17/.test(query.full_literal_gate)&&!/11737|18\/17/.test(query.full_literal_gate));
 check("allowed axiom set unchanged",eq(query.allowed_axioms,["propext","Classical.choice","Quot.sound"]));
 for(const [name,p]of Object.entries(bindings.pin_paths)){
   const expected=bindings.pins[name];check("named input current whole pin:"+name,pinEq(manifestPins[p],expected),{path:p});
 }
 check("every named input has a path",eq(Object.keys(bindings.pins).sort(),Object.keys(bindings.pin_paths).sort()));
 check("provider whole object records unchanged",eq(manifest.objects,baseManifest.objects));
 check("provider imports unchanged",eq(manifest.accepted_imports,baseManifest.accepted_imports));
 check("historical52 identities exact",f["ACCEPTED_OBJECT_IDENTITIES_52.json"]===f["reference/baseline232/ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 check("all standard library pins exact",f["STANDARD_LIBRARY_PINS.json"]===f["reference/baseline232/STANDARD_LIBRARY_PINS.json"]);
 check("original optional evidence helper exact",f["PUBLIC_EVIDENCE_EXPORT.py"]===f["reference/baseline232/PUBLIC_EVIDENCE_EXPORT.py"]);
 check("36 providers and72 parts exact",manifest.objects.length===36&&manifest.objects.reduce((n,x)=>n+x.parts.length,0)===72);
 check("81937768 raw provider bytes exact",manifest.objects.reduce((n,x)=>n+x.expected_object.bytes,0)===81937768);
 check("graph imports equal closed manifest",eq(graph.accepted_imports,manifest.accepted_imports)&&eq(graph.direct_imports,t.source_imports));
 const visited=new Set();let topology=true;for(const mod of graph.topological_order){if(visited.has(mod))topology=false;for(const dep of graph.accepted_imports[mod]||[])if(dep!=="Std"&&!visited.has(dep))topology=false;visited.add(mod);}
 check("provider graph exact topological36",topology&&visited.size===36&&eq([...visited].sort(),manifest.objects.map(x=>x.module).sort()));
 const reachable=new Set();function visit(x){if(reachable.has(x)||x==="Std")return;reachable.add(x);for(const dep of graph.accepted_imports[x]||[])visit(dep);}for(const x of graph.direct_imports)visit(x);
 check("entire minimal closure reachable",reachable.size===36&&eq([...reachable].sort(),[...visited].sort()));
 check("no232 or234 or proposed235 provider",!manifest.objects.some(x=>["OneEightLow111SmallSevenLowerFour","OneEightLow111FiveThirteenNineSuccessor",t.module].includes(x.module)));
 check("all current count joins exact",eq(bindings.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 const baseBindings=parse("reference/baseline232/INPUT_BINDINGS.json");
 for(const k of ["resources","runner_budget_seconds","final_reserve_seconds","job_minutes","step_minutes","runtime"])check("retained executed resource/runtime:"+k,eq(bindings[k],baseBindings[k]));
 check("600 leaf750 wrapper30 reserve14 job13 step",bindings.resources.wall_seconds===600&&bindings.runner_budget_seconds===750&&bindings.final_reserve_seconds===30&&bindings.job_minutes===14&&bindings.step_minutes===13);
 check("fresh disabled authority only",activation.enabled===false&&activation.activation_id===null&&activation.task===null&&activation.approved_preparation_commit===null&&activation.current_control_review_pin===null&&Object.values(bindings.authority).every(x=>x===null));
 check("single new target current scope",eq(activation.target_order,[t.module])&&activation.maximum_new_targets===1&&activation.scope_id==="235");
 check("current actual797 actor required",bindings.required_actual_actor.owner==="bowen"&&bindings.required_actual_actor.agentNumber===797&&bindings.required_actual_actor.task===null&&activation.required_actual_actor.agentNumber===797);
 check("no provider compilation or replay authorized",activation.provider_restoration.provider_compile_count===0&&activation.provider_restoration.provider_replay_count===0&&bindings.provider_selection.provider_compile_replay_allowed===false);
 function diff(a,b,path=[]){if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){let out=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){const ap=Object.prototype.hasOwnProperty.call(a,k),bp=Object.prototype.hasOwnProperty.call(b,k);if(ap&&bp)out.push(...diff(a[k],b[k],path.concat(k)));else out.push({path:path.concat(k),before_present:ap,after_present:bp,...(ap?{before:a[k]}:{}),...(bp?{after:b[k]}:{})});}return out;}return[{path,before_present:true,after_present:true,before:a,after:b}];}
 check("nine complete metadata documents",meta.documents.length===9&&meta.document_count===9);
 let opCount=0;
 for(const doc of meta.documents){
   const before=f[doc.baseline_path],after=f[doc.path],calculated=diff(JSON.parse(before),JSON.parse(after));
   check("metadata complete raw pins:"+doc.path,pinEq(H.fingerprint(before),doc.baseline)&&pinEq(manifestPins[doc.path],doc.current));
   check("metadata exhaustive exact semantic changes:"+doc.path,eq(calculated,doc.operations));
   opCount+=calculated.length;
 }
 check("exact metadata total",opCount===meta.operation_count);
 const ac=parse("CURRENT_PREPARATION_ACCOUNTING.json");
 check("current known lower bound preserved",ac.known_lower_bound_seconds==="6733.5973949069926");
 check("unknown costs not zero",ac.exact_total_seconds===null&&ac.old70705==="INTERRUPTED_UNKNOWN"&&ac.unknown_remainder==="UNQUANTIFIED");
 check("original accepted232 cost counted not repeated",d.executed_baseline.unique_whole_seconds==="39.075948888"&&d.executed_baseline.already_counted_once===true&&d.executed_baseline.added_again===false);
 return {schema:"p196-root797-current235-independent-control-comparisons-v1",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,metadata_operation_count:opCount,source_or_old_suite_reruns:0,controller_helper_native_provider_probe_ref_actions:0};
}