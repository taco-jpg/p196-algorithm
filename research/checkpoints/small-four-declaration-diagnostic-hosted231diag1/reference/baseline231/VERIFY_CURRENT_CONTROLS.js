function verifySole231Controls(F,H){
 const checks=[],record=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=s=>H.fingerprint(s);
 const J=p=>JSON.parse(F[p]),r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"],
 B=F["reference/baseline228r1/HOSTED_RUNNER.py"],W=F["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"],
 I=J("INPUT_BINDINGS.json"),T=J("ACTIVATION.TEMPLATE.json"),M=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),
 D=J("ACCEPTED_OBJECT_IDENTITIES_52.json"),G=J("SOURCE_IMPORT_CLOSURE.json"),Q=J("QUERY_INVENTORY.json"),
 C=J("EXACT_CONTROLLER_DELTA.json"),MD=J("EXACT_METADATA_DELTA.json");
 const target="OneEightLow111SmallFourFiniteExit",parent="OneEightLow111SmallSurvivorSuccessor";
 for(const [key,pin] of Object.entries(I.pins)){
   const path=I.pin_paths[key],actual=typeof F[path]==="string"?fp(F[path]):null;
   record("whole current input "+key,actual&&same(actual,pin),{path,expected:pin,actual});
 }
 for(const [label,after,before,ops]of[["runner",r,B,C.runner_operations],["workflow",w,W,C.workflow_operations]]){
   let inverse=after;
   for(const op of ops.slice().reverse()){
     record(label+" inverse occurrences "+op.id,inverse.split(op.after).length-1===op.count);
     inverse=inverse.split(op.after).join(op.before);
   }
   record("whole "+label+" inverse",inverse===before);
   let forward=before;
   for(const op of ops){
     record(label+" forward occurrences "+op.id,forward.split(op.before).length-1===op.count);
     forward=forward.split(op.before).join(op.after);
   }
   record("whole "+label+" forward",forward===after);
 }
 record("exact16 runner and7 workflow groups",C.runner_operations.length===16&&C.workflow_operations.length===7);
 for(const doc of MD.documents){
   const before=J(doc.before_path),after=J(doc.after_path),out={...after};
   for(const op of doc.operations){if(op.before_present)out[op.key]=op.before;else delete out[op.key];}
   const reordered={};for(const k of doc.before_key_order)reordered[k]=out[k];
   record("whole metadata inverse "+doc.id,JSON.stringify(reordered,null,2)+"\n"===F[doc.before_path]);
   record("metadata old pin "+doc.id,same(fp(F[doc.before_path]),doc.before_pin));
   record("metadata current pin "+doc.id,same(fp(F[doc.after_path]),doc.after_pin));
 }
 for(const span of C.protected_native_engine_and_helpers){
   const start=r.indexOf(span.start_anchor),end=r.indexOf(span.end_anchor,start);
   record("protected exact "+span.name,start>=0&&end>=0&&same(fp(r.slice(start,end)),span.pin));
 }
 const bs=C.protected_bootstrap_fetch;
 record("exact transport02 fetch/retry body",same(fp(w.slice(w.indexOf(bs.start_anchor),w.indexOf(bs.end_anchor,w.indexOf(bs.start_anchor)))),bs.pin));
 record("fixed Root797 claim",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797'));
 record("actual task nonempty guards retained",r.includes('bool(task["taskId"].strip())')&&r.includes('bool(activation["approved_task_id"].strip())'));
 record("six live count joins",same(I.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 const countSpans=[
 ['historical52','len(recorded) == 52 and len({row["module"] for row in recorded}) == 52'],
 ['selected36','len(SELECTED_PROVIDERS) == 36 and len(set(SELECTED_PROVIDERS)) == 36'],
 ['carriers36','len(carriers) == 36 and len({row["module"] for row in carriers}) == 36'],
 ['restored36','len(self.provider_paths) == 36'],
 ['finalized36','len(self.report["restored_accepted_objects"]) == 36'],
 ['authority36','"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 36']
 ];
 for(const[name,span]of countSpans)record("literal current gate "+name,r.split(span).length-1===1);
 record("one target final return remains1",r.includes("return len(admitted) == 1")&&r.includes('activation["maximum_new_targets"] == 1'));
 const pyTarget=r.match(/^TARGETS = (.+)$/m);
 record("new target data is one JSON-compatible Python literal",!!pyTarget&&pyTarget[1].startsWith("[")&&!/:\s*(null|true|false)(?=[,}])/.test(pyTarget[1]));
 const actualTargets=pyTarget?JSON.parse(pyTarget[1]):[];
 record("exact operative target matches input",same(actualTargets,I.ordered_targets));
 record("exact sole231 target",actualTargets.length===1&&actualTargets[0].module===target);
 const spec=actualTargets[0],source=F[I.pin_paths.source],audit=F[I.pin_paths.full_literal_audit];
 const imports=s=>Array.from(s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm),m=>m[1]);
 const commands=s=>Array.from(s.matchAll(/^#(?:check|print axioms)\s+[^\r\n]+/gm),m=>m[0]);
 record("source only accepted228 import",same(imports(source),[parent])&&same(spec.source_imports,[parent]));
 record("audit only current231 import",same(imports(audit),[target])&&same(spec.audit_imports,[target]));
 record("source full current pin",same(fp(source),Q.source)&&spec.source_git_sha1===Q.source.git_blob_sha1&&same(spec.source_pin,[Q.source.bytes,Q.source.sha256]));
 record("audit full current pin",same(fp(audit),Q.audit)&&spec.audit_git_sha1===Q.audit.git_blob_sha1&&same(spec.audit_pin,[Q.audit.bytes,Q.audit.sha256]));
 record("all six source commands",same(commands(source),spec.source_commands)&&spec.source_commands.length===6);
 record("all six full audit commands",same(commands(audit),spec.audit_commands)&&spec.audit_commands.length===6);
 record("literal count3",spec.literal_declarations===3&&(audit.match(/^theorem literal_/gm)||[]).length===3);
 record("exact18/18/17 inventory",same(Q.public_arities,[18,18,17])&&same(Q.full_literal_arities,[18,18,17]));
 for(const [kind,list]of[["source",spec.source_queries],["audit",spec.audit_queries]]){
  record(kind+" exact ordered query list",same(list,Q[kind+"_queries"])&&list.length===6);
  for(let i=0;i<list.length;i++)record(kind+" paired output "+i,list[i][0]===(i%2?"axioms":"check")&&(i%2===0||list[i][1]===list[i-1][1]));
 }
 record("source exact frozen source231",fp(source).git_blob_sha1==="4ff695d9dcdc9a012815426849537d570baa3fd9");
 record("audit exact frozen full231",fp(audit).git_blob_sha1==="65c19c0485990942bab6c94a4d57dda036647a63");
 const originalD=J("reference/baseline228r1/ACCEPTED_OBJECT_IDENTITIES_51.json"),originalM=J("reference/baseline228r1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),originalG=J("reference/baseline228r1/SOURCE_IMPORT_CLOSURE.json");
 record("complete historical52 and prior51 exact",D.objects.length===52&&same(D.objects.slice(0,51),originalD.objects));
 record("complete36 carrier rows and prior35 exact",M.objects.length===36&&same(M.objects.slice(0,35),originalM.objects));
 record("all original35 graph rows exact",Object.entries(originalG.accepted_imports).every(([k,v])=>same(v,G.accepted_imports[k])));
 record("exact selected36",G.topological_order.length===36&&same(G.topological_order,I.provider_selection.selected36));
 record("new last provider228",G.topological_order.at(-1)===parent&&same(G.accepted_imports[parent],["OneEightLow111FifteenSixReduction"]));
 record("manifest closure points current identity",M.physical_custody_sha256===fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256);
 record("manifest exact target order",same(M.target_order,[target])&&same(T.target_order,[target]));
 record("manifest closed and disabled",M.complete===true&&M.unresolved.length===0&&M.activation_enabled===false);
 record("manifest graph exact",same(M.accepted_imports,G.accepted_imports)&&same(M.provenance.graph,fp(F["SOURCE_IMPORT_CLOSURE.json"])));
 const ids=new Map(D.objects.map(x=>[x.module,x]));
 let sum=0,parts=0;
 for(const row of M.objects){
  const old=ids.get(row.module);sum+=old.bytes;parts+=row.parts.length;
  record("selected original object "+row.module,!!old&&old.binding_match===true&&old.symlink===false&&row.expected_object.bytes===old.bytes&&row.expected_object.sha256===old.sha256&&row.expected_object.git_blob_sha1===old.git_blob_sha1&&row.expected_object.permissions===old.permissions);
  for(const part of row.parts)record("pinned carrier "+row.module+" "+(part.order??row.parts.indexOf(part)),/^[0-9a-f]{40}$/.test(part.commit)&&/^[0-9a-f]{40}$/.test(part.git_blob_sha1)&&/^[0-9a-f]{64}$/.test(part.sha256)&&Number.isInteger(part.bytes)&&part.bytes>0&&!part.path.startsWith("/")&&!part.path.split("/").includes(".."));
 }
 record("exact72 parts and81937768 bytes",parts===72&&sum===81937768);
 const reached=new Set(),visiting=new Set();
 function visit(n){if(n==="Std")return;if(reached.has(n))return;if(visiting.has(n))throw Error("cycle");visiting.add(n);for(const x of G.accepted_imports[n]||[])visit(x);visiting.delete(n);reached.add(n);}
 for(const x of spec.source_imports)visit(x);
 record("minimal reachable36 provider closure",reached.size===36&&G.topological_order.every(x=>reached.has(x)));
 record("current231 excluded from providers",!reached.has(target)&&!M.objects.some(x=>x.module===target));
 const P=J("PARENT_CUSTODY_BINDINGS.json"),A=J("accepted228/ROOT_COMPONENT_ADMISSION.json"),TR=J("accepted228/OBJECT_TRANSPORT.json");
 record("actual228 admission status",A.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&A.native.run_id===52529729731);
 record("actual228 original object exact",same(A.actual_generated_object,TR.original_object)&&same(P.decoded_object,TR.original_object));
 record("actual228 original ten parts whole",P.part_readback_count===10&&P.part_hashes_verified===true&&TR.parts.length===10);
 record("raw original228 success receipt preserved",fp(F["accepted228/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="e39a14a25507cbeff6f99b6db519852d1269f02d");
 record("raw original228 failure receipt preserved",fp(F["failure/original228/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="db195be716a7077d7724ebb3168f9b4d5cd1f7fd");
 record("raw original228 failure log preserved",fp(F["failure/original228/compile.log"]).git_blob_sha1==="2622b4282d4268621cca8f52cf0b59e854f0bd2d");
 record("source231 peer main exact",fp(F["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="57b33afec63b5733e598f218faf16e9f8199469d");
 record("source231 peer public authority exact",spec.source_origin_commit==="dd55cda85b12f96a9e74d5ef64c0acce36d0b64b"&&spec.source_review_blob==="57b33afec63b5733e598f218faf16e9f8199469d");
 const BT=J("reference/baseline228r1/ACTIVATION.TEMPLATE.json");
 record("entire previous32 event history exact",same(T.prior_accounting.historical_evidence.slice(0,BT.prior_accounting.historical_evidence.length),BT.prior_accounting.historical_evidence));
 record("actual228 charge present once as new event",T.prior_accounting.historical_evidence.length===BT.prior_accounting.historical_evidence.length+1&&T.prior_accounting.historical_evidence.at(-1).actual_added_seconds==="92.621486415");
 record("current Root observation retained",I.accounting.known_lower_bound_seconds==="5779.5967993129926"&&T.latest_root_accounting_observation.known_lower_bound_seconds==="5779.5967993129926");
 record("fresh current authority all null",Object.values(I.authority).every(x=>x===null)&&[T.activation_id,T.approved_preparation_commit,T.approved_task_id,T.task,T.current_control_review_pin,T.prior_accounting.all_column50_known_lower_bound_seconds].every(x=>x===null));
 record("permanent exact total unknown",T.prior_accounting.prior_consumed_seconds===null&&T.prior_accounting.all_column50_seconds===null&&T.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&T.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
 record("template disabled",T.enabled===false&&T.maximum_new_targets===1&&T.provider_restoration.accepted_modules===36);
 record("template exact runner workflow custody closure pins",T.approved_runner_sha256===fp(r).sha256&&T.approved_workflow_sha256===fp(w).sha256&&T.physical_custody_sha256===fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256&&same(T.closed_manifest_pin,[fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 record("six-hundred limits preserved",r.includes('"cpu_seconds": 600')&&r.includes('"wall_seconds": 600')&&r.includes('RUNNER_BUDGET_NS = 750 * 10**9')&&r.includes('FINAL_RESERVE_NS = 30 * 10**9'));
 record("14/13-minute outer limits",w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 record("no workflow permissions",w.includes("permissions: {}"));
 record("mandatory complete artifact unchanged",w.includes("if: always()")&&w.includes("if-no-files-found: error")&&w.includes("compression-level: 0"));
 record("workflow exact root and runner pins",w.split(I.proposed_root).length-1===2&&w.split(fp(r).sha256).length-1===2);
 record("workflow exact identity bytes pin",w.includes("len(custody)=="+fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).bytes)&&w.includes(fp(F["ACCEPTED_OBJECT_IDENTITIES_52.json"]).sha256));
 record("operative workflow path",w.includes('fetch("'+I.proposed_workflow+'"'));
 record("no actual activation body",!Object.hasOwn(F,"ACTIVATION.json"));
 record("preserved observer failure",J("AUTHOR_OBSERVER_HISTORY.json").some(x=>x.status==="FAILED_DATA_SELECTOR"&&x.resolution_pass===true&&x.candidate_changed===false));
 return {schema:"p196-sole231-author-current-control-comparisons-v1",status:checks.every(x=>x.pass)?"PASS_AUTHOR_DATA_ONLY":"FAIL_AUTHOR_DATA",comparisons:checks.length,failed:checks.filter(x=>!x.pass),checks,native:0,controller:0,helper:0,source_suite:0,old_suite:0,provider_replay:0,executor_probe:0,ref_mutation:0};
}
return {verifySole231Controls};