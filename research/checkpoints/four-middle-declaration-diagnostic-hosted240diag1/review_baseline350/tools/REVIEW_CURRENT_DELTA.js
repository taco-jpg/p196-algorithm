function independentlyReview240diag1(F,C,I,actual,H){
 const rows=[]; const ck=(name,pass,detail)=>rows.push({name,pass:!!pass,...(!pass&&detail!==undefined?{detail}: {})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=t=>H.fingerprint(t), count=(s,x)=>x?s.split(x).length-1:0;
 const P=JSON.parse(F["INPUT_BINDINGS.json"]), D=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]), MD=JSON.parse(F["EXACT_METADATA_DELTA.json"]), A=JSON.parse(F["ACTIVATION.TEMPLATE.json"]), S=JSON.parse(F["PREPARATION_SCOPE.json"]), Q=JSON.parse(F["QUERY_INVENTORY.json"]), SA=JSON.parse(F["CURRENT_SOURCE_AUTHORITY.json"]), BA=JSON.parse(F["BASELINE_ACTUAL_CONTROL_BINDINGS.json"]), AC=JSON.parse(F["CURRENT_PREPARATION_ACCOUNTING.json"]), M=JSON.parse(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]), G=JSON.parse(F["SOURCE_IMPORT_CLOSURE.json"]);
 const r=F["HOSTED_RUNNER.py"],w=F["HOSTED_WORKFLOW.yml.txt"], oldr=C[BA.runner.git_blob_sha1].text,oldw=C[BA.workflow.git_blob_sha1].text, atPath=new Map(I.members.map(x=>[x.path,x]));
 const eqpin=(a,b)=>["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 ck("actual failed-head runner exact",actual.runner.text===oldr);
 ck("actual failed-head workflow exact",actual.workflow.text===oldw);
 ck("exact current runner pin",eqpin(pin(r),D.current.runner));
 ck("exact current workflow pin",eqpin(pin(w),D.current.workflow));
 function replaceAllExact(text,from,to,n){if(count(text,from)!==n)throw Error("occurrence mismatch");return text.split(from).join(to);}
 for(const [name,groups,before,after,n] of [["runner",D.runner_groups,oldr,r,23],["workflow",D.workflow_groups,oldw,w,9]]){
  ck(name+" exact group count",groups.length===n);
  let forward=before,inverse=after;
  for(const [i,g]of groups.entries()){let ok=true;try{forward=replaceAllExact(forward,g.before,g.after,g.occurrences);}catch(e){ok=false;}ck(name+" forward span "+i+" "+g.name,ok);}
  ck(name+" whole forward exact",forward===after);
  for(const [i,g]of [...groups].reverse().entries()){let ok=true;try{inverse=replaceAllExact(inverse,g.after,g.before,g.occurrences);}catch(e){ok=false;}ck(name+" inverse span "+(groups.length-1-i),ok);}
  ck(name+" whole inverse exact",inverse===before);
 }
 function patch(raw,g,reverse){
  let root=JSON.parse(raw);
  function locate(path){if(!path.length)return [null,null];let obj=root;for(const k of path.slice(0,-1))obj=obj[k];return[obj,path.at(-1)];}
  for(const op of reverse?[...g.operations].reverse():g.operations){
   const kind=reverse?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op;
   const expect=reverse?op.after:op.before,value=reverse?op.before:op.after;
   const [obj,key]=locate(op.path),observed=obj===null?root:obj[key];
   if(kind!=="add"&&!same(observed,expect))throw Error("wrong operation preimage "+JSON.stringify(op.path));
   if(obj===null){if(kind!=="replace")throw Error("unsupported root operation");root=value;}
   else if(kind==="remove"){if(Array.isArray(obj))obj.splice(Number(key),1);else delete obj[key];}
   else if(kind==="add"){if(Array.isArray(obj))obj.splice(Number(key),0,value);else obj[key]=value;}
   else obj[key]=value;
  }
  for(const order of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){
   const[obj,key]=locate(order.path),v=obj===null?root:obj[key],keys=reverse?order.before:order.after;
   if(Object.keys(v).length!==keys.length||keys.some(k=>!Object.prototype.hasOwnProperty.call(v,k)))throw Error("key-set differs");
   const n={};for(const k of keys)n[k]=v[k];if(obj===null)root=n;else obj[key]=n;
  }
  return JSON.stringify(root,null,g.indent_spaces)+(g.trailing_LF?"\n":"");
 }
 ck("metadata10 groups /698 operations /21 key orders",MD.groups.length===10&&MD.groups.reduce((n,g)=>n+g.operations.length,0)===698&&MD.groups.reduce((n,g)=>n+g.object_key_orders.length,0)===21);
 for(const g of MD.groups){
  const old=C[g.before.git_blob_sha1]?.text,now=F[g.path];
  ck("metadata before whole pin "+g.path,typeof old==="string"&&eqpin(pin(old),g.before));
  ck("metadata current whole pin "+g.path,typeof now==="string"&&eqpin(pin(now),g.after));
  let forward=false,inverse=false,detail=null;try{forward=patch(old,g,false)===now;inverse=patch(now,g,true)===old;}catch(e){detail=String(e);}
  ck("metadata whole forward "+g.path,forward,detail);ck("metadata whole inverse "+g.path,inverse,detail);
 }
 ck("573 unique indexed paths",I.members.length===573&&atPath.size===573);
 for(const [path,t]of Object.entries(F))ck("current carrier whole member "+path,eqpin(pin(t),atPath.get(path)||{}));
 for(const [key,p]of Object.entries(P.pins)){
  const row=atPath.get(P.pin_paths[key]),body=C[p.git_blob_sha1]?.text;
  ck("input path join "+key,!!row&&eqpin(row,p));
  ck("input complete whole text "+key,typeof body==="string"&&eqpin(pin(body),p));
 }
 const bi=JSON.parse(C["63f8fcec285315d20990c99ffcd84bc79631d45c"].text),mi=JSON.parse(C["304ef687c8830fb8e5efd5a92aa424f7137a70d6"].text);
 ck("all496 original control origins retained",bi.members.length===496&&bi.members.every(x=>[x.path,"history/actual240/"+x.path].some(p=>eqpin(atPath.get(p)||{},x))));
 ck("all29 marker-preparation origins retained",mi.members.length===29&&mi.members.every(x=>eqpin(atPath.get("reference/marker_source/"+x.path)||{},x)));
 function pyJson(text){return JSON.parse(text.replace(/("(?:[^"\\]|\\.)*")|\b(True|False|None)\b/g,(m,s,k)=>s||({True:"true",False:"false",None:"null"}[k])));}
 const targets=pyJson(r.match(/^TARGETS = (.+)$/m)[1]), selected=JSON.parse(r.match(/^SELECTED_PROVIDERS = (.+)$/m)[1]);
 ck("TARGETS exact current ordered metadata",same(targets,P.ordered_targets));
 ck("one fixed target",targets.length===1&&targets[0].module==="OneEightLow111FourMiddleSuccessor");
 const target=targets[0],marked=C[target.source_git_sha1].text,original=C[target.original_source_git_sha1].text,audit=C[target.audit_git_sha1].text;
 ck("marked source whole pin",eqpin(pin(marked),SA.instrumented_source));
 ck("original source whole pin",eqpin(pin(original),SA.original_source));
 ck("full audit exact original bytes",pin(audit).git_blob_sha1===BA.actual_full_audit.git_blob_sha1);
 ck("source-only exact import",same([...marked.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/mg)].map(x=>x[1]),target.source_imports));
 ck("audit exact import",same([...audit.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/mg)].map(x=>x[1]),target.audit_imports));
 const cmds=t=>t.split("\n").filter(l=>l.trimStart().startsWith("#"));
 ck("source exact marker/query command stream",same(cmds(marked),target.source_commands));
 ck("audit exact command stream",same(cmds(audit),target.audit_commands));
 ck("four original source commands preserved",same(cmds(original),cmds(marked).filter(x=>!x.startsWith("#eval ")))&&cmds(original).length===4);
 ck("two full literal declarations retained",((audit.match(/^theorem literal_/mg)||[]).length===2)&&target.literal_declarations===2);
 const ins=JSON.parse(C["9879fd288177597b61d3f55da2f85f949a22afe3"].text),map=JSON.parse(C["3cd652348697f4467b867c3cb9a0832121cdcbf2"].text),expected=C["cff42b061591007d3db8d0663f512f86ea779079"].text;
 ck("41 ordered exact marker records",ins.events.length===41&&ins.events.every((x,i)=>x.sequence===i&&x.record.sequence===i));
 let stripped=marked;
 for(const ev of ins.events){
  ck("single fixed flushed marker "+ev.sequence,count(stripped,ev.inserted_text)===1&&ev.inserted_text.includes('IO.FS.withFile "P196_FOUR_MIDDLE_240_DECLARATION_PROGRESS.jsonl" IO.FS.Mode.append')&&ev.inserted_text.includes("  handle.flush\n")&&ev.inserted_text.includes("  handle.putStrLn "+JSON.stringify(JSON.stringify(ev.record))+"\n"));
  stripped=stripped.replace(ev.inserted_text,"");
 }
 ck("marker full inverse exactly restores original",stripped===original);
 let forward=original;
 for(const ev of [...ins.events].reverse())forward=forward.slice(0,ev.original_utf16_offset)+ev.inserted_text+forward.slice(ev.original_utf16_offset);
 ck("marker full insertion forward exact",forward===marked);
 ck("expected stream exact41 actual source payloads",expected===ins.events.map(x=>JSON.stringify(x.record)+"\n").join("")&&pin(expected).bytes===3347);
 ck("19 declaration-span inventory",map.declarations.length===19);
 for(const decl of map.declarations){
  const span=original.slice(decl.original_utf16_start,decl.original_utf16_end),before=ins.events[decl.before_sequence],after=ins.events[decl.after_sequence];
  ck("declaration marker boundary "+decl.name,eqpin(pin(span),decl.whole_original_declaration_span)&&before.declaration===decl.name&&after.declaration===decl.name&&before.phase==="BEFORE_DECLARATION"&&after.phase==="AFTER_DECLARATION"&&before.original_utf16_offset===decl.original_utf16_start&&after.original_utf16_offset===decl.original_utf16_end);
 }
 const ident=JSON.parse(C["22d8cad491b35ace1f6bb29c0957dc94b5fc93aa"].text);
 const baseManifest=JSON.parse(C[MD.groups.find(g=>g.path==="CLOSED_ACCEPTED_OBJECT_MANIFEST.json").before.git_blob_sha1].text);
 const baseGraph=JSON.parse(C[MD.groups.find(g=>g.path==="SOURCE_IMPORT_CLOSURE.json").before.git_blob_sha1].text);
 ck("all36 carrier rows unchanged",same(M.objects,baseManifest.objects)&&M.objects.length===36);
 ck("all36 provider import rows unchanged",same(M.accepted_imports,baseManifest.accepted_imports)&&Object.keys(M.accepted_imports).length===36);
 ck("original52 identities unchanged",ident.objects.length===52&&pin(C["22d8cad491b35ace1f6bb29c0957dc94b5fc93aa"].text).sha256===A.physical_custody_sha256);
 ck("selected36 exact order",same(selected,G.topological_order)&&same(selected,P.provider_selection.selected36)&&same(selected,M.objects.map(o=>o.module)));
 ck("72 encoded parts and81937768 bytes",M.objects.reduce((n,o)=>n+o.parts.length,0)===72&&M.objects.reduce((n,o)=>n+o.expected_object.bytes,0)===81937768);
 ck("six count joins52/36",same(P.count_joins,{historical:52,selected:36,carriers:36,restored:36,finalized:36,authority:36}));
 ck("manifest complete no unresolved and disabled",M.complete===true&&M.unresolved.length===0&&M.activation_enabled===false);
 const seen=new Set();function visit(n){if(n==="Std"||seen.has(n))return;seen.add(n);for(const x of M.accepted_imports[n]||[])visit(x);}for(const n of target.source_imports)visit(n);
 ck("minimal closure exact36 reachable provider nodes",seen.size===36&&selected.every(x=>seen.has(x))&&!seen.has(target.module));
 for(const o of M.objects){const id=ident.objects.find(x=>x.module===o.module);ck("accepted provider identity "+o.module,!!id&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===o.expected_object[k]));}
 ck("original immutable source/query parser unchanged",r.slice(r.indexOf("def parse_queries("),r.indexOf("class Run:"))===oldr.slice(oldr.indexOf("def parse_queries("),oldr.indexOf("class Run:")));
 ck("provider validation unchanged",r.slice(r.indexOf("def validate_closed_manifest("),r.indexOf("def parse_queries("))===oldr.slice(oldr.indexOf("def validate_closed_manifest("),oldr.indexOf("def parse_queries(")));
 ck("provider restoration decoder unchanged",r.slice(r.indexOf("    def restore_providers("),r.indexOf("    def execute("))===oldr.slice(oldr.indexOf("    def restore_providers("),oldr.indexOf("    def execute(")));
 ck("approved failure hook and public helper unchanged",r.slice(r.indexOf("def emit_leaf_failure_excerpt("),r.indexOf("def main():"))===oldr.slice(oldr.indexOf("def emit_leaf_failure_excerpt("),oldr.indexOf("def main():")));
 const ex=r.slice(r.indexOf("    def execute("),r.indexOf("    def prepare_diagnostic_inputs("));
 ck("one diagnostic leaf call only",count(ex,'"leaf", "diagnostic_compile"')===1&&!ex.includes('"leaf", "compile"')&&!ex.includes('"leaf", "default_replay"')&&!ex.includes('"leaf", "full_literal_audit"')&&!ex.includes('"provider"'));
 ck("single-attempt cumulative budget enforcement",r.includes('self.report["diagnostic_compile_attempts"] == 0')&&r.includes('self.report["diagnostic_compile_attempts"] = 1')&&r.includes("DIAGNOSTIC_COMPILE_SECONDS = 120"));
 ck("fixed deadline includes lease and wrapper reserve",r.includes("deadline = min(deadline, self.diagnostic_deadline_ns,\n                                   self.diagnostic_lease_deadline_ns,\n                                   self.start_ns + RUNNER_BUDGET_NS - FINAL_RESERVE_NS)"));
 ck("effective CPU120 and 8GiB retained",r.includes("cpu_limit = DIAGNOSTIC_COMPILE_SECONDS if diagnostic else LIMITS[\"cpu_seconds\"]")&&r.includes("resource.setrlimit(resource.RLIMIT_CPU, (cpu_limit, cpu_limit))")&&P.resources.memory_bytes===8589934592);
 ck("wrapper750 reserve30 and outer14/13 unchanged",r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9")&&w.includes("timeout-minutes: 14")&&w.includes("timeout-minutes: 13"));
 ck("before-launch exact deadline guard",r.includes('"Diagnostic cumulative budget expired before process launch"'));
 ck("strict native flags retained",ex.includes('common = [str(lean), "-j1", "-s65536", "-DElab.async=false"]')&&ex.includes('strict = [*common, "-DwarningAsError=true", "-DautoImplicit=false"]'));
 const fin=r.slice(r.indexOf("    def finalize("),r.indexOf("def validate_activation("));
 ck("final unconditional zero admission",fin.includes('self.report["component_verified_prefix"] = []')&&fin.includes('self.report["accepted_modules"] = []')&&fin.includes('component["accepted"] = False')&&!fin.includes('component["accepted"] = True'));
 ck("generated objects quarantined",fin.includes('self.evidence / "diagnostic_objects" / module_path(module, ".olean")')&&fin.includes('record["quarantined_diagnostic_only"] = True')&&fin.includes('record["component_accepted"] = False')&&!fin.includes('self.evidence / "objects"'));
 ck("canonical admission permanently false",fin.includes('self.report["canonical_pool_admission"] = False'));
 ck("raw marker bytes preserved before prefix interpretation",r.indexOf('exact_write(destination, raw, before["permissions"])')<r.indexOf('prefix_ok = bool(expected) and expected.startswith(raw)'));
 ck("unexpected or partial marker never admission",r.includes('"UNEXPECTED_RAW_MARKER_BYTES"')&&r.includes('"trailing_partial_record_bytes"')&&r.includes('"last_complete_record": records[-1] if records else None'));
 ck("cancellation propagates through final evidence capture",fin.includes("except StoppedBySignal:\n                raise")&&fin.includes("except StoppedBySignal:\n            raise"));
 ck("mandatory whole evidence artifact on every workflow outcome",w.includes("if: always()")&&w.includes("if-no-files-found: error")&&w.includes("compression-level: 0"));
 ck("exact actor797 and fence2 task checked",r.includes('task["owner"] == "bowen" and task["agentNumber"] == 797')&&r.includes('task["taskId"] == DIAGNOSTIC_TASK_ID and task["fence"] == 2'));
 ck("exact diagnostic scope all zero-admission policy",same(A.diagnostic_scope,P.diagnostic_scope)&&same(A.diagnostic_scope,S.diagnostic_scope)&&A.diagnostic_scope.cumulative_compile_seconds===120&&A.diagnostic_scope.admitted_components===0);
 ck("disabled activation fresh values null",A.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task","prior_accounting"].every(k=>A[k]===null));
 ck("disabled authority null",P.authority.activation_enabled===false&&["current_independent_peer","actual_task","grant","operative_ledger"].every(k=>P.authority[k]===null));
 ck("runner/workflow pins exactly activation-bound",A.approved_runner_sha256===pin(r).sha256&&A.approved_workflow_sha256===pin(w).sha256&&count(w,pin(r).sha256)===2);
 ck("manifest fullpin activation-bound",same(A.closed_manifest_pin,[pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,pin(F["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
 ck("required root peer alias",JSON.parse(F["CURRENT_CONTROL_REVIEW.REQUIRED.json"]).operative_path===S.root+"/CURRENT_CONTROL_REVIEW.json"&&w.includes('("CURRENT_CONTROL_REVIEW.json","current_control_review_pin")'));
 const receipt=JSON.parse(C[BA.original_public_receipt.git_blob_sha1].text), intake=JSON.parse(C[BA.full_failure_intake.git_blob_sha1].text), cost=JSON.parse(C[BA.unique_cost.git_blob_sha1].text);
 const leaves=receipt.stages.filter(x=>x.role==="leaf");
 ck("actual original240 one failed source stage",leaves.length===1&&leaves[0].kind==="compile"&&leaves[0].returncode===-15&&receipt.accepted_modules.length===0);
 ck("actual empty log exact whole identity",pin(C[BA.original_zero_byte_log.git_blob_sha1].text).bytes===0&&leaves[0].log.bytes===0);
 ck("whole629.656233649 charge bound once",cost.whole_original_charge_seconds==="629.656233649"&&cost.counted_once===true&&intake.whole_original_charge_seconds===cost.whole_original_charge_seconds&&AC.original240.whole_seconds===cost.whole_original_charge_seconds);
 ck("leaf600.028005673 remains included not additional",cost.leaf_seconds_included_not_added==="600.028005673"&&AC.original240.leaf_seconds_included_not_added===cost.leaf_seconds_included_not_added);
 ck("unknown totals and70705 preserved",AC.prior_consumed_seconds===null&&AC.all_column50_seconds===null&&AC.old70705==="INTERRUPTED_UNKNOWN"&&AC.unknown_remainder==="UNQUANTIFIED");
 ck("current10015 observation and no invented diagnostic cost",AC.known_lower_bound_seconds==="10015.0597478219926"&&AC.diagnostic_actual_charge_seconds===null&&AC.operative_prior_accounting===null);
 return {schema:"p196-audit-independent240diag1-current-data-comparisons-v1",status:rows.every(x=>x.pass)?"PASS":"REVIEWER_CHECK_OR_CANDIDATE_FINDING",count:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),checks:rows,executions:{native:0,controller:0,helper:0,provider:0,old_suites:0,artifact_API:0,refs:0},qualification:"New pure DATA current-delta comparisons only; raw original receipts retained byte-exact, not reconstructed. No Python, Lean, controller, artifact, provider or historical suite executed."};
}
