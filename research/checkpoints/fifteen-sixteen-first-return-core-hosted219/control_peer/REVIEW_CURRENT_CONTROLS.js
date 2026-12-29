function reviewSole219Current(f,d,c,H) {
 const rows=[], note=(id,ok,evidence)=>rows.push({id,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(a,b)=>canon(a)===canon(b), get=p=>JSON.parse(f[p]), fp=s=>H.fingerprint(s);
 function bound(s,p){const a=fp(s);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);}
 const manifestRows=Object.entries(c.manifest).map(([path,pin])=>({path,...pin}));
 const r=f["HOSTED_RUNNER.py"],w=f["HOSTED_WORKFLOW.yml.txt"],br=f["reference/baseline217/HOSTED_RUNNER.py"],bw=f["reference/baseline217/HOSTED_WORKFLOW.yml.txt"];
 const rawDelta=get("EXACT_CONTROLLER_DELTA.json");
 const names={"SOURCE_IMPORT_CLOSURE.json":"closure_graph","CLOSED_ACCEPTED_OBJECT_MANIFEST.json":"closed_manifest","ACTIVATION.TEMPLATE.json":"activation_template","INPUT_BINDINGS.json":"input_bindings","PRESERVED_HISTORY.json":"history"};
 const adapt=gs=>gs.map(g=>({id:g.label,before:g.before,after:g.after,occurrences:g.count}));
 const delta={runner_groups:adapt(rawDelta.runner.groups),workflow_groups:adapt(rawDelta.workflow.groups),baseline:{runner:rawDelta.runner.before,workflow:rawDelta.workflow.before,current_control_review:d.baseline.genuine_current_Root_control_review,actual_admission:d.baseline.actual_admission},current:{runner:rawDelta.runner.after,workflow:rawDelta.workflow.after},metadata:Object.fromEntries(Object.entries(rawDelta.metadata).map(([name,m])=>[names[name],{baseline_path:m.before_path,current_path:m.after_path,before:m.before,after:m.after,operations:m.operations}]))};
 const input=get("INPUT_BINDINGS.json"),tmpl=get("ACTIVATION.TEMPLATE.json"),hist=get("PRESERVED_HISTORY.json"),graph=get("SOURCE_IMPORT_CLOSURE.json"),manifest=get("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),ids=get("ACCEPTED_OBJECT_IDENTITIES_49.json");
 note("candidate complete fifty-two-body map",Object.keys(f).length===52&&d.file_count===52&&c.file_count===52&&manifestRows.length===52);
 for(const [path,pin] of Object.entries(d.operative))note("descriptor operative "+path,bound(f[path],pin));
 note("carrier complete inventory",eq(Object.keys(f).sort(),manifestRows.map(x=>x.path).sort()));
 for(const pin of manifestRows) note("whole body "+pin.path,typeof f[pin.path]==="string"&&bound(f[pin.path],pin)&&f[pin.path]===c.files[pin.path]);
 note("genuine disabled descriptor",d.status==="DISABLED_PENDING_INDEPENDENT_CURRENT_CONTROL_REVIEW_AND_FRESH_ROOT_AUTHORITY"&&d.author==="/root/audit_existing"&&d.authority.activation===false&&d.authority.grant===null);
 const groupCounts=[["runner_groups",5],["workflow_groups",5]];
 for(const [k,n] of groupCounts) note(k+" count",delta[k].length===n);
 function changes(old,now,groups,label){
  let cur=old;
  for(const g of groups){const n=cur.split(g.before).length-1;note(label+" forward "+g.id,n===g.occurrences&&g.before!==g.after);cur=cur.split(g.before).join(g.after);}
  note(label+" complete forward",cur===now);
  cur=now;
  for(const g of [...groups].reverse()){const n=cur.split(g.after).length-1;note(label+" inverse "+g.id,n===g.occurrences);cur=cur.split(g.after).join(g.before);}
  note(label+" complete inverse",cur===old);
 }
 changes(br,r,delta.runner_groups,"runner");
 changes(bw,w,delta.workflow_groups,"workflow");
 note("baseline runner binding",bound(br,delta.baseline.runner));
 note("baseline workflow binding",bound(bw,delta.baseline.workflow));
 note("current runner binding",bound(r,delta.current.runner)&&bound(r,input.pins.runner));
 note("current workflow binding",bound(w,delta.current.workflow)&&bound(w,input.pins.workflow));
 const opcounts={closure_graph:4,closed_manifest:3,activation_template:27,input_bindings:89,history:10};
 function ptr(root,p){const a=p.split("/").slice(1).map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let o=root;for(const k of a.slice(0,-1))o=o[k];return [o,a.at(-1)];}
 function patch(start,ops,inverse,label){
  const x=clone(start),seq=inverse?[...ops].reverse():ops;
  for(let i=0;i<seq.length;i++){
   const op=seq[i],[o,k]=ptr(x,op.path),has=Object.hasOwn(o,k);
   const action=inverse?({add:"remove",remove:"add",replace:"replace"}[op.op]):op.op;
   const before=inverse?op.after:op.before,after=inverse?op.before:op.after;
   note(label+" "+(inverse?"inverse":"forward")+" operation "+i,action==="add"?!has:has&&eq(o[k],before),{path:op.path,action});
   if(Array.isArray(o)){if(action==="remove")o.splice(Number(k),1);else if(action==="add")o.splice(Number(k),0,clone(after));else o[k]=clone(after);}else if(action==="remove")delete o[k];else o[k]=clone(after);
  }
  return x;
 }
 function ordered(x,template){if(x===null||typeof x!=="object")return x;if(Array.isArray(x))return x.map((v,i)=>ordered(v,template[i]));const z={};for(const k of Object.keys(template))z[k]=ordered(x[k],template[k]);return z;}
 for(const [name,m] of Object.entries(delta.metadata)){
  const old=get(m.baseline_path),now=get(m.current_path);
  note(name+" exact expected operation count",m.operations.length===opcounts[name]);
  note(name+" preimage binding",bound(f[m.baseline_path],m.before));
  note(name+" current binding",bound(f[m.current_path],m.after));
  const fw=patch(old,m.operations,false,name),iv=patch(now,m.operations,true,name);
  note(name+" complete JSON forward",eq(fw,now));
  note(name+" complete JSON inverse",eq(iv,old));
  note(name+" entire formatted forward",(JSON.stringify(ordered(fw,now),null,2)+"\n")===f[m.current_path]);
  note(name+" entire formatted inverse",(JSON.stringify(ordered(iv,old),null,2)+"\n")===f[m.baseline_path]);
 }
 const sole="OneEightLow111FifteenSixteenFirstReturn";
 const spec=JSON.parse(r.match(/TARGETS = (\[[\s\S]*?\])\nSTANDARD_PINS/)[1]);
 note("one target specification equals input",spec.length===1&&eq(spec,input.ordered_targets)&&spec[0].module===sole);
 const t=spec[0],s=f["source/"+sole+".lean.txt"],a=f["source/"+sole+"Audit.lean.txt"];
 function imports(s){return [...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);}
 function queries(s){const ns=[...s.matchAll(/^namespace\s+([A-Za-z0-9_.]+)\s*$/gm)][0][1];return [...s.matchAll(/^#(check|print axioms)\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>[x[1]==="check"?"check":"axioms",x[2].includes(".")?x[2]:ns+"."+x[2]]);}
 function cmds(s){return s.split("\n").filter(x=>/^#(?:check|print axioms)\s/.test(x));}
 note("unchanged complete source",fp(s).git_blob_sha1==="853b342933c232dc9fb41b2ab3b5ce4c1a53da1a"&&eq([fp(s).bytes,fp(s).sha256],t.source_pin)&&fp(s).git_blob_sha1===t.source_git_sha1);
 note("unchanged complete literal audit",fp(a).git_blob_sha1==="df4258ce0150cfcf152d7190f2c5f72aecc8633d"&&eq([fp(a).bytes,fp(a).sha256],t.audit_pin)&&fp(a).git_blob_sha1===t.audit_git_sha1);
 note("source imports exact",eq(imports(s),t.source_imports)&&eq(t.source_imports,graph.direct_imports));
 note("audit import exact",eq(imports(a),[sole])&&eq(imports(a),t.audit_imports));
 note("all source query commands",eq(cmds(s),t.source_commands)&&eq(queries(s),t.source_queries)&&t.source_commands.length===2);
 note("all audit query commands",eq(cmds(a),t.audit_commands)&&eq(queries(a),t.audit_queries)&&t.audit_commands.length===2);
 note("one complete literal declaration",t.literal_declarations===1&&[...a.matchAll(/^theorem literal_/gm)].length===1);
 note("generic-only target order",eq(tmpl.target_order,[sole])&&eq(manifest.target_order,[sole])&&tmpl.maximum_new_targets===1);
 const srcPeer=get("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"),basePeer=get("reference/baseline217/ROOT_CURRENT_CONTROL_REVIEW.json"),baseAdmission=get("reference/baseline217/ROOT_COMPONENT_ADMISSION.json");
 note("genuine Audit source peer bound",fp(f["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]).git_blob_sha1==="352f103c7bc4d7e1736d67d957e64c937e23f6fc"&&srcPeer.reviewer==="/root/audit_existing"&&srcPeer.author==="/root/cap_continuation"&&srcPeer.status==="PASS_SOURCE_ONLY_UNCOMPILED_NATIVE_REQUIRED");
 note("baseline genuine current control bound",bound(f["reference/baseline217/ROOT_CURRENT_CONTROL_REVIEW.json"],delta.baseline.current_control_review)&&basePeer.reviewer==="/root"&&basePeer.status==="PASS_CURRENT_DISABLED_CONTROLS_FRESH_ROOT_ACTIVATION_REQUIRED");
 note("baseline actual admission bound",bound(f["reference/baseline217/ROOT_COMPONENT_ADMISSION.json"],delta.baseline.actual_admission)&&baseAdmission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&baseAdmission.module==="OneEightLow111FifteenFifteenSmallReturn");
 note("baseline actual three gates",baseAdmission.actual_gate_commands.length===3&&baseAdmission.actual_gate_commands.every(x=>x.returncode===0));
 note("source review is reused without source suite",t.source_review_blob==="352f103c7bc4d7e1736d67d957e64c937e23f6fc"&&t.source_review_commit==="7013abd498b587cfcdf72397e8074ff2928663c6"&&input.execution.source_proof_suite===0);
 const oldManifest=get("reference/baseline217/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldGraph=get("reference/baseline217/SOURCE_IMPORT_CLOSURE.json");
 note("entire forty-nine identity body unchanged",fp(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]).git_blob_sha1==="53ea0733217b4f14eb1891692942cdbbd6f160c0"&&fp(f["ACCEPTED_OBJECT_IDENTITIES_49.json"]).sha256===tmpl.physical_custody_sha256&&ids.objects.length===49);
 note("all provider rows byte-equivalent JSON",eq(manifest.objects,oldManifest.objects)&&manifest.objects.length===47);
 note("all accepted import edges unchanged",eq(manifest.accepted_imports,oldManifest.accepted_imports)&&eq(graph.accepted_imports,oldGraph.accepted_imports));
 note("exact original selected topological order",eq(graph.topological_order,oldGraph.topological_order)&&graph.topological_order.length===47);
 const selected=JSON.parse(r.match(/SELECTED_PROVIDERS = (\[[\s\S]*?\])\nTARGETS =/)[1]);
 note("runner selected list exact graph",eq(selected,graph.topological_order)&&new Set(selected).size===47);
 const idMap=Object.fromEntries(ids.objects.map(x=>[x.module,x])),mMap=Object.fromEntries(manifest.objects.map(x=>[x.module,x]));
 const top=Object.fromEntries(selected.map((x,i)=>[x,i]));
 const reached=new Set(),stack=new Set();let graphOK=true;
 function visit(n){if(n==="Std")return;if(stack.has(n)){graphOK=false;return;}if(reached.has(n))return;if(!Object.hasOwn(graph.accepted_imports,n)){graphOK=false;return;}stack.add(n);for(const q of graph.accepted_imports[n])visit(q);stack.delete(n);reached.add(n);}
 graph.direct_imports.forEach(visit);
 note("exact reachable union no cycle",graphOK&&eq([...reached].sort(),[...selected].sort()));
 for(const n of selected){
  const p=mMap[n],id=idMap[n],e=p.expected_object;
  note("provider original raw identity "+n,!!id&&["bytes","sha256","git_blob_sha1"].every(k=>e[k]===id[k])&&id.binding_match===true&&id.symlink===false);
  note("provider original carrier and admission "+n,eq(p,oldManifest.objects.find(x=>x.module===n))&&p.parts.length>0&&!!p.admission&&p.parts.every(x=>/^[a-f0-9]{40}$/.test(x.commit)&&/^[a-f0-9]{40}$/.test(x.git_blob_sha1)&&/^[a-f0-9]{64}$/.test(x.sha256)));
  note("provider topological imports "+n,graph.accepted_imports[n].every(x=>x==="Std"||top[x]<top[n]));
 }
 note("ninety-five exact carrier parts",manifest.objects.reduce((z,x)=>z+x.parts.length,0)===95);
 note("provider object bytes sum",manifest.objects.reduce((z,x)=>z+x.expected_object.bytes,0)===graph.total_object_bytes);
 note("closed manifest no gaps activation false",manifest.complete===true&&manifest.unresolved.length===0&&manifest.activation_enabled===false);
 note("new target absent from providers",!selected.includes(sole)&&!selected.includes("OneEightLow111FifteenFifteenSmallReturn"));
 const counts=get("COUNT_JOIN_EVIDENCE.json");
 note("six count records",counts.counts.length===6);
 for(const x of counts.counts)note("live count "+x.label,x.expected===(x.label==="recorded"?49:47)&&x.actual===x.expected&&r.includes(x.exact_current_span));
 note("count metadata",counts.metadata.recorded===49&&counts.metadata.selected===47&&counts.metadata.carrier_rows===47&&counts.metadata.carrier_parts===95&&counts.metadata.original_provider_bytes===90977656);
 note("count evidence current runner",bound(r,counts.source));
 const baset=get("reference/baseline217/ACTIVATION.TEMPLATE.json"),basei=get("reference/baseline217/INPUT_BINDINGS.json");
 const limits={memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1};
 note("unchanged complete resource envelope",eq(tmpl.limits,limits)&&eq(tmpl.limits,baset.limits)&&eq(input.resources,limits)&&eq(input.resources,basei.resources));
 note("unchanged runtime map and pins",eq(input.runtime,basei.runtime)&&input.runtime.standard_objects===1471&&input.runtime.native_runtime_records===5&&fp(f["STANDARD_LIBRARY_PINS.json"]).sha256===tmpl.standard_pins_sha256);
 note("whole runner budget and cleanup reserve",input.runner_budget_seconds===750&&input.final_reserve_seconds===30&&input.job_minutes===14&&r.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&r.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 note("provider restoration no native",tmpl.provider_restoration.provider_compile_count===0&&tmpl.provider_restoration.provider_replay_count===0&&tmpl.provider_restoration.accepted_modules===47&&graph.provider_compile_replay===0);
 note("disabled authority",tmpl.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(k=>tmpl[k]===null)&&Object.values(input.authority).every(x=>x===null));
 note("no asserted fresh accounting",tmpl.prior_accounting.prior_consumed_seconds===null&&tmpl.prior_accounting.all_column50_seconds===null&&tmpl.prior_accounting.all_column50_known_lower_bound_seconds===null&&tmpl.latest_root_accounting_observation.fresh_activation_known_lower_bound_seconds===null);
 note("all execution counts zero",Object.values(input.execution).every(x=>x===0));
 note("helper exact admitted source authority",fp(f["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&fp(f["reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json"]).git_blob_sha1==="3950d6e2c5d6e283339845d57682da3aa82a0a9b");
 note("failure hook unchanged",fp(f["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7");
 function pyblock(text,name,indent){const lines=text.split("\n"),start=lines.findIndex(x=>x.startsWith(" ".repeat(indent)+"def "+name+"("));if(start<0)return null;let end=start+1;while(end<lines.length){const x=lines[end];if(x.trim()&&!x.startsWith(" ".repeat(indent+1))&&!x.trimStart().startsWith("#"))break;end++;}return lines.slice(start,end).join("\n");}
 const normalized=r.split("FIFTEEN_SIXTEEN_FIRST_RETURN_CORE").join("FIFTEEN_FIFTEEN_SMALL_RETURN_CORE");
 for(const [name,ind] of [["validate_closed_manifest",0],["parse_queries",0],["stage",4],["restore_providers",4],["native_environment",4],["execute",4],["finalize",4],["validate_activation",0],["emit_leaf_failure_excerpt",0],["emit_public_admitted_evidence",0],["main",0]]){
  const old=pyblock(br,name,ind),now=pyblock(normalized,name,ind);
  note("entire inherited executable "+name,old!==null&&now!==null&&old===now,{bytes:old?fp(old).bytes:null});
 }
 note("ordered parser rejects diagnostics and unknown axioms",r.includes('require(observed == expected')&&r.includes('"Unapproved axiom in actual output"')&&r.includes('"Unexpected Lean diagnostic in successful query stage"')&&r.includes('"propext", "Classical.choice", "Quot.sound"'));
 note("strict Lean flags retained",["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"].every(x=>r.includes(x)));
 const oldHistory=get("reference/baseline217/PRESERVED_HISTORY.json"),latest=hist.latest_observation,snapshot=hist.events.at(-1);
 note("all prior raw history retained in exact order",eq(hist.events.slice(0,-1),oldHistory.events)&&hist.raw_native_receipts_reserialized===false&&hist.events.length===oldHistory.events.length+1);
 note("current observed snapshot historical only",snapshot.kind==="ROOT_CURRENT_219_ACCOUNTING_SNAPSHOT"&&snapshot.known_lower_bound_seconds==="4964.8650550499926"&&snapshot.exact_total_seconds===null&&snapshot.old70705==="INTERRUPTED_UNKNOWN"&&snapshot.unknown_remainder==="UNQUANTIFIED"&&snapshot.fresh_activation_known_lower_bound_seconds===null&&snapshot.zero_unknown_claim===false);
 note("old unknown remainder never discarded",latest.exact_total_seconds===null&&latest.old70705==="INTERRUPTED_UNKNOWN"&&latest.unknown_remainder==="UNQUANTIFIED"&&latest.fresh_activation_known_lower_bound_seconds===null&&latest.known_lower_bound_seconds==="4964.8650550499926");
 note("recent closed scopes already counted",eq(snapshot.already_counted_closed_scopes,["215_FAILED","215_SUCCESS","203","217","216"]));
 note("actual217 charge bound to complete admission",snapshot.actual217.seconds==="57.744363526"&&bound(f["reference/baseline217/ROOT_COMPONENT_ADMISSION.json"],snapshot.actual217.admission));
 note("actual215 success observed without fake reread",snapshot.actual215_success.seconds==="33.720479740"&&snapshot.actual215_success.commit==="0dafe0d80aaeac862fca01e5c638909ea1832df7");
 note("actual216 charge and prefix qualification",snapshot.actual216.seconds==="42.058232932"&&snapshot.actual216.full_commit_not_inferred===true&&snapshot.actual216.reported_admission_commit_prefix==="e73a49fb");
 const failed=hist.events.filter(x=>x.kind==="actual215_precompile_restore_count_failure_cost_recovered_Root_report");
 note("original215 failed charge retained once",failed.length===1&&failed[0].actual_added_seconds==="29.791244346"&&failed[0].already_counted_once===true&&hist.original215_count_failure_retained===true);
 note("complete original failed215 receipt opaque and exact",fp(f["history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json"]).git_blob_sha1==="295dd8629d38805ca042cd983100f228430e11f3"&&fp(f["history/actual215/ORIGINAL_FAILED_CONTROL_RECEIPT.json"]).bytes===202691);
 note("current accounting pending activation",input.accounting.fresh_activation_known_lower_bound===null&&input.accounting.exact_total===null&&input.accounting.unknown_remainder==="UNQUANTIFIED"&&input.accounting.latest_observed_known_lower_bound==="4964.8650550499926");
 note("original153 unchanged",hist.original153_unchanged===true&&input.accounting.original153_unchanged===true);
 const fails=rows.filter(x=>!x.pass);
 return {schema:"p196-cap-independent-sole219-current-data-checks-v1",status:fails.length?"REVIEWER_CHECK_FINDINGS":"PASS_CURRENT_DATA",passed:rows.length-fails.length,failed:fails.length,rows,failures:fails,native_runs:0,controller_runs:0,helper_runs:0,old_suites:0,source_proof_suites:0,candidate_changes:0};
}
return reviewSole219Current;
