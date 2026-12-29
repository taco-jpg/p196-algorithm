function review229CurrentControls(files,manifest,H,parsePython,truth){
 const checks=[],cache={};const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),fp=p=>cache[p]||(cache[p]=H.fingerprint(files[p]));
 const check=(name,fn)=>{try{checks.push({name,pass:!!fn()});}catch(e){checks.push({name,pass:false,error:String(e)});}};
 const pin=(p,b)=>{const x=fp(p);return x.bytes===b.bytes&&x.sha256===b.sha256&&x.git_blob_sha1===b.git_blob_sha1;};
 const j=p=>JSON.parse(files[p]),d=j("EXACT_CONTROLLER_DELTA.json");
 for(const row of manifest)check("complete member "+row.path,()=>typeof files[row.path]==="string"&&pin(row.path,row));
 check("103 complete distinct members",()=>manifest.length===103&&Object.keys(files).length===103&&new Set(manifest.map(x=>x.path)).size===103);
 function exactRewrite(raw,ops,reverse){let s=raw;for(const o of reverse?[...ops].reverse():ops){const from=reverse?o.after:o.before,to=reverse?o.before:o.after;if(typeof from!=="string"||from.length===0||s.split(from).length-1!==o.count)throw Error("Exact occurrence mismatch "+o.label);s=s.split(from).join(to);}return s;}
 for(const [kind,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const before="reference/baseline228r1/"+path,ops=d[kind+"_operations"];
  check(kind+" current and actual baseline pins",()=>pin(path,d.current[kind])&&pin(before,d.baseline[kind]));
  check(kind+" complete forward replacement",()=>exactRewrite(files[before],ops,false)===files[path]);
  check(kind+" complete inverse replacement",()=>exactRewrite(files[path],ops,true)===files[before]);
 }
 function at(root,path){let x=root;for(const k of path){if(!x||!Object.prototype.hasOwnProperty.call(x,k))throw Error("Missing path "+path.join("."));x=x[k];}return x;}
 function applyMeta(raw,m,reverse){
  let root=JSON.parse(raw);const ops=reverse?[...m.operations].reverse():m.operations;
  for(const o of ops){const path=o.path,par=at(root,path.slice(0,-1)),key=path.at(-1),kind=reverse?({add:"remove",remove:"add",replace:"replace",append:"truncate"}[o.kind]):o.kind,from=reverse?o.after:o.before,to=reverse?o.before:o.after;
   if(kind==="add"){if(Object.prototype.hasOwnProperty.call(par,key))throw Error("Existing add");par[key]=to;}
   else if(kind==="remove"){if(!Object.prototype.hasOwnProperty.call(par,key)||!same(par[key],from))throw Error("Remove preimage");delete par[key];}
   else if(kind==="replace"){if(!Object.prototype.hasOwnProperty.call(par,key)||!same(par[key],from))throw Error("Replace preimage");par[key]=to;}
   else if(kind==="append"){const a=at(root,path);if(!Array.isArray(a)||a.length!==o.before_length)throw Error("Append length");a.push(...o.after);if(a.length!==o.after_length)throw Error("Appended length");}
   else if(kind==="truncate"){const a=at(root,path);if(!Array.isArray(a)||a.length!==o.after_length||!same(a.slice(o.before_length),o.after))throw Error("Truncate preimage");a.length=o.before_length;}
   else throw Error("Unknown metadata operation");
  }
  for(const order of [...m.key_orders].sort((a,b)=>b.path.length-a.path.length)){const old=at(root,order.path),keys=reverse?order.before:order.after;
   if(keys.length!==Object.keys(old).length||keys.some(k=>!Object.prototype.hasOwnProperty.call(old,k)))throw Error("Key set");
   const obj={};for(const k of keys)obj[k]=old[k];if(order.path.length===0)root=obj;else at(root,order.path.slice(0,-1))[order.path.at(-1)]=obj;
  }return JSON.stringify(root,null,2)+"\n";
 }
 for(const m of d.metadata){
  check("metadata pins "+m.after_path,()=>pin(m.before_path,m.before)&&pin(m.after_path,m.after));
  check("metadata whole forward "+m.after_path,()=>applyMeta(files[m.before_path],m,false)===files[m.after_path]);
  check("metadata whole inverse "+m.after_path,()=>applyMeta(files[m.after_path],m,true)===files[m.before_path]);
 }
 check("complete documented README preimage",()=>files[d.documentation.before_path]===d.documentation.before&&files[d.documentation.path]===d.documentation.after);
 const run=files["HOSTED_RUNNER.py"],wf=files["HOSTED_WORKFLOW.yml.txt"],targets=j("TARGET_SPEC.json"),target=targets[0],inv=j("QUERY_INVENTORY.json");
 function assignment(name){const marker=name+" = ",start=run.indexOf(marker);if(start<0)throw Error("Missing assignment");let i=start+marker.length,quoted=false,escape=false,depth=0,end=i;for(;end<run.length;end++){const c=run[end];if(quoted){if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;continue;}if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(depth===0)return parsePython(run.slice(i,end+1));}}throw Error("Unclosed assignment");}
 const selected=assignment("SELECTED_PROVIDERS"),parsedTargets=assignment("TARGETS"),inp=j("INPUT_BINDINGS.json"),a=j("ACTIVATION.TEMPLATE.json");
 check("actual sole target exact structured inventory",()=>same(parsedTargets,targets)&&targets.length===1&&target.module==="OneEightLow111MatchedEightSecondSuccessor");
 check("no stale INPUT_BINDINGS target",()=>same(inp.ordered_targets,targets));
 check("unchanged independently reviewed source",()=>files["source/"+target.module+".lean.txt"]===truth.source);
 check("unchanged complete literal audit",()=>files["source/"+target.module+"Audit.lean.txt"]===truth.audit);
 check("unchanged genuine158/18 source authority",()=>files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]===truth.sourcePeer);
 for(const kind of ["source","audit"]){
  const p="source/"+target.module+(kind==="audit"?"Audit":"")+".lean.txt";
  const cmds=files[p].split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#check ")||x.startsWith("#print axioms "));
  check(kind+" actual four ordered command lines",()=>same(cmds,target[kind+"_commands"])&&cmds.length===4);
  check(kind+" four query inventory equal",()=>same(inv[kind+"_commands"],cmds)&&same(inv[kind+"_queries"],target[kind+"_queries"])&&target[kind+"_queries"].length===4);
  check(kind+" exact hash in target",()=>fp(p).bytes===target[kind+"_pin"][0]&&fp(p).sha256===target[kind+"_pin"][1]&&fp(p).git_blob_sha1===target[kind+"_git_sha1"]);
 }
 check("17 and18 full interfaces retain two literals",()=>same(inv.public_arities,[17,18])&&same(inv.full_literal_arities,[17,18])&&inv.full_literal_declarations===2&&target.literal_declarations===2);
 for(const [name,p]of Object.entries(inp.pin_paths||{}))check("current input pin "+name,()=>typeof files[p]==="string"&&pin(p,inp.pins[name]));
 const ids=j("ACCEPTED_OBJECT_IDENTITIES_52.json"),oldids=j("reference/baseline228r1/ACCEPTED_OBJECT_IDENTITIES_51.json"),cm=j("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldcm=j("reference/baseline228r1/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),g=j("SOURCE_IMPORT_CLOSURE.json"),oldg=j("reference/baseline228r1/SOURCE_IMPORT_CLOSURE.json");
 check("original51 identity rows unchanged",()=>ids.objects.length===52&&same(ids.objects.slice(0,51),oldids.objects));
 check("original35 carrier rows unchanged",()=>cm.objects.length===36&&same(cm.objects.slice(0,35),oldcm.objects));
 check("selected topological manifest equality",()=>same(selected,g.topological_order)&&same(selected,cm.objects.map(x=>x.module))&&selected.length===36&&new Set(selected).size===36);
 check("original35 import rows unchanged",()=>Object.entries(oldg.accepted_imports).every(([k,v])=>same(g.accepted_imports[k],v)));
 check("parent228 sole current import",()=>same(target.source_imports,["OneEightLow111SmallSurvivorSuccessor"])&&same(g.direct_imports,target.source_imports)&&same(g.accepted_imports.OneEightLow111SmallSurvivorSuccessor,["OneEightLow111FifteenSixReduction"]));
 const reachable=new Set();function visit(n){if(n==="Std")return;if(reachable.has(n))return;if(!g.accepted_imports[n])throw Error("Unclosed project import "+n);reachable.add(n);for(const dep of g.accepted_imports[n])visit(dep);}
 check("all and only selected project providers reachable",()=>{for(const n of g.direct_imports)visit(n);return reachable.size===36&&selected.every(x=>reachable.has(x));});
 check("strict topological import ordering",()=>selected.every((n,i)=>g.accepted_imports[n].every(dep=>dep==="Std"||selected.indexOf(dep)>=0&&selected.indexOf(dep)<i)));
 check("all36 original identity joins",()=>cm.objects.every(o=>{const id=ids.objects.find(x=>x.module===o.module);return id&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>id[k]===o.expected_object[k]);}));
 check("72 parts and81937768 raw bytes derived",()=>cm.objects.reduce((s,o)=>s+o.parts.length,0)===72&&cm.objects.reduce((s,o)=>s+o.expected_object.bytes,0)===81937768);
 const p=cm.objects.at(-1),tp=truth.parentCarrier;
 check("actual parent object identity exact",()=>p.module===tp.module&&["bytes","sha256","git_blob_sha1","permissions"].every(k=>p.expected_object[k]===tp.expected_object[k]));
 check("all ten actual parent part locators exact",()=>same(p.parts,tp.parts)&&p.parts.length===10);
 check("whole actual admitted parent receipt preserved",()=>files["accepted228/LEAN_VERIFICATION.redacted.json"]===truth.parentReceipt);
 check("whole actual parent admission preserved",()=>files["accepted228/ROOT_COMPONENT_ADMISSION.json"]===truth.parentAdmission);
 check("whole actual parent object transport preserved",()=>files["accepted228/OBJECT_TRANSPORT.json"]===truth.parentTransport);
 const six=j("COUNT_JOIN_EVIDENCE.json");for(const gate of six.gates)check("executable derived count "+gate.name,()=>run.split("\n")[gate.line-1]===gate.text&&gate.text.includes(gate.selector));
 check("fresh disabled actor fields",()=>a.enabled===false&&a.task===null&&a.activation_id===null&&a.approved_task_id===null&&a.current_control_review_pin===null&&a.prior_accounting.prior_consumed_seconds===null&&a.prior_accounting.all_column50_seconds===null&&a.prior_accounting.all_column50_known_lower_bound_seconds===null&&inp.authority.operative_ledger===null&&a.required_actual_actor.owner==="bowen"&&a.required_actual_actor.agentNumber===797&&a.required_actual_actor.fence===null);
 check("current runner/workflow/identity/closure activation pins",()=>a.approved_runner_sha256===fp("HOSTED_RUNNER.py").sha256&&a.approved_workflow_sha256===fp("HOSTED_WORKFLOW.yml.txt").sha256&&a.physical_custody_sha256===fp("ACCEPTED_OBJECT_IDENTITIES_52.json").sha256&&a.closed_manifest_pin[0]===fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").bytes&&a.closed_manifest_pin[1]===fp("CLOSED_ACCEPTED_OBJECT_MANIFEST.json").sha256);
 check("same one-target scope and zero provider replay",()=>same(a.target_order,[target.module])&&a.maximum_new_targets===1&&a.provider_restoration.accepted_modules===36&&a.provider_restoration.provider_compile_count===0&&a.provider_restoration.provider_replay_count===0);
 const ba=j("reference/baseline228r1/ACTIVATION.TEMPLATE.json");
 check("native resource and run budget exact baseline",()=>same(a.limits,ba.limits)&&a.runner_budget_seconds===ba.runner_budget_seconds);
 check("same actual executed baseline controls",()=>files["reference/baseline228r1/HOSTED_RUNNER.py"]===truth.baselineRunner&&files["reference/baseline228r1/HOSTED_WORKFLOW.yml.txt"]===truth.baselineWorkflow);
 check("unchanged public evidence helper",()=>files["PUBLIC_EVIDENCE_EXPORT.py"]===truth.publicHelper);
 check("unchanged standard-library binding",()=>files["STANDARD_LIBRARY_PINS.json"]===truth.standardPins);
 const acct=j("CURRENT_ACCOUNTING_OBSERVATION.json");
 check("latest known lower bound and unknown remainder",()=>acct.known_lower_bound_seconds===truth.knownLower&&acct.exact_total_seconds===null&&acct.old70705==="INTERRUPTED_UNKNOWN"&&acct.unknown_remainder==="UNQUANTIFIED");
 check("original failed native receipt exact",()=>files["failure228/LEAN_VERIFICATION.redacted.json"]===truth.failedReceipt);
 check("frozen13-body draft exact",()=>files["history/FROZEN229_DRAFT_CARRIER.json"]===truth.frozenDraft);
 const expected=truth.transportPublication;
 check("current reviewed transport publication all four copies",()=>j("EXECUTED_BASELINE228.json").transport_publication===expected&&a.executed_current_baseline228.transport_publication===expected&&inp.reused_control_baseline.transport_publication===expected&&j("ACTIVATION_REQUIREMENTS.json").executed_baseline.transport_publication===expected);
 return {schema:"p196-root-independent-sole229-control-data-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,metadata_operations:d.metadata.reduce((s,x)=>s+x.operations.length,0),old_suites_run:0,native:0,provider_native:0};
}
