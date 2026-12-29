function reviewSole223CurrentControls(files, descriptorRaw, carrierRaw, readbackRaw, H, U) {
  const checks=[], evidence={};
  const canon=x=>x===undefined?"<undefined>":JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])));
  const eq=(a,b)=>canon(a)===canon(b);
  const ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});return !!pass;};
  const J=p=>JSON.parse(files[p]);
  const fp=s=>H.fingerprint(s);
  const pin=(s,p)=>{const a=fp(s);return a.bytes===p.bytes&&a.sha256===p.sha256&&a.git_blob_sha1===p.git_blob_sha1&&(!p.mode||a.mode===p.mode);};
  const clone=x=>JSON.parse(JSON.stringify(x));
  const at=(r,path)=>path.reduce((v,k)=>v===undefined?undefined:v[k],r);
  const shape=(v,t)=>{
    if(t===null||typeof t!=="object")return v;
    if(Array.isArray(t)){if(!Array.isArray(v)||v.length!==t.length)throw Error("Shape array differs");return v.map((x,i)=>shape(x,t[i]));}
    if(v===null||typeof v!=="object"||Array.isArray(v)||!eq(Object.keys(v).sort(),Object.keys(t).sort()))throw Error("Shape keys differ");
    return Object.fromEntries(Object.keys(t).map(k=>[k,shape(v[k],t[k])]));
  };
  const desc=JSON.parse(descriptorRaw),car=JSON.parse(carrierRaw),rb=JSON.parse(readbackRaw);
  ck("candidate descriptor exact supplied identity",fp(descriptorRaw).git_blob_sha1==="21384f1d9f95226a5ae94e14dd507d882b4beb61");
  ck("complete carrier exact descriptor binding",pin(carrierRaw,desc.carrier)&&fp(carrierRaw).git_blob_sha1==="63332f1a8498674820423e9d457832b6c5efffce");
  ck("complete candidate readback exact descriptor binding",pin(readbackRaw,desc.readback)&&fp(readbackRaw).git_blob_sha1==="e316c51d4dc30ec9266a4d30d36f59ad7d158a66");
  ck("63 exact member paths",Object.keys(files).length===63&&eq(Object.keys(files).sort(),Object.keys(desc.files).sort())&&eq(Object.keys(files).sort(),Object.keys(car.manifest).sort()));
  ck("whole carrier texts same as selected input map",eq(files,car.files));
  for(const [p,s] of Object.entries(files)){const row=rb.members.find(x=>x.path===p);ck("whole current carrier member "+p,pin(s,desc.files[p])&&pin(s,car.manifest[p])&&row&&pin(s,row)&&row.whole_equal===true&&row.manifest_equal===true);}
  ck("candidate sidecar binds complete63 carrier",rb.member_count===63&&pin(carrierRaw,rb.carrier)&&rb.carrier_whole_remote_readback_equal===true);
  const d=J("EXACT_CONTROLLER_DELTA.json"),r=files["HOSTED_RUNNER.py"],w=files["HOSTED_WORKFLOW.yml.txt"],oldr=files["reference/baseline221/HOSTED_RUNNER.py"],oldw=files["reference/baseline221/HOSTED_WORKFLOW.yml.txt"];
  function textInverse(kind,old,current,ops){
    let next=old;
    for(const o of ops){const n=next.split(o.before).length-1;ck(kind+" forward span "+o.label,n===o.count);next=next.split(o.before).join(o.after);}
    ck(kind+" complete forward",next===current);
    next=current;
    for(const o of [...ops].reverse()){const n=next.split(o.after).length-1;ck(kind+" inverse span "+o.label,n===o.count);next=next.split(o.after).join(o.before);}
    ck(kind+" complete inverse",next===old);
  }
  ck("exact5 runner and5 workflow groups",d.runner_operations.length===5&&d.workflow_operations.length===5);
  ck("baseline and current runner/workflow delta pins",pin(oldr,d.baseline.runner)&&pin(oldw,d.baseline.workflow)&&pin(r,d.current.runner)&&pin(w,d.current.workflow));
  textInverse("runner",oldr,r,d.runner_operations);textInverse("workflow",oldw,w,d.workflow_operations);
  function apply(root,op,inverse){
    const path=op.path,par=at(root,path.slice(0,-1)),key=path[path.length-1],cur=at(root,path);
    if(op.kind==="append"){
      const beforeLength=inverse?op.after_length:op.before_length;
      const valid=Array.isArray(cur)&&cur.length===beforeLength&&(!inverse||eq(cur.slice(op.before_length),op.after));
      if(!valid)return false;
      if(inverse)cur.splice(op.before_length);else cur.push(...clone(op.after));
      return cur.length===(inverse?op.before_length:op.after_length);
    }
    const remove=(op.kind==="remove")!==inverse&&op.kind!=="replace";
    const add=(op.kind==="add")!==inverse&&op.kind!=="replace";
    if(op.kind==="replace"){if(!eq(cur,inverse?op.after:op.before))return false;par[key]=clone(inverse?op.before:op.after);return true;}
    if(remove){const value=inverse?op.after:op.before;if(!eq(cur,value))return false;if(Array.isArray(par))par.splice(Number(key),1);else delete par[key];return true;}
    if(add){if(Object.prototype.hasOwnProperty.call(par,key))return false;par[key]=clone(inverse?op.before:op.after);return true;}
    throw Error("Unexpected metadata operation "+op.kind);
  }
  let metadataOps=0;
  for(const group of d.metadata_operations){
    const oldText=files[group.before_path],newText=files[group.path],before=JSON.parse(oldText),after=JSON.parse(newText),forward=clone(before),reverse=clone(after);
    ck("metadata whole pre/post pins "+group.path,pin(oldText,group.before)&&pin(newText,group.after));
    const okF=group.operations.map(o=>apply(forward,o,false)),okR=[];
    for(let i=group.operations.length-1;i>=0;i--)okR[i]=apply(reverse,group.operations[i],true);
    group.operations.forEach((o,i)=>ck("metadata forward/inverse operation "+group.path+"#"+i,okF[i]&&okR[i],{kind:o.kind,path:o.path}));
    ck("metadata exact semantic forward/inverse "+group.path,eq(forward,after)&&eq(reverse,before));
    ck("metadata full raw forward/inverse "+group.path,JSON.stringify(shape(forward,after),null,2)+"\n"===newText&&JSON.stringify(shape(reverse,before),null,2)+"\n"===oldText);
    for(const order of group.key_orders)ck("metadata key order "+group.path+":"+JSON.stringify(order.path),eq(Object.keys(at(before,order.path)),order.before)&&eq(Object.keys(at(after,order.path)),order.after));
    metadataOps+=group.operations.length;
  }
  ck("eight metadata groups and261 operations",d.metadata_operations.length===8&&metadataOps===261);
  evidence.delta={runner_groups:5,workflow_groups:5,metadata_groups:8,metadata_operations:metadataOps,full_forward_and_inverse:true};

  const inp=J("INPUT_BINDINGS.json"),oldInp=J("reference/baseline221/INPUT_BINDINGS.json"),template=J("ACTIVATION.TEMPLATE.json"),queries=J("QUERY_INVENTORY.json"),closure=J("CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),oldClosure=J("reference/baseline221/CLOSED_ACCEPTED_OBJECT_MANIFEST.json"),identities=J("ACCEPTED_OBJECT_IDENTITIES_50.json"),graph=J("SOURCE_IMPORT_CLOSURE.json"),oldGraph=J("reference/baseline221/SOURCE_IMPORT_CLOSURE.json");
  for(const [name,p] of Object.entries(inp.pin_paths))ck("current input full body pin "+name,typeof files[p]==="string"&&pin(files[p],inp.pins[name]));
  const targets=JSON.parse(r.slice(r.indexOf("TARGETS = [")+10,r.indexOf("\nSTANDARD_PINS")));
  const selected=JSON.parse(r.slice(r.indexOf("SELECTED_PROVIDERS = [")+21,r.indexOf("\nTARGETS")));
  ck("sole current target same in runner/input/template/closure",targets.length===1&&eq(targets,inp.ordered_targets)&&eq(template.target_order,targets.map(x=>x.module))&&eq(closure.target_order,template.target_order)&&template.maximum_new_targets===1);
  ck("exact current module excludes old221 leaf",targets[0].module==="OneEightLow111TripleNineFiniteRun"&&!selected.includes("OneEightLow111FifteenSixReduction")&&!selected.includes(targets[0].module));
  ck("identity50 exact reused whole bytes",identities.objects.length===50&&pin(files["ACCEPTED_OBJECT_IDENTITIES_50.json"],oldInp.pins.identity50)&&new Set(identities.objects.map(x=>x.module)).size===50);
  ck("selected34 current and old graph unchanged",selected.length===34&&new Set(selected).size===34&&eq(selected,graph.topological_order)&&eq(selected,oldGraph.topological_order)&&eq(selected,inp.provider_selection.selected34));
  ck("complete exact same34 rows",closure.objects.length===34&&eq(closure.objects,oldClosure.objects));
  ck("complete exact same accepted graph",eq(closure.accepted_imports,oldClosure.accepted_imports)&&eq(graph.accepted_imports,oldGraph.accepted_imports)&&eq(graph.accepted_imports,closure.accepted_imports));
  let rawBytes=0,parts=0;
  for(const name of selected){
    const row=closure.objects.find(x=>x.module===name),old=oldClosure.objects.find(x=>x.module===name),physical=identities.objects.find(x=>x.module===name);
    ck("selected original row unchanged "+name,!!row&&!!physical&&eq(row,old)&&row.expected_object.bytes===physical.bytes&&row.expected_object.sha256===physical.sha256&&row.expected_object.git_blob_sha1===physical.git_blob_sha1&&physical.binding_match===true&&physical.symlink===false);
    rawBytes+=row.expected_object.bytes;parts+=row.parts.length;
  }
  ck("53 parts and74896096 original bytes retained",parts===53&&rawBytes===74896096&&parts===graph.encoded_parts&&rawBytes===graph.total_object_bytes);
  ck("all carrier admission locators remain required",closure.objects.every(x=>x.admission&&Object.keys(x.admission).length>0)&&closure.unresolved.length===0&&closure.complete===true);
  const done=new Set(["Std"]),reachable=new Set();
  for(const name of selected){ck("topological original dependencies "+name,graph.accepted_imports[name].every(x=>done.has(x)));done.add(name);}
  function visit(name){if(name==="Std"||reachable.has(name))return;reachable.add(name);for(const dep of graph.accepted_imports[name])visit(dep);}
  graph.direct_imports.forEach(visit);
  ck("minimal reachable34 no unresolved dependency",eq([...reachable].sort(),[...selected].sort())&&eq(graph.direct_imports,["OneEightLow111ZeroNineFiniteRun"]));
  ck("runtime same whole1471 pin file",pin(files["STANDARD_LIBRARY_PINS.json"],oldInp.pins.standard_library)&&inp.runtime.standard_objects===1471&&inp.runtime.native_runtime_records===5&&eq(inp.runtime,oldInp.runtime));
  const count=J("COUNT_JOIN_EVIDENCE.json"),lines=r.split("\n");
  ck("six counts exactly50/34/34/34/34/34",eq(count.counts,{historical:50,selected:34,carriers:34,restored:34,finalized:34,authority:34})&&eq(inp.count_joins,count.counts)&&pin(r,count.runner));
  for(const gate of count.gates)ck("live "+gate.name+" count join",lines[gate.line-1]===gate.actual_statement&&gate.actual_statement.includes(gate.selector)&&gate.count===count.counts[gate.name]);
  const source=files[inp.pin_paths.source],audit=files[inp.pin_paths.full_literal_audit],t=targets[0];
  const commands=s=>s.split("\n").filter(l=>/^\s*#(?:check|print\s+axioms)\b/.test(l)).map(l=>l.trim());
  const imports=s=>s.split("\n").filter(l=>/^import\s+/.test(l)).flatMap(l=>l.slice(7).trim().split(/\s+/));
  ck("exact source and full audit current reviewed pins",fp(source).git_blob_sha1==="1669f82625870172489f8cfa35913797ae4d1935"&&fp(audit).git_blob_sha1==="0ade32dc97595f2caf3edfad33de9adbfbd87e2c"&&pin(source,queries.source)&&pin(audit,queries.audit));
  ck("target source byte/hash/Git binds complete main",eq(t.source_pin,[fp(source).bytes,fp(source).sha256])&&t.source_git_sha1===fp(source).git_blob_sha1);
  ck("target audit byte/hash/Git binds complete literal",eq(t.audit_pin,[fp(audit).bytes,fp(audit).sha256])&&t.audit_git_sha1===fp(audit).git_blob_sha1);
  ck("sole source import and full audit import",eq(imports(source),t.source_imports)&&eq(t.source_imports,graph.direct_imports)&&eq(imports(audit),t.audit_imports)&&eq(t.audit_imports,[t.module]));
  ck("all source command lines exact",eq(commands(source),queries.ordered_source_commands)&&eq(commands(source),t.source_commands)&&t.source_commands.length===6);
  ck("all literal command lines exact",eq(commands(audit),queries.ordered_audit_commands)&&eq(commands(audit),t.audit_commands)&&t.audit_commands.length===6);
  const expected=(c,ns)=>c.map(line=>line.startsWith("#check ")?["check",ns+"."+line.slice(7)]:["axioms",ns+"."+line.slice(14)]);
  ck("six source paired outputs exact",eq(expected(t.source_commands,queries.source_namespace),t.source_queries)&&eq(t.source_queries,queries.ordered_source_outputs));
  ck("six literal paired outputs exact",eq(expected(t.audit_commands,queries.audit_namespace),t.audit_queries)&&eq(t.audit_queries,queries.ordered_audit_outputs));
  ck("all12 required outputs and3 literals",queries.total_outputs===12&&t.literal_declarations===3&&inp.source_scope.ordered_outputs===12&&queries.literal_declarations===3);
  const sourceNames=t.source_queries.filter(x=>x[0]==="check").map(x=>x[1].split(".").at(-1)),auditNames=t.audit_queries.filter(x=>x[0]==="check").map(x=>x[1].split(".").at(-1));
  for(const [text,names,label] of [[source,sourceNames,"source"],[audit,auditNames,"literal"]]){
    const decls=U.decls(text);for(const name of names){const decl=decls.find(x=>x.name===name);ck("current selected17 binder inventory "+label+" "+name,!!decl&&U.telescope(decl.header).args.length===17);}
  }
  const attachment=J("reference/source_author/MAIN_DIAGNOSTIC_ATTACHMENT.json");
  ck("whole reviewed diagnostics embedded verbatim",source.endsWith(attachment.exact_appended_text)&&pin(source,attachment.after)&&pin(audit,attachment.unchanged_audit)&&pin(source.slice(0,-attachment.exact_appended_text.length),attachment.before));
  ck("two anonymous examples only inside same target",attachment.exact_appended_text.match(/^example\s*:/gm).length===2&&source.match(/^example\s*:/gm).length===2&&queries.embedded_anonymous_examples===2&&queries.separate_diagnostic_target===false&&inp.source_scope.separate_diagnostic_target===false);
  const sourcePeer=J("reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"),sourceDesc=J("reference/source_peer/PEER_COMPLETE.json");
  ck("genuine Root source authority whole-bound",fp(files[inp.pin_paths.genuine_source_peer]).git_blob_sha1===t.source_review_blob&&t.source_review_blob==="46b46bae35c4788f847affd615afd626e54b756f"&&sourcePeer.author==="/root/uniform_gluing"&&sourcePeer.reviewer==="/root"&&pin(source,sourcePeer.candidate.source)&&pin(audit,sourcePeer.candidate.full_literal_audit));
  ck("genuine source scope reused68/15 without rerun",sourcePeer.independent_comparisons.passed===68&&sourcePeer.independent_comparisons.failed===0&&sourcePeer.manual_assessments.length===15&&sourceDesc.main.git_blob_sha1===t.source_review_blob&&sourceDesc.embedded_examples===2&&sourceDesc.native_admission===false);
  evidence.current_scope={target:t.module,providers:34,historical_identities:50,carrier_parts:parts,original_object_bytes:rawBytes,source_commands:6,audit_commands:6,literals:3,arities:[17,17,17],embedded_examples:2,source_proof_reviews_repeated:0};

  const baselineAdmission=J("reference/baseline221/ROOT_COMPONENT_ADMISSION.json"),baselinePeer=J("reference/baseline221/INDEPENDENT_CONTROL_REVIEW.json"),history=J("PRESERVED_HISTORY.json"),oldHistory=J("reference/baseline221/PRESERVED_HISTORY.json"),account=J("CURRENT_ACCOUNTING_OBSERVATION.json");
  ck("actual221 admission reused exact authenticated body",fp(files["reference/baseline221/ROOT_COMPONENT_ADMISSION.json"]).git_blob_sha1==="11ba739b66d273f31272d9dc966af0ba9bb15923"&&baselineAdmission.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&baselineAdmission.module==="OneEightLow111FifteenSixReduction"&&baselineAdmission.native.run_id===52504854872);
  ck("old221 runner and workflow bind actual baseline pins",fp(oldr).git_blob_sha1==="a25d2d3130c50c649736882eadd9c51f24618e91"&&fp(oldw).git_blob_sha1==="b2e031e302122067b33a3cff55de62f906dff0da"&&pin(oldr,inp.reused_control_baseline.runner)&&pin(oldw,inp.reused_control_baseline.workflow));
  ck("actual221 raw receipt stays opaque and byte-exact",fp(files["reference/baseline221/LEAN_VERIFICATION.redacted.json"]).git_blob_sha1==="f321e34ce9cf780c6a5c98dbda49337034ae0798"&&fp(files["reference/baseline221/LEAN_VERIFICATION.redacted.json"]).bytes===239215);
  ck("actual221 activation retained as historical whole body",fp(files["reference/baseline221/ACTUAL_ACTIVATION.json"]).git_blob_sha1==="566ba398ed09277160bb62984f8e58ec605c856a"&&inp.reused_control_baseline.actual_activation.git_blob_sha1==="566ba398ed09277160bb62984f8e58ec605c856a");
  ck("genuine old221 current control authority exact reuse",fp(files["reference/baseline221/INDEPENDENT_CONTROL_REVIEW.json"]).git_blob_sha1==="3f287c394744e02f12d6f763d6d2305e062e11df"&&inp.reused_control_baseline.old_suite_reruns===0);
  ck("all25 prior history events unchanged",oldHistory.events.length===25&&history.events.length===27&&eq(history.events.slice(0,25),oldHistory.events));
  const last=history.events.slice(-2);
  ck("actual222 and221 charges each appended once",last[0].actual_added_seconds==="54.488722586"&&last[1].actual_added_seconds==="285.339314226"&&last.every(x=>x.already_counted_once===true)&&last[1].actual_added_seconds===baselineAdmission.cost.actual_whole_wrapper_seconds&&last[1].math_object_selected===false);
  const exactDecimal=(s,n=13)=>{const [a,b=""]=s.split(".");return BigInt(a)*10n**BigInt(n)+BigInt(b.padEnd(n,"0"));};
  ck("exact decimal lower-bound arithmetic",exactDecimal("5133.1741063019926")+exactDecimal(last[0].actual_added_seconds)+exactDecimal(last[1].actual_added_seconds)===exactDecimal("5473.0021431139926"));
  ck("current accounting lower-bound only retained unknown",account.known_lower_bound_seconds==="5473.0021431139926"&&account.exact_total_seconds===null&&account.old70705==="INTERRUPTED_UNKNOWN"&&account.unknown_remainder==="UNQUANTIFIED"&&account.fresh_activation_ledger===null&&eq(inp.accounting,account));
  ck("history and template same complete actual event sequence",eq(template.prior_accounting.historical_evidence,history.events)&&history.latest_observation.known_lower_bound_seconds===account.known_lower_bound_seconds&&history.latest_observation.exact_total_seconds===null);
  ck("optional transport and stage costs not reset",account.leaf_seconds_not_added_separately===true&&account.optional_transport_not_zero_claimed===true&&last[1].leaf_seconds_included_not_added_again===true&&last[1].optional_transport_not_zero_claimed===true);
  ck("all current Root authority fields unset",Object.values(inp.authority).every(x=>x===null)&&template.enabled===false&&["activation_id","approved_preparation_commit","current_control_review_pin","approved_task_id","task"].every(x=>template[x]===null));
  ck("operative prior ledger remains unresolved",template.prior_accounting.prior_consumed_seconds===null&&template.prior_accounting.all_column50_seconds===null&&template.prior_accounting.all_column50_known_lower_bound_seconds===null&&template.prior_accounting.old70705_status==="INTERRUPTED_UNKNOWN"&&template.prior_accounting.unknown_historical_remainder==="UNQUANTIFIED");
  ck("new deduplication gates not falsely satisfied",template.deduplication.no_other_selected_target_launch_active===false&&template.deduplication.no_observed_selected_target_acceptance===false&&template.deduplication.selected_target_scope_checked===false&&template.deduplication.old70705_unknown_not_reinterpreted===true);
  ck("no current candidate execution or authority inferred",Object.values(inp.execution).every(x=>x===0)&&desc.execution.native===0&&closure.activation_enabled===false);
  ck("resources exactly same as actual221 baseline",eq(inp.resources,oldInp.resources)&&eq(template.limits,inp.resources)&&eq(inp.resources,{memory_bytes:8589934592,cpu_seconds:600,wall_seconds:600,stack_bytes:67108864,output_file_bytes:67108864,tooling_file_bytes:536870912,cpu_count:1})&&inp.runner_budget_seconds===750&&inp.final_reserve_seconds===30&&inp.job_minutes===14);
  ck("new current runner and workflow activation pins",template.approved_runner_sha256===fp(r).sha256&&template.approved_workflow_sha256===fp(w).sha256&&eq(template.closed_manifest_pin,[fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).bytes,fp(files["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).sha256]));
  function span(text,a,b){const x=text.indexOf(a),y=text.indexOf(b,x+a.length);if(x<0||y<0)throw Error("Missing fixed span");return text.slice(x,y);}
  const exactSections=[
    ["full paired query parser","def parse_queries(", "\nclass Run:"],
    ["native environment and process cleanup","    def native_environment(", "    def stage("],
    ["complete native stage and measured-limit rejection","    def stage(", "    def fetch_source("],
    ["exact provider restoration","    def restore_providers(", "    def execute("],
    ["full target stage ordering and same-object protection","    def execute(", "    def finalize("],
    ["failure excerpt and optional evidence helper","def emit_leaf_failure_excerpt(", "def main("]
  ];
  for(const [label,a,b] of exactSections)ck("unchanged actual221 "+label,span(r,a,b)===span(oldr,a,b));
  const final=span(r,"    def finalize(","def validate_activation("),oldFinal=span(oldr,"    def finalize(","def validate_activation(");
  ck("final integrity and partial-prefix gates exact except status label",final.split("TRIPLE_NINE_FINITE_RUN_CORE").join("FIFTEEN_SIX_REDUCTION_CORE")===oldFinal);
  ck("fresh activation gate exact except dedicated status label",span(r,"def validate_activation(","def emit_leaf_failure_excerpt(").split("TRIPLE_NINE_FINITE_RUN_CORE").join("FIFTEEN_SIX_REDUCTION_CORE")===span(oldr,"def validate_activation(","def emit_leaf_failure_excerpt("));
  ck("workflow fetches current runner hash twice",w.split(fp(r).sha256).length-1===2);
  ck("workflow sole path and no write permissions or automatic cancel",w.includes("paths:\n      - "+inp.proposed_root+"/ACTIVATION.json")&&w.includes("permissions: {}")&&w.includes("cancel-in-progress: false")&&w.includes("timeout-minutes: 14")&&w.includes("if: always()"));
  ck("source and audit same path source scope joins",r.includes('PACKET = "'+inp.proposed_root+'"')&&w.includes("P196_PACKET: "+inp.proposed_root)&&w.includes('workflow=fetch("'+inp.proposed_workflow+'"')&&inp.source_scope.wrapper26_selected===false);
  ck("same allowed axioms and strict compilation flags",r.includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}')&&r.includes('"-DwarningAsError=true", "-DautoImplicit=false"')&&r.includes('"-DElab.async=false"'));
  ck("same finite measured wall and CPU post-exit checks",r.includes('row["measured_wall_overrun"] = row["wait_elapsed_ns"] > wall_ns')&&r.includes('row["measured_cpu_overrun"] = usage.ru_utime + usage.ru_stime > 600')&&r.includes('("timed_out", "measured_wall_overrun", "measured_cpu_overrun", "output_limit_exceeded")'));
  ck("shared failure and public helper authorities exact",fp(files["reference/SHARED_LEAF_FAILURE_EXCERPT.py"]).git_blob_sha1==="accb9c193392ce15d807f16fe6f70cf7e31e1fa7"&&fp(files["PUBLIC_EVIDENCE_EXPORT.py"]).git_blob_sha1==="13b175237f43a0599a6207560144fa0b198273df"&&fp(files["reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json"]).git_blob_sha1==="3950d6e2c5d6e283339845d57682da3aa82a0a9b");
  evidence.accounting={known_lower_bound_seconds:account.known_lower_bound_seconds,exact_total:null,unknown_70705:"UNQUANTIFIED",new_current_native_cost:null,raw_native_receipt_parses:0};
  return {schema:"p196-cap-independent-sole223-control-comparisons-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,evidence,execution:{author173:0,old221_suite:0,source_proof_review:0,controller:0,helper:0,native:0,provider_restore:0,provider_compile:0,provider_replay:0,environment_probe:0,ref_mutation:0}};
}
return reviewSole223CurrentControls;
