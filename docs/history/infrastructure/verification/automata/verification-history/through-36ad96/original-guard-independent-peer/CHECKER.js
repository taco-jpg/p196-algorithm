function reviewOriginalGuard(I,H){
  const checks=[];
  const stable=x=>JSON.stringify(x,(_k,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(name,a,b)=>checks.push({name,pass:stable(a)===stable(b)});
  const ok=(name,a)=>checks.push({name,pass:!!a});
  const pin=(name,raw,p)=>eq(name,H.textPin(raw),p);
  const parse=raw=>JSON.parse(raw);
  const m=parse(I.manifest),s=parse(I.selection),a=parse(I.authority),b=parse(I.bundle),
    ty=parse(I.types),api=parse(I.api),idx=parse(I.index),mp=parse(I.map),ap=parse(I.append),
    inv=parse(I.inverse),ci=parse(I.contextInverse),iface=parse(I.interface),
    frozen=parse(I.freeze),fa=parse(I.frozenAuthority),tmpl=parse(I.template),
    hist=parse(I.history),ledger=parse(I.ledger),peers=parse(I.peers);
  function pyblock(raw,name){
    const ls=raw.split("\n"),p=ls.findIndex(l=>new RegExp("^(?:def|class) "+name+"(?:\\(|:)").test(l));
    if(p<0)throw Error("Missing Python component "+name);let q=p+1;
    for(;q<ls.length;q++)if(ls[q]&&!/^\s|^#/.test(ls[q]))break;
    return ls.slice(p,q).join("\n").trimEnd();
  }
  function assignment(raw,name){
    const rows=raw.split("\n").filter(l=>new RegExp("^\\s*"+name+"=").test(l));
    if(rows.length!==1)throw Error("Assignment cardinality "+name);
    return {line:rows[0],value:JSON.parse(rows[0].slice(rows[0].indexOf("=")+1))};
  }
  function leanMask(raw){
    let out="",mode="",depth=0;
    for(let i=0;i<raw.length;i++){
      const c=raw[i],d=raw[i+1];
      if(mode==="line"){out+=c==="\n"?"\n":" ";if(c==="\n")mode="";continue;}
      if(mode==="str"){if(c==="\\"){out+=" ";if(i+1<raw.length){i++;out+=raw[i]==="\n"?"\n":" ";}}else{out+=c==="\n"?"\n":" ";if(c==='"')mode="";}continue;}
      if(depth){if(c==="/"&&d==="-"){out+="  ";i++;depth++;}else if(c==="-"&&d==="/"){out+="  ";i++;depth--;}else out+=c==="\n"?"\n":" ";continue;}
      if(c==="-"&&d==="-"){mode="line";out+="  ";i++;}
      else if(c==="/"&&d==="-"){depth=1;out+="  ";i++;}
      else if(c==='"'){mode="str";out+=" ";}
      else out+=c;
    }
    if(depth||mode==="str")throw Error("Unclosed Lean lexical mask");
    return out;
  }
  const allLeanDeclarations=new Map();
  function leanAudits(raw,module){
    const ls=leanMask(raw).split("\n"),stack=[],decl=new Map(),printed=[];let ns="";
    for(const l of ls){
      let t=l.match(/^\s*namespace\s+(\S+)\s*$/);
      if(t){stack.push(ns);ns=t[1].startsWith("_root_.")?t[1].slice(7):(ns?ns+".":"")+t[1];continue;}
      if(/^\s*section(?:\s+\S+)?\s*$/.test(l)){stack.push(ns);continue;}
      if(/^\s*end(?:\s+\S+)?\s*$/.test(l)){if(!stack.length)throw Error("Unmatched end "+module);ns=stack.pop();continue;}
      t=l.match(/^\s*(?:@\[[^\n]*\]\s*)?((?:(?:private|protected|noncomputable)\s+)*)(?:def|abbrev|theorem|lemma|structure|inductive|class|opaque)\s+([^\s(:{]+)/);
      if(t)decl.set((ns?ns+".":"")+t[2],/\bprivate\b/.test(t[1]));
      t=l.match(/^\s*#print axioms\s+(\S+)\s*$/);
      if(t)printed.push({literal:t[1],ns});
    }
    if(stack.length)throw Error("Unclosed scope "+module);
    for(const [name,isPrivate] of decl)allLeanDeclarations.set(name,isPrivate);
    return printed.map(p=>{
      let ns=p.ns,candidates=[];while(ns){candidates.push(ns+"."+p.literal);ns=ns.includes(".")?ns.slice(0,ns.lastIndexOf(".")):"";}
      candidates.push(p.literal.replace(/^_root_\./,""));const found=candidates.find(x=>allLeanDeclarations.has(x));
      if(!found)throw Error("Audit declaration unresolved "+module+" "+p.literal);
      return allLeanDeclarations.get(found)?"_private."+module+".0."+found:found;
    });
  }
  function topToken(raw,token){
    const masked=leanMask(raw);let d=0;
    for(let i=0;i<masked.length;i++){
      if(!d&&masked.startsWith(token,i))return i;
      if("({[".includes(masked[i]))d++;else if(")}]".includes(masked[i]))d--;
    }return -1;
  }
  function header(raw,row){
    let chunk=raw.slice(row.source_start_utf16);
    let ends=[topToken(chunk,":="),topToken(chunk," where"),topToken(chunk,"\n  |")].filter(x=>x>=0);
    if(!ends.length)throw Error("Missing declaration delimiter "+row.name);
    return chunk.slice(0,Math.min(...ends)).trimEnd().replace(/^@\[[^\n]*\]\s*/,"");
  }
  function expectedExample(full,row){
    if(row.name==="P196.OriginalArithmeticGuard.Word")return "example : Type := @"+row.name;
    let tail=full.replace(/^(?:(?:noncomputable|protected)\s+)?(?:def|abbrev|theorem|lemma|structure|inductive)\s+[^\s(:{]+\s*/,"");
    let p=topToken(tail,":");if(p<0)throw Error("Missing result type "+row.name);
    let bs=tail.slice(0,p).trim(),res=tail.slice(p+1).trim();
    return "example : "+(bs?"∀ "+bs+", ":"")+res+" := @"+row.name;
  }
  const ws=x=>x.replace(/\s+/g," ").trim();
  eq("scope.counts",m.counts,{dependency_cache_sources:13,new_guard_sources:4,source_processes_max:17,dependency_ordered_axioms:239,new_guard_ordered_axioms:41,total_source_ordered_axioms:280,source_bytes:433579,imported_type_audits_max:5,core_public_types:19,new_public_types:60});
  eq("scope.limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
  for(const k of ["selection","counts","historical_dependency_authority","current_consumption_context","limits","task","result_scope"])eq("authority."+k,a[k],m[k]);
  for(const k of ["build_order","counts","limits","historical_dependency_authority","current_consumption_context","source_bundle","public_types"])eq("selection."+k,s[k],m[k]);
  eq("source.ids",a.source_ids,m.build_order.map(t=>t.source.git_blob));
  eq("source.dependencies",a.dependency_cache_source_ids,a.source_ids.slice(0,13));
  eq("source.new",a.new_guard_source_ids,a.source_ids.slice(13));
  eq("source.unique",new Set(a.source_ids).size,17);
  eq("module.unique",new Set(m.build_order.map(t=>t.module)).size,17);
  eq("source.total",m.build_order.reduce((n,t)=>n+t.source.bytes,0),433579);
  eq("audits.dependencies",m.build_order.slice(0,13).reduce((n,t)=>n+t.audits.length,0),239);
  eq("audits.new",m.build_order.slice(13).reduce((n,t)=>n+t.audits.length,0),41);
  eq("ledger.count",ledger.count,803);eq("ledger.unique",new Set(ledger.consumed_source_ids).size,803);
  for(const id of a.new_guard_source_ids)ok("new.absent803."+id,!ledger.consumed_source_ids.includes(id));
  eq("history.count",hist.count,47);eq("history.records",hist.records.length,47);eq("history.execution",hist.provider_native_calls,0);
  const old=new Map(hist.records.map(r=>[r.module,r])),seen=new Set(["Std","Lean"]);
  for(let n=0;n<17;n++){
    const t=m.build_order[n],raw=I.sources[n],row=b.rows[n];
    pin("source.pin."+n,raw,t.source);eq("source.bundle."+n,row.full_source,raw);eq("source.bundle.pin."+n,row.source,t.source);eq("source.bundle.role."+n,row.role,t.role);eq("source.bundle.module."+n,row.module,t.module);
    eq("source.index."+n,t.index,n);eq("source.path."+n,t.relative_source,t.module.replace(/\./g,"/")+".lean");
    const imp=raw.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
    eq("source.imports."+n,imp,t.imports);for(const name of imp)ok("source.topology."+n+"."+name,seen.has(name));
    eq("source.options."+n,raw.split("\n").filter(l=>l.startsWith("set_option ")),t.options);
    eq("source.literal_audits."+n,raw.split("\n").filter(l=>l.startsWith("#print axioms ")),t.literal_ordered_audits);
    const resolved=leanAudits(raw,t.module);eq("source.audit_count."+n,resolved.length,t.audits.length);
    for(let j=0;j<resolved.length;j++)eq("source.audit."+n+"."+j,resolved[j],t.audits[j]);
    if(n<13){
      eq("dependency.authority."+n,t.historical_reference,old.get(t.module));
      eq("dependency.source."+n,t.source,old.get(t.module).source);eq("dependency.imports."+n,t.imports,old.get(t.module).imports);
      eq("dependency.role."+n,t.role,"dependency_cache_rebuild");eq("dependency.no_copy."+n,t.historical_object_reuse,false);eq("dependency.no_expected_identity."+n,t.expected_output_object_identity,null);
    }else{eq("new.role."+n,t.role,"new_guard_source");eq("new.index."+n,t.new_subject_index,n-13);ok("new.no_bypass."+n,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*axiom\b/m.test(raw));}
    seen.add(t.module);
  }
  const groups=[ty.core,...ty.new_modules],drivers=[m.core_public_type_audit,...m.new_source_public_type_audits];
  eq("types.drivers",drivers,ty.drivers);eq("types.counts",groups.map(g=>g.rows.length),[19,15,18,18,9]);
  for(let n=0;n<5;n++){
    const d=drivers[n],raw=I.drivers[n],g=groups[n],sr=m.build_order.find(t=>t.module===g.module),source=I.sources[sr.index];
    pin("driver.pin."+n,raw,d.source);eq("driver.module_path."+n,d.relative_source,d.module.replace(/\./g,"/")+".lean");
    eq("driver.import."+n,raw.split("\n").filter(l=>l.startsWith("import ")),["import "+g.module]);
    eq("driver.prints."+n,raw.split("\n").filter(l=>l.startsWith("#print axioms ")),d.audits.map(x=>"#print axioms "+x));
    ok("driver.no_bypass."+n,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(raw));
    eq("driver.public_type_count."+n,d.public_type_count,g.rows.length);eq("driver.group_source."+n,g.source,sr.source);
    const examples=[...raw.matchAll(/^example\b[\s\S]*? := @([A-Za-z0-9_.]+)\s*$/gm)].map(x=>({full:x[0],name:x[1]}));
    eq("driver.example_count."+n,examples.length,g.rows.length);
    for(let j=0;j<g.rows.length;j++){
      const row=g.rows[j],h=header(source,row);
      eq("type.header."+n+"."+j,h,row.full_type);eq("type.name."+n+"."+j,examples[j]?.name,row.name);
      eq("type.example."+n+"."+j,ws(examples[j]?.full||""),ws(expectedExample(h,row)));
    }
  }
  for(const [name,raw,p] of [["old_controller",inv.old_controller_full,inv.old_controller],["new_controller",inv.new_controller_full,inv.new_controller],["old_workflow",inv.old_workflow_full,inv.old_workflow],["new_workflow",inv.new_workflow_full,inv.new_workflow]])pin("inverse."+name,raw,p);
  eq("inverse.current_controller",inv.new_controller_full,I.controller);eq("inverse.current_workflow",inv.new_workflow_full,I.workflow);
  eq("inverse.no_source_changes",inv.source_identity_changes,0);eq("inverse.no_ledger_changes",inv.historical_ledger_changes,0);
  for(const name of inv.literal_helpers)eq("literal."+name,pyblock(inv.old_controller_full,name),pyblock(I.controller,name));
  eq("inverse.invoke.old",inv.invocation_body.old.trimEnd(),pyblock(inv.old_controller_full,"invoke"));
  eq("inverse.invoke.new",inv.invocation_body.current.trimEnd(),pyblock(I.controller,"invoke_original_guard"));
  for(const fragment of ['command=[str(lean),"-j","1","-o",str(obj),target["relative_source"]]','for key in ("LEAN_PATH","LEAN_SYSROOT","LEAN_SRC_PATH","GITHUB_TOKEN","GH_TOKEN"): env.pop(key,None)','env["LEAN_PATH"]=str(imports);env["LEAN_NUM_THREADS"]="1"','resource.setrlimit(resource.RLIMIT_AS,(limit["address_space_bytes"],limit["address_space_bytes"]))','process=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,preexec_fn=constrain,start_new_session=True)','try: code=process.wait(timeout=limit["timeout_seconds"])','timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()','result["printed_axioms"]=audits(out.decode("utf-8"),target["audits"])'])ok("invoke.retained."+fragment.slice(0,42),inv.invocation_body.old.includes(fragment)&&inv.invocation_body.current.includes(fragment));
  ok("invoke.consumption_before_entry",I.controller.indexOf('save(folder/"SOURCE_CONSUMED.json"')<I.controller.indexOf("process=subprocess.Popen(command"));
  ok("invoke.remote_emission_before_entry",I.controller.indexOf("emit_cloud_files(folder)",I.controller.indexOf("def invoke_original_guard"))<I.controller.indexOf("process=subprocess.Popen(command"));
  eq("context.selection",ci.current_selection,s);eq("context.manifest",ci.current_manifest,m);eq("context.authority",ci.current_authority,a);eq("context.controller",ci.current_controller_full,I.controller);
  for(const k of ["build_order","limits","source_bundle","public_types"])eq("context.preserved."+k,ci.old_selection[k],ci.current_selection[k]);
  for(const k of ["control_source","workflow_source","whole_manifest","whole_authority","whole_interface","whole_template"])eq("api."+k,["control_source","workflow_source"].includes(k)?api[k].full_source:api[k],{control_source:I.controller,workflow_source:I.workflow,whole_manifest:m,whole_authority:a,whole_interface:iface,whole_template:tmpl}[k]);
  eq("api.counts",api.counts,m.counts);eq("api.completed_peers",api.completed_source_peers,peers);
  eq("author.map_count",mp.count,46);eq("author.map_entries",mp.entries.length,46);
  const all=[...mp.entries,...ap];eq("author.unique_paths",new Set(all.map(e=>e.path)).size,49);
  ok("author.no_activation_path",all.every(e=>e.path!==m.activation_path));
  for(const e of all){
    eq("map.mode."+e.path,e.mode,"100644");eq("map.type."+e.path,e.type,"blob");
    const raw=I.available[e.sha];ok("map.available."+e.path,typeof raw==="string");
    if(typeof raw==="string"){eq("map.sha."+e.path,H.textPin(raw).git_blob,e.sha);if(e.pin)pin("map.pin."+e.path,raw,e.pin);}
  }
  eq("frozen.fields",frozen.fields,["authority.status","authority.execution_authorized","controller.PLAN_STATUS","controller.AUTHORITY_PIN","workflow.CONTROLLER_PIN"]);
  for(const name of ["controller","workflow","authority"]){pin("freeze.before."+name,I[name],frozen.before[name]);pin("freeze.after."+name,I["frozen"+name[0].toUpperCase()+name.slice(1)],frozen.after[name]);}
  const restored=JSON.parse(JSON.stringify(fa));restored.status=a.status;restored.execution_authorized=a.execution_authorized;
  eq("freeze.authority_only_two_fields",restored,a);eq("freeze.authority_status",fa.status,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("freeze.authorized",fa.execution_authorized,true);
  const oldPlan=assignment(I.controller,"PLAN_STATUS"),newPlan=assignment(I.frozenController,"PLAN_STATUS"),oldAuth=assignment(I.controller,"AUTHORITY_PIN"),newAuth=assignment(I.frozenController,"AUTHORITY_PIN");
  eq("freeze.plan",newPlan.value,"ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE");eq("freeze.authority_pin",newAuth.value,frozen.after.authority);
  eq("freeze.controller_forward",I.controller.replace(oldPlan.line,newPlan.line).replace(oldAuth.line,newAuth.line),I.frozenController);
  eq("freeze.controller_reverse",I.frozenController.replace(newPlan.line,oldPlan.line).replace(newAuth.line,oldAuth.line),I.controller);
  const oldBoot=assignment(I.workflow,"CONTROLLER_PIN"),newBoot=assignment(I.frozenWorkflow,"CONTROLLER_PIN");
  eq("freeze.bootstrap_pin",newBoot.value,frozen.after.controller);
  eq("freeze.workflow_forward",I.workflow.replace(oldBoot.line,newBoot.line),I.frozenWorkflow);eq("freeze.workflow_reverse",I.frozenWorkflow.replace(newBoot.line,oldBoot.line),I.workflow);
  for(const fragment of ['branches: [main]','permissions:\n  contents: read\n  actions: read','cancel-in-progress: false','if: github.run_attempt == 1','uses: actions/upload-artifact@v4','if: always()','timeout-minutes: 360'])ok("workflow."+fragment.slice(0,35),I.workflow.includes(fragment));
  ok("workflow.no_checkout",!I.workflow.includes("actions/checkout"));
  const required=[
    ["activation.exact_single_parent",'commit.get("sha")==head and [p["sha"] for p in commit["parents"]]==[stage]'],
    ["activation.sole_file",'len(files)==1 and files[0]["filename"]==ACTIVATION_PATH'],
    ["activation.added_only",'files[0]["status"]=="added" and files[0]["sha"]==blobsha(raw)'],
    ["activation.run_number",'run["run_number"]==a["workflow_run_number"]==1'],
    ["cache.empty",'imports.mkdir(exist_ok=False)'],
    ["cache.blocker_record",'"status":"EXPLICIT_UNINVOKED","blocked_imports":blockers,"compiler_invocations":0'],
    ["cache.no_replace",'require(not dest.exists(),"No cache object replacement")'],
    ["cache.readonly",'dest.chmod(0o444)'],
    ["cache.audit_reject_removes",'final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'],
    ["cache.newly_qualified_ready",'if final["status"]=="PASS":'],
    ["failure.no_reentry",'"automatic_retry_allowed":False,"historical_registry_or_ledger_writes":0'],
    ["failure.preserve_ambiguous",'"consumed_markers":consumed,"confirmed_process_starts":starts'],
    ["source.failure_keep_uninvoked",'not (folder/"SOURCE_CONSUMED.json").exists() and not (folder/"UNINVOKED.json").exists()'],
    ["scope.isolated_receipt",'"schema":"P196_ORIGINAL_GUARD_ISOLATED_SOURCE_RECEIPT_V1"'],
    ["scope.fresh_identity_reference",'"NEW_ISOLATED_CACHE_BUILD_NOT_HISTORICAL_OBJECT_REPLAY"']
  ];
  for(const [name,frag] of required)ok("body."+name,I.controller.includes(frag));
  return {schema:"P196_ORIGINAL_GUARD_INDEPENDENT_STATIC_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,execution:{python_controller:0,source:0,provider:0,type_driver:0,workflow:0,original_endpoint_acquisition:0,ref_changes:0}};
}
