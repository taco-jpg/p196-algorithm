async function validateSlice(slice){
 const {must,same,axioms}=eval("("+load("CP162Hosted061ValidationHelpers")+")")(),read=eval("("+load("CP162Hosted063ReadOriginalFunction")+")"),H=eval("("+load("RootHFunction")+")");
 const prefix="CP162Hosted063"+slice.toUpperCase()+"Recovered",m=load(prefix+"Manifest"),cfg=load("CP162Hosted063_configuration"),cp=load("CP162Hosted063_configurationPins"),driver=load("CP162Local060PublicationFile001Pins"),ep=load("CP162Hosted063ExporterPins"),B="/home/runner/work/_temp/p196-2fda-native162",rows=new Map(cfg.parents.map(r=>[r.module,r]));
 must(m.commit===load("CP162Hosted063ActivationReceipt").commit&&m.run_id===load("CP162Hosted063RunId")&&m.run_attempt===1,"run binding");
 must(same(m.configuration,cp)&&same(m.driver,driver)&&same(m.exporter,ep),"control binding");
 must(m.raw_object_artifact_step_outcome==="success"&&/^\d+$/.test(m.raw_object_artifact_id),"artifact custody");
 const pf=JSON.parse(await read(slice,"native/preflight.json")),mat=JSON.parse(await read(slice,"native/materialization.json")),runtime=JSON.parse(await read(slice,"native/runtime.json"));
 must(pf.status==="PASSED"&&pf.commit===m.commit&&pf.run_id===m.run_id&&pf.slice===slice&&same(pf.selected_keys,cfg.slices[slice]),"preflight");
 must(same(pf.source_lease,load("CP162Hosted063Launch").native_lease)&&same(pf.controls,load("CP162Hosted063ControlsPins"))&&same(pf.wire_manifest,load("CP162Hosted063WireManifestPins")),"preflight exact lease");
 must(pf.provider_pairs===225&&pf.target_modules===18&&pf.wire_files===471&&pf.wire_bytes===150575262&&pf.get_blob_argument_occurrences===489&&pf.accepted_source_repetitions===0,"preflight counts");
 must(mat.status==="PASSED"&&same(mat.configuration,cp)&&same(mat.rows,cfg.parents.map(r=>({module:r.module,source:r.source,object:r.object,imports:r.imports})))&&same(mat.completed_modules,cfg.parents.map(r=>r.module)),"materialization");
 must(mat.provider_compilations===0&&mat.provider_replays===0&&mat.new_object_encodings===0,"no provider proof");
 must(same(runtime,load("CP162Hosted061ValidatedCandidates")[0].plan.runtime),"same exact runtime");
 const index=JSON.parse(await read(slice,"export/attempt063-accepted-objects-index.json")),out=[];
 must(index.length===m.report.verified_passed_targets&&m.report.attempt==="063"&&m.report.native_invocations===0&&m.report.proof_replays===0,"verifier report");
 for(const t of cfg.targets){if(!cfg.slices[slice].includes(t.key))continue;const path="native/"+t.key+"/";const rb=await read(slice,path+"result.json"),x=JSON.parse(rb);
  must(same(x.target,t)&&same(x.configuration,cp)&&same(x.driver,driver),"result bound "+t.key);
  if(x.status!=="PASSED"){must(!index.some(a=>a.key===t.key),"failed indexed");continue;}
  const entry=index.find(a=>a.key===t.key);must(entry&&same(entry.source,t.source)&&same(entry.object,x.object)&&same(entry.result,H(rb))&&same(entry.endpoints,t.endpoints)&&entry.accepted_native===true&&entry.proof_repeated===false&&entry.transport_newly_encoded_once===true,"index");
  must(x.same_object_unchanged===true&&x.input_files_unchanged===true&&same(x.terminal_identity_errors,[])&&x.actual196_resolved===false&&x.provider_compilations===0&&x.provider_replays===0&&x.new_object_encodings===0&&x.proof_invocations===3&&x.audited_public_theorems===t.endpoints.length,"terminal result");

  const source=await read(slice,path+"source.lean.txt");must(same(H(source),t.source),"source");
  must(!/\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b/m.test(source)&&!source.includes("set_option warningAsError false"),"source guard");
  must(same([...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(a=>a[1]),t.imports),"imports");
  must(same([...source.matchAll(/^namespace\s+(\S+)\s*$/gm)].map(a=>a[1]),[t.namespace]),"namespace");
  const names=[...source.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(a=>t.namespace+"."+a[1]),prints=[...source.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(a=>a[1].includes(".")?a[1]:t.namespace+"."+a[1]);must(same(names,t.endpoints)&&same(prints,names),"public names");
  const pb=await read(slice,path+"plan.json"),plan=JSON.parse(pb);must(same(H(pb),x.plan),"plan identity");
  for(const k of ["source","imports","endpoints"])must(same(plan[k],t[k]),"plan "+k);
  must(same(plan.allowed_axioms,["Classical.choice","Quot.sound","propext"])&&plan.provider_compilations===0&&plan.provider_replays===0&&plan.actual_used_library===B+"/parents/lib"&&same(plan.runtime,runtime),"plan context");
  const needed=new Set();function visit(mod){if(["Std","Lean"].includes(mod)||mod.startsWith("Init."))return;if(needed.has(mod))return;must(rows.has(mod),"missing import "+mod);for(const p of rows.get(mod).imports)visit(p);needed.add(mod);}t.imports.forEach(visit);const snapshot={};for(const mod of [...needed].sort()){const r=rows.get(mod),rel=mod.replaceAll(".","/");snapshot[B+"/parents/sources/"+rel+".lean"]=r.source;snapshot[B+"/parents/lib/"+rel+".olean"]=r.object;}
  must(plan.native_parent_count===needed.size&&same(plan.input_files,snapshot),"full parent snapshot");
  const limits={address_space_bytes:8589934592,cpu_seconds:1200,wall_seconds:1210,threads:1};must(same(plan.limits,limits),"caps");
  const run=B+"/evidence/"+t.key,cwd=B+"/candidates/"+t.key,obj=run+"/"+t.module.split(".").at(-1)+".olean",sourcepath=cwd+"/"+t.module.replaceAll(".","/")+".lean",auditpath=run+"/ImportedAudit.lean";
  const cmds=[[runtime.compiler.path,"-j1","-DwarningAsError=true","-Dprofiler=true","-Dprofiler.threshold=1000","-o",obj,sourcepath],[runtime.checker.path,t.module],[runtime.compiler.path,"-j1","-DwarningAsError=true",auditpath]];
  must(same(x.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]),"stage order");const logs={};

  for(let i=0;i<3;i++){const s=x.stages[i];must(s.status==="passed"&&s.exit_code===0&&s.wall_timeout===false&&same(s.command,cmds[i])&&s.cwd===cwd&&s.LEAN_PATH===B+"/parents/lib"&&same(s.limits,limits)&&s.cpu_affinity.length===1&&same(s.cpu_affinity,x.stages[0].cpu_affinity),"stage "+s.name);must(same(JSON.parse(await read(slice,path+s.name+".json")),s),"stage original");logs[s.name]=await read(slice,path+s.name+".log");must(same(H(logs[s.name]),s.log_pin),"stage log");}
  const audit=await read(slice,path+"ImportedAudit.lean");must(audit==="import "+t.module+"\n"+names.map(n=>"#check @"+n+"\n#print axioms "+n+"\n").join(""),"full imported audit commands");
  const ba=axioms(logs["strict-build"],names),ia=axioms(logs["imported-audit"],names);must(same(ba,ia)&&same(ba,x.build_axioms)&&same(ia,x.imported_axioms),"axioms");
  const wire=await read(slice,"export/attempt063-object-transports/"+t.key+".olean.gz.b64.txt");must(same(H(wire),entry.opaque)&&entry.codec==="gzip-base64-literal","original object wire");
  out.push({slice,target:t,index:entry,result:x,plan,source_text:source,imported_audit:logs["imported-audit"]});rows.set(t.module,{module:t.module,source:t.source,object:x.object,imports:t.imports});
 }
 must(out.length===index.length&&out.reduce((n,c)=>n+c.target.endpoints.length,0)===m.report.verified_export_entries&&m.report.new_object_encodings===out.length,"verified totals");
 store("CP162Hosted063"+slice.toUpperCase()+"ValidatedCandidates",out);return {slice,accepted:out.map(c=>({key:c.target.key,exports:c.target.endpoints.length,seconds:c.result.stages.map(s=>s.elapsed_seconds)}))};
}