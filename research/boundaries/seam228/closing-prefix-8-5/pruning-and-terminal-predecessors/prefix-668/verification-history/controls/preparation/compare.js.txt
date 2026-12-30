function compare(I,H){
 const rows=[];const check=(name,ok,details=null)=>{rows.push({name,passed:!!ok,...(details===null?{}:{details})});};
 const pin=b=>({...H.hash(b),git_blob:H.gitBlob(b)});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const p=I.input,e=I.expected,raw=I.raw,idx=I.index;
 check("exact92/87/5scope",p.order.length===92&&p.cache_count===87&&p.fresh_modules.length===5);
 check("expected_order",eq(p.order,e.order));check("fresh_order",eq(p.fresh_modules,e.fresh_modules));
 check("frozen87prefix",eq(p.order.slice(0,87),I.old_plan.order.slice(0,87)));
 check("limits",eq(p.limits,e.limits));check("axioms",eq(p.allowed_axioms,e.allowed_axioms));
 check("compiler",same(p.compiler_executable,e.compiler_identity));
 check("dispatch_limits",eq(p.dispatch_limits,{driver_invocations:1,compiler_calls:5,dependency_rebuilds:0,retries:0}));
 check("source_key_set",eq(Object.keys(raw.sources).sort(),[...p.order].sort()));
 let accepted=0,checked=0,audits=0,markers=0,ends=0;
 for(const [i,m]of p.order.entries()){
  const s=p.sources[m],r=raw.sources[m],x=e.sources[m];
  check("source_body:"+m,same(pin(r.body),s.pin));
  check("source_expected:"+m,same(s.pin,x.pin)&&same(s.pin,r.pin));
  check("source_path:"+m,s.relative_path===x.path&&r.path===x.path);
  const imports=[...r.body.matchAll(/^import ([^\n]+)$/gm)].flatMap(t=>t[1].split(/\s+/));
  check("imports:"+m,eq(imports,s.imports)&&eq(imports,x.imports));
  check("dependency_order:"+m,imports.every(d=>d.startsWith("P196.")?p.order.indexOf(d)>=0&&p.order.indexOf(d)<i:["Std","Init","Lean.Elab.Tactic.Omega"].includes(d)));
  if(i<87){
   const old=I.old_plan.sources[m];check("cached_source_unchanged:"+m,same(s.pin,old.pin)&&s.kind===old.kind);
   if(s.kind==="accepted_dependency")accepted++;else if(s.kind==="checked_dependency")checked++;
  }else{
   check("fresh_kind:"+m,s.kind==="fresh_reviewed");
   const names=[...r.body.matchAll(/^#print axioms (.+)$/gm)].map(t=>t[1].trim());
   const literal=[...r.body.matchAll(/^#check "([^"]+)"$/gm)].map(t=>t[1]);
   check("exact_audits:"+m,eq(names,e.module_audits[m].names)&&eq(names,p.module_audits[m]));
   check("exact_markers:"+m,eq(literal,e.module_audits[m].markers)&&eq(literal,p.module_markers[m]));
   audits+=names.length;markers+=literal.length;ends+=p.module_original_Q_counts[m];
  }
 }
 check("cache_authority_classification",accepted===73&&checked===14);
 check("audit_marker_Q_totals",audits===22&&markers===6&&ends===4&&p.audit_count===22&&p.original_Q_endpoint_count===4);
 check("cache_index_scope",idx.pack_count===13&&idx.packs.length===13&&idx.objects.length===87&&idx.selected_object_count===87);
 check("index_order",eq(idx.objects.map(r=>r.module),p.order.slice(0,87)));
 for(const row of idx.objects){
  const expected=e.cache.find(r=>r.module===row.module),old=I.old_plan.cache.find(r=>r.module===row.module);
  check("object:"+row.module,same(row.object,expected.object)&&same(row.object,old.pin)&&same(row.object,p.cached_objects[row.module]));
  check("object_source:"+row.module,same(row.source,expected.source)&&same(row.source,p.sources[row.module].pin));
  let entry=I.packs[row.pack_id].data;for(const s of row.selector)entry=entry[s];
  check("selector:"+row.module,!!entry&&same(entry[row.object_pin_field],row.object));
  check("source_binding:"+row.module,!entry.source||same(entry.source,row.source));
  check("encoding:"+row.module,entry.encoding===row.encoding&&["gzip-mtime0-base64","gzip+base64","gzip-base64"].includes(row.encoding));
  check("data:"+row.module,typeof entry[row.data_field]==="string"&&entry[row.data_field].length>0);
 }
 for(const row of idx.packs)check("pack_exact:"+row.id,same(I.packs[row.id].pin,row.pin)&&I.packs[row.id].remote_exact===true);
 check("unused_C14_not_restored",idx.unused_entries.length===1&&!idx.objects.some(r=>r.module===idx.unused_entries[0].module));
 for(const [name,pn]of Object.entries(p.controls))check("control:"+name,same(pin(I.controls[name].body),pn));
 for(const c of p.source_review_contracts){
  const peer=JSON.parse(I.controls[c.file].body);let value=peer;for(const s of c.source_selector)value=value[s];
  check("source_peer:"+c.module,peer.status.startsWith("PASS")&&same(value,p.sources[c.module].pin)&&same(pin(I.controls[c.file].body),c.pin));
 }
 check("source_peer_order",eq(p.source_review_contracts.map(c=>c.module),p.fresh_modules));
 const old=I.old_driver.split("\n"),newer=I.runner.split("\n"),groups=I.migration.whole_runner_forward_inverse.groups;
 function apply(lines,reverse){let out=[],pos=0;for(const g of groups){const at=reverse?g.new_line:g.old_line,from=reverse?g.new_lines:g.old_lines,to=reverse?g.old_lines:g.new_lines;if(!eq(lines.slice(at,at+from.length),from))throw Error("inverse group");out.push(...lines.slice(pos,at),...to);pos=at+from.length;}out.push(...lines.slice(pos));return out.join("\n");}
 check("whole_runner_forward",apply(old,false)===I.runner);check("whole_runner_inverse",apply(newer,true)===I.old_driver);
 const constants=[
 'resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))',
 'resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))',
 'resource.setrlimit(resource.RLIMIT_CORE,(0,0))',
 'proc=subprocess.Popen(argv,cwd=srcroot,env=env,stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)',
 'proc.wait(timeout=1200)','os.killpg(proc.pid,signal.SIGKILL)',
 'logbytes=logpath.read_bytes()','"sorryAx" not in text',
 'set(x["axioms"])<=set(p["allowed_axioms"])'
 ];
 for(const c of constants)check("preserved_execution:"+c,I.old_driver.includes(c)&&I.runner.includes(c));
 check("one_Popen_site",(I.runner.match(/subprocess\.Popen\(/g)||[]).length===1);
 check("preflight_no_Lean_invocation",!I.preflight.includes("Popen(")&&!I.preflight.includes("lean --version"));
 check("no_compiler_in_collector",!I.collector.includes("subprocess")&&!I.collector.includes("Popen("));
 check("raw_before_audit",I.runner.indexOf('put(run/(stem+"_raw_result.json")')<I.runner.indexOf('audit_rows='));
 check("parent_audit_guard",I.runner.includes('assert all(dep in passed')&&I.runner.includes('passed.add(module)'));
 check("fresh_stop_first_failure",I.runner.includes('print(text,flush=True);return 1'));
 check("finally_collection",I.runner.includes('finally:')&&I.runner.includes('collect_once(bundle,work)'));
 check("complete_stdout",I.runner.includes('stdout=log,stderr=subprocess.STDOUT')&&!I.runner.includes('[:8000]'));
 check("one_collection",I.collector.includes('"collection_started.json"')&&I.collector.includes('PREVIOUS_COLLECTION_INCOMPLETE_NO_RETRY'));
 check("partial_success_objects",I.collector.includes('audit["passed"] is True')&&I.collector.includes('raw["returncode"]==0'));
 check("bounded_envelope",I.collector.includes('MAX_ENVELOPE_BYTES=67108864')&&I.collector.includes('CHUNK_CHARS=12000')&&I.collector.includes('MAX_CHUNKS=8192'));
 check("envelope_exact_pins",I.collector.includes('envelope_pin=identity(envelope)')&&I.collector.includes('D64B_PHASE21_CHAIN_EVIDENCE_END'));
 check("no_original_endpoint_requests",![I.preflight,I.runner,I.collector].some(s=>/requests\.|urllib|https:\/\/api\.github|actions\/artifacts/.test(s)));
 check("no_environment_dump",![I.preflight,I.runner,I.collector].some(s=>/print\(os\.environ|dict\(os\.environ|os\.environ\.items/.test(s)));
 check("workflow_branch",I.workflow.includes('research/d64b-phase21-split-ci01')&&!I.workflow.includes('workflow_dispatch'));
 check("workflow_read_only",I.workflow.includes('contents: read')&&I.workflow.includes('persist-credentials: false')&&!I.workflow.includes('contents: write'));
 check("workflow_always_collector_artifact",(I.workflow.match(/if: always\(\)/g)||[]).length===2);
 check("workflow_no_rebuild",!I.workflow.includes('lake build')&&!I.workflow.includes('verify --'));
 check("pinned_toolchain",I.workflow.includes('elan toolchain install leanprover/lean4:v4.19.0'));
 check("no_entry_execution",p.execution_authorized===false&&p.compiler_invocations===0&&p.entry_ref_actions===0);
 return {schema:"d64b-portable-ci-author-metadata-comparison-v1",status:rows.every(r=>r.passed)?"PASS":"HOLD",checks_passed:rows.filter(r=>r.passed).length,checks_failed:rows.filter(r=>!r.passed),checks:rows,compiler_invocations:0,finite_predicate_evaluations:0,host_probes:0,ref_actions:0,qualification:"Pure metadata/body comparison only. No Python parser, compiler, decompression or target execution was invoked on the offline host."};
}