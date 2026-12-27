function checkSelectiveHostedAdapter(I,H){
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const rows=[],failures=[],same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const ck=(label,ok)=>{const q={label,pass:!!ok};rows.push(q);if(!ok)failures.push(q);};
 const fixed=JSON.parse(I.source.split("FIXED = json.loads(r'''")[1].split("''')")[0]);
 const a=I.original_basis,r=I.reference,c=I.current,g=I.group,m=I.master,p=I.original_caller,d=I.dependencies,selected=fixed.selected_modules,added=new Set(selected);
 const block=s=>s.slice(s.indexOf("    for group in c['accepted_after322_groups']:\n"),s.indexOf("    assert set(recovered) == ADDED",s.indexOf("    for group in c['accepted_after322_groups']:\n")));
 ck("validator-complete-byte-identity",block(I.source)===block(I.baseline_wrapper));
 ck("validator8534-sha",H.pinText(block(I.source)).bytes===8534&&H.pinText(block(I.source)).sha256===fixed.validator_sha256);
 ck("source-pin",same(H.pinText(I.source),I.source_identity));
 ck("inert-plan",I.plan.status==="UNBOUND_PENDING_ACTUAL_REMAINING2_CONTEXT"&&I.plan.current_basis_context===null&&I.plan.final_selected_context===null&&I.plan.native_guard===null&&I.plan.independent_controls_peer===null);
 for(const [k,v] of Object.entries(fixed.pins))ck("fixed-pin:"+k,same(v,Object.fromEntries(["blob","sha256","bytes"].map(t=>[t,I.plan[k][t]]))));
 ck("fixed-run",same(fixed.original_run,I.plan.original_run)&&same(fixed.original_run,I.handoff.run));
 ck("fixed-receipt",fixed.original_receipt===I.plan.original_receipt&&fixed.original_receipt===I.handoff.receipt_commit);
 for(const [n,x,u,v] of [["original",a,356,892],["reference",r,358,896],["current",c,384,948]])ck(n+"-counts",x.module_count===u&&x.file_count===v&&Object.keys(x.modules).length===u&&Object.keys(x.files).length===v);
 ck("384-adopted",I.root_adoption.status==="PASS_ACTUAL384_948_COPY_READY");
 ck("reference-module-set",same(Object.keys(r.modules).sort(),[...Object.keys(a.modules),...selected].sort()));
 ck("current-excludes-selected",selected.every(x=>!(x in c.modules)));
 for(const [n,v] of Object.entries(a.modules))ck("reference-old-module:"+n,same(v,r.modules[n]));
 for(const [n,v] of Object.entries(a.files))ck("reference-old-file:"+n,same(v,r.files[n]));
 ck("master-original-basis",same(m.modules,a.modules)&&same(p.modules,a.modules));
 ck("master-original-manifest",m.manifest_sha256===I.original_caller_identity.sha256&&m.manifest_sha256===g.records["source_pins.json"].sha256);
 ck("master-status-order",m.status==="passed"&&same(m.completed_targets,selected)&&same(m.target_order,selected)&&same(p.target_order,selected));
 ck("group-selected-complete",same(g.modules,selected)&&same(g.original_target_order,selected)&&same(g.original_completed_targets,selected)&&g.original_dependency_count===356&&g.original_master_status==="passed"&&g.original_object_acquisitions_closed===true);
 ck("group-no-failed-suffix",g.failed_target===null&&same(g.unaccepted_targets,[])&&same(g.blocked_targets,[]));
 ck("group-output",g.original_output===fixed.original_output);
 ck("full-closed-two-eight",I.full.status==="PASS_ORIGINAL_TWO_TARGET_EIGHT_ENDPOINTS_COPY_READY"&&same(I.full.completed_targets,selected)&&I.full.accepted_endpoint_audits===8&&same(I.full.failed_targets,[])&&same(I.full.blocked_targets,[]));
 ck("byte-closed-one-two-two",I.byte.status==="PASS_ORIGINAL_TWO_TARGET_BYTES_CLOSED"&&I.byte.all_budgets_closed&&I.byte.original_log_requests===1&&I.byte.original_carrier_requests===2&&I.byte.original_decode_invocations===2);
 ck("no-old-original-or-proof",I.byte.old_objects_acquired===0&&I.byte.old_objects_decoded===0&&I.byte.intake_compiler_calls===0&&I.byte.intake_replay_calls===0&&I.byte.intake_query_calls===0);
 for(const [n,doc] of [["full",I.full],["byte",I.byte]])for(const [k,v] of Object.entries({run_id:fixed.original_run.id,job_id:fixed.original_run.job_id,run_attempt:1,source_commit:fixed.original_run.head,receipt_commit:fixed.original_receipt}))ck(n+":"+k,doc[k]===v);

 const pending=[...selected],closure=new Set(),core=new Set(),edges=[];
 while(pending.length){const n=pending.pop();for(const im of r.modules[n].imports){edges.push([n,im]);if(!im.startsWith("P196.")){core.add(im);continue;}ck("closure-known:"+n+"->"+im,!!r.modules[im]);if(!added.has(im)&&!closure.has(im)){closure.add(im);pending.push(im);}else if(added.has(im)&&im!==n)ck("selected-topology:"+n+"->"+im,selected.indexOf(im)<selected.indexOf(n));}}
 ck("dependency-count120",closure.size===120&&d.dependency_count===120&&Object.keys(d.modules).length===120);
 ck("dependency-order",same([...closure].sort(),d.dependency_order));
 ck("dependency-core",same([...core].sort(),d.core_imports));
 const depFiles={};
 for(const n of [...closure].sort()){
  ck("actual-dependency-record:"+n,same(a.modules[n],r.modules[n])&&same(a.modules[n],c.modules[n])&&same(a.modules[n],d.modules[n]));
  for(const k of ["source","object"]){const path=a.modules[n][k];depFiles[path]=a.files[path];ck("actual-dependency-file:"+path,same(a.files[path],r.files[path])&&same(a.files[path],c.files[path])&&same(a.files[path],d.files[path]));ck("dependency-hash:"+path,a.files[path].sha256===a.modules[n][k+"_sha256"]);}
 }
 ck("dependency-file-set240",Object.keys(depFiles).length===240&&same(depFiles,d.files));
 const expectedFiles={...a.files};
 selected.forEach((n,i)=>{
  const row=r.modules[n],t=m.targets[n],b=p.targets[n],pair=g.pairs[n],e=I.byte.entries[i];
  ck("selected-not-original:"+n,!(n in a.modules));
  ck("selected-status:"+n,t.status==="passed"&&t.stage==="complete");
  ck("selected-source:"+n,row.source_sha256===t.source_sha256&&row.source_sha256===b.source_sha256&&same(H.pinText(I.selected_sources[i]),{blob:pair.source.blob,sha256:pair.source.sha256,bytes:pair.source.bytes}));
  ck("selected-imports:"+n,same([...I.selected_sources[i].matchAll(/^\s*import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),row.imports)&&same(row.imports,b.imports));
  ck("selected-object:"+n,row.object_sha256===t.object_sha256&&row.object_sha256===pair.object_sha256&&row.object_bytes===pair.object_bytes);
  ck("selected-provenance:"+n,row.provenance.master_sha256===g.master_sha256&&row.provenance.target_sha256===g.records["target-"+i+".json"].sha256&&row.provenance.source_commit===g.original_source_commit&&row.provenance.receipt_commit===g.original_receipt_commit&&same(row.provenance.selector,["targets",n]));
  ck("selected-byte:"+n,e.index===i&&e.module===n&&e.status==="PASS"&&e.original_carrier_requests===1&&e.original_decode_invocations===1&&same(e.object,{sha256:row.object_sha256,bytes:row.object_bytes}));
  ck("selected-carrier:"+n,same(e.carrier,pair.encoded_object));
  for(const k of ["source","object"]){ck("selected-file:"+n+":"+k,same(r.files[row[k]],{sha256:row[k+"_sha256"],bytes:row[k+"_bytes"]})&&!(row[k] in expectedFiles));expectedFiles[row[k]]=r.files[row[k]];}
  for(const [k,prefix] of [["build","strict-build-"],["replay","official-same-object-replay-"],["endpoint_audit","audit-imported-endpoints-"]]){
   const x=t[k],root=g.original_output;
   ck("original-status:"+n+":"+k,x.exit_code===0&&x.status==="passed"&&x.wall_timeout===false);
   ck("original-limits:"+n+":"+k,x.cpu_limit_seconds===1200&&x.wall_limit_seconds===1210&&x.address_space_limit_bytes===8*1024**3&&x.LEAN_NUM_THREADS==="1"&&x.cpu_affinity.length===1);
   ck("original-paths:"+n+":"+k,x.cwd===root+"/payload/sources"&&x.LEAN_PATH===root+"/payload/lib"&&x.log===root+"/"+prefix+i+".log");
   const cmd=k==="build"?[m.compiler,"-j1","-DwarningAsError=true","-o",t.object,t.source]:k==="replay"?[m.checker,n]:[m.compiler,"-j1","-DwarningAsError=true",root+"/AuditTarget"+i+".lean"];
   ck("original-command:"+n+":"+k,same(cmd,x.command));ck("original-master-action:"+n+":"+k,m.actions.some(a=>same(a,x)));
  }
  ck("selected-axioms:"+n,same(t.axioms,row.provenance.axioms));
 });
 ck("reference-exact-file-union",same(expectedFiles,r.files));
 for(const [n,q] of Object.entries(g.records))ck("record-flat-pin:"+n,typeof q.path==="string"&&typeof q.sha256==="string"&&Number.isInteger(q.bytes)&&q.bytes>=0&&q.bytes<=32*1024**2);
 g.evidence.forEach((q,i)=>ck("evidence-flat-pin:"+i,typeof q.path==="string"&&typeof q.sha256==="string"&&Number.isInteger(q.bytes)&&q.bytes>=0&&q.bytes<=32*1024**2));

 [
  "assert plan['status'] == 'BOUND_FOR_FRESH_COPY_ONLY_NATIVE'","assert plan['native_guard'] and plan['independent_controls_peer']",
  "assert caller['public_files'][pin['path']] == {'sha256': pin['sha256'], 'bytes': pin['bytes']}",
  "assert set(merged) == set(current) | {'selected_hosted_dual_addition'}",
  "assert merged['modules'] == expected_modules","assert merged['files'] == expected_files","assert caller['modules'] == expected_modules",
  "assert row == ctx['modules'][module] == current['modules'][module] == compatibility['modules'][module]",
  "assert pin == ctx['files'][name] == current['files'][name] == compatibility['files'][name]",
  "stream.read(OBJECT_LIMIT + 1)","write_new_json(out, 'selected-hosted-dual2-copy-entered.json', entered)",
  "write_new_json(out, 'selected-hosted-dual2-copy-result.json', result)","write_new_json(out, 'selected-hosted-dual2-copy-failure.json', failure)",
  "run_name='unchanged_selected_hosted_accepted_validator'","'partial_files_preserved': True, 'retry_permitted': False"
 ].forEach((x,i)=>ck("required-control:"+i,I.source.includes(x)));
 ck("reservation-before-copy",I.source.indexOf("write_new_json(out, 'selected-hosted-dual2-copy-entered.json'")<I.source.indexOf("recovered, original_contexts = validate_and_copy_original("));
 ck("guard-fsync",I.source.includes("os.fsync(stream.fileno())")&&I.source.includes("path.open('x'"));
 ck("no-process-network-invocation",!/\b(?:subprocess|urllib|requests|socket|Popen|check_call|check_output)\b|\bos\.(?:system|exec\w*|spawn\w*)\s*\(/.test(I.source));
 ck("no-top-level-body-invocation",!/^restore_selected_hosted_dual\(|^validate_and_copy_original\(/m.test(I.source));
 ck("publisher-main-guard",/if __name__ == ['"]__main__['"]/.test(I.publication_helper));
 ck("local-qualifications-retained",["Query22C0HighPairScalar","Query22C0HighPairEleventhScalar"].every(n=>!!c.modules[n]));
 return{schema:"p196.selective-hosted-dual2-source-metadata-checks.v1",status:failures.length?"FAIL":"PASS_METADATA_SOURCE_ONLY",check_count:rows.length,failures,rows,closure:[...closure].sort(),edges,operations:{helper:0,original_acquisitions:0,decode:0,compiler:0,replay:0,audit:0,ref:0},qualification:"Fresh pure-JavaScript metadata and exact-source inspection only. No Python AST or helper invocation. Historical pre-reset2022 checks are not counted."};
}