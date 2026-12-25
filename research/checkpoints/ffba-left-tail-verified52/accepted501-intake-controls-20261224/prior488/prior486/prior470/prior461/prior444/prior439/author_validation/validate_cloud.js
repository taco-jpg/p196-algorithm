function validate439(x, sha256, utf8) {
  const checks=[];
  function check(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
  function sort(v){return Array.isArray(v)?v.map(sort):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])])):v;}
  const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b));
  function pin(n,t,p){check(n+" hash",sha256(t)===p.sha256);check(n+" bytes",utf8(t).length===p.bytes);}
  const c=x.config,core=x.core,old=x.old_core,g=x.gate,m=x.manifest,t=x.tree,r=x.source_review;
  check("scope",c.schema==="p196-exact439-original-cohort-bindings/v1"&&c.cohort.label==="completion29");
  check("identity",c.run===51744705349&&c.job===159963522560&&c.source_commit==="464b6e8c81be46b9ff41dd1fa865d95deb4fd440");
  check("artifact",eq(c.artifact,{id:17834065800,bytes:339026645,sha256:"9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d"}));
  check("prior647",Object.keys(c.prior426_files).length===647&&x.prior_files.length===647);
  for(const f of x.prior_files)check("prior "+f.relative_path,eq(c.prior426_files[f.relative_path],{sha256:f.sha256,bytes:f.bytes}));
  check("history3715",Object.keys(c.prior_history_members).length===3715&&eq(c.prior_history_members,x.prior_history));
  check("aliases302",Object.keys(c.cohort.files).length===302);
  for(const [n,p]of Object.entries(c.cohort.files))check("member "+n,eq(x.current[p.member],{sha256:p.sha256,bytes:p.bytes}));
  check("inventory6310",x.inventory.length===6310&&new Set(x.inventory.map(v=>v.path)).size===6310);
  for(const f of x.original_receipts){pin("receipt "+f.relative_path,f.text,f);check("original "+f.relative_path,eq(x.current[f.relative_path],{sha256:f.sha256,bytes:f.bytes}));}
  check("23originals",x.original_receipts.length===23);
  check("core439/order426",core.pairs.length===439&&old.pairs.length===426&&eq(core.pairs.slice(0,426),old.pairs));
  const map=new Map(core.pairs.map(v=>[v.module,v])),root=new Map(x.root_expected.map(v=>[v.module,v]));
  check("Root439keyed",map.size===439&&root.size===439&&[...map].every(([n,v])=>eq(v,root.get(n))));
  const seen=new Set();
  for(const v of core.pairs){check("imports "+v.module,v.imports.every(d=>!d.startsWith("P196.")||seen.has(d)));seen.add(v.module);}
  check("source27/52",m.new_module_count===27&&m.endpoint_audit_count===52&&m.total_module_count===453&&m.targets.length===27);
  check("scope/context",eq(c.source_scope,m.scope)&&eq(c.accepted_context,m.accepted_context)&&eq(r.scope,m.scope)&&eq(r.accepted_context,m.accepted_context));
  check("projection",eq(r.source_bindings,m.targets.map(v=>Object.assign(Object.fromEntries(["module","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,v[k]])),{scope:v.provenance.scope}))));
  check("tree256",t.status==="ALL256_EXACT_ACTUAL_TREE_BINDINGS_PASS"&&t.frozen_file_count===256&&t.frozen_utf8_bytes===2284072&&t.new_registry_roots===3&&t.accepted_direct_dependencies===12);
  for(const v of t.actual_tree_file_readbacks)check("tree "+v.relative_path,v.path===t.source_prefix+"/"+v.relative_path&&v.sha256===v.source_sha256&&v.git_blob===v.git_blob_sha&&eq(x.current["published_sources/"+v.relative_path],{sha256:v.sha256,bytes:v.utf8_bytes}));
  const inverse=JSON.parse(JSON.stringify(t));
  for(const k of ["original_binding_sha256","original_binding_git_blob","binding_interface_revision","transport_note"])delete inverse[k];
  for(const v of inverse.actual_tree_file_readbacks){v.path=v.relative_path;delete v.relative_path;delete v.source_sha256;delete v.git_blob_sha;}
  check("original binding inverse",eq(inverse,x.original_source_binding));
  check("gate",g.status==="FAILED_INDIVIDUAL_RESULTS_PRESERVED"&&g.accepted_object_pairs_unchanged===426&&g.accepted_dependency_compilations_in_this_gate===0&&g.accepted_dependency_replays===0&&g.new_objects_checked===13&&g.endpoint_audits_checked===24);
  const passed=[],failed=[],blocked=[],a=new Set(old.pairs.map(v=>v.module));let eps=0;
  for(let i=0;i<m.targets.length;i++){
    const v=m.targets[i],b=g.targets[i],missing=v.imports.filter(d=>d.startsWith("P196.")&&!a.has(d));
    check("target "+v.module,["module","source_sha256","endpoints"].every(k=>eq(v[k],b[k])));
    if(b.status==="PASSED"){
      check("pass imports "+v.module,missing.length===0);passed.push(v.module);a.add(v.module);eps+=v.endpoints.length;
      check("tuple "+v.module,eq(map.get(v.module),{module:v.module,source_sha256:v.source_sha256,object_sha256:b.object_sha256,imports:v.imports}));
      check("receipt binding "+v.module,eq(c.new_original_tuple_receipts[passed.length-1],{module:v.module,source_sha256:v.source_sha256,source_utf8_bytes:v.source_utf8_bytes,imports:v.imports,endpoints:v.endpoints,object_sha256:b.object_sha256,receipt_sha256:b.builder_receipt_sha256,imported_audit_log_sha256:b.imported_endpoint_audit.log_sha256}));
    }else if(b.status==="FAILED_NOT_ACCEPTED"){check("fail imports "+v.module,missing.length===0);failed.push(v.module);}
    else{check("blocked "+v.module,b.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"&&missing.length>0&&eq(b.missing_imports,missing));blocked.push(v.module);}
  }
  check("partition",passed.length===13&&eps===24&&failed.length===5&&blocked.length===9&&eq(passed,c.cohort.passed)&&eq(failed,c.cohort.failed)&&eq(blocked,c.cohort.blocked));
  check("excluded",failed.concat(blocked).every(n=>!map.has(n)));
  check("bindings",eq(x.bindings.accepted_new_modules,passed)&&eq(x.bindings.failed_modules,failed)&&eq(x.bindings.blocked_modules,blocked));
  check("direct12",m.accepted_direct_dependencies.length===12&&m.accepted_direct_dependencies.every(v=>eq(v,map.get(v.module))));
  for(const f of x.controls)pin("control "+f.relative_path,f.text,x.current["published_controls/"+f.relative_path]);
  pin("workflow",x.workflow,x.current["published_controls/workflow.yml.txt"]);
  for(const f of x.peer_files)pin("peer "+f.relative_path,f.text,{sha256:f.sha256,bytes:f.utf8_bytes});
  check("peer history",x.controls.length===27&&x.peer_files.length===27&&Object.keys(c.supplemental_git_files).length===28&&eq(c.peer_review_contract,x.peer_review)&&x.peer_review.review_context.python_ast_executed===false);
  check("recovery",x.recovery.status==="PASS_EXACT_ORIGINAL_ARCHIVE_METADATA_RECOVERY_ONLY"&&x.recovery.zip_members===6310&&x.recovery.prior_history_members===3715&&x.recovery.current_metadata_members===1060&&x.recovery.expected_published_files_matched===931&&x.recovery.stdout_receipts_matched===23);
  check("recovery zero proof/object/intake",["accepted_rows_calls","checker_calls","compiler_calls","intake_calls","numeric_queries","object_member_reads","prepare_calls","read_intake_calls"].every(k=>x.recovery[k]===0));
  return {schema:"p196-accepted439-author-cloud-data-validation/v1",status:"PASS_CLOUD_TEXT_AND_METADATA_BINDINGS_RUNTIME_PENDING",check_count:checks.length,accepted_pairs:439,old_pairs_unchanged:426,new_original_passes:13,new_original_imported_audits:24,prior_controls:647,prior_history_records:3715,cohort_aliases:302,python_ast_executed:false,adapter_imported:false,accepted_rows_calls:0,intake_fields_calls:0,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,object_reads:0,additional_archive_downloads:0,assertions:checks};
}
