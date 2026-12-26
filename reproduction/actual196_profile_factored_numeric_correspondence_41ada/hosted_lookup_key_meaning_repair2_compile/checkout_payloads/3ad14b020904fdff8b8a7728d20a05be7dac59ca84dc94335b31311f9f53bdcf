function validateNumericOfficialFreezerSources(input,H) {
 const checks=[], named=[], schemas=[], pending=[];
 const check=(ok,name,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const source=input.freezer, parent=input.parent, d=input.derivation;
 check(H.sha256(parent)===d.parent_sha256&&H.sha256(source)===d.output_sha256,"exact freezer endpoints");
 let inverse=source;
 for(const e of [...d.edits].reverse()){
  check(H.sha256(inverse)===e.after_sha256,"inverse after "+e.index);
  for(const pos of [...e.result_positions].reverse()){
   check(inverse.slice(pos,pos+e.after.length)===e.after,"exact inverse span "+pos);
   inverse=inverse.slice(0,pos)+e.before+inverse.slice(pos+e.after.length);
  }
  check(H.sha256(inverse)===e.before_sha256,"inverse before "+e.index);
 }
 check(inverse===parent&&d.exact_inverse===true,"exact parent inverse");
 function span(s,name){
  const start=s.indexOf("def "+name+"(");check(start>=0,"function exists "+name);
  const tail=s.slice(start);const end=tail.slice(1).search(/\n(?:def |class )/);
  return end<0?tail:tail.slice(0,end+1);
 }
 const functions=[];
 for(const name of ["need","sha","load","dumped","write","imports","accepted_primary_view"]){
  const a=span(source,name),b=span(parent,name);check(a===b,"unchanged function "+name);
  functions.push({name,bytes:H.bytes(a).length,sha256:H.sha256(a)});
 }
 const values={}, paths={};
 for(const line of source.split("\n")){
  let m=line.match(/^([A-Z_]+) = '([^']*)'$/);if(m)values[m[1]]=m[2];
  m=line.match(/^([A-Z_]+) = Path\('([^']*)'\)$/);if(m)paths[m[1]]=m[2];
  m=line.match(/^([A-Z_]+) = ([A-Z_]+) \/ '([^']*)'$/);if(m&&paths[m[2]])paths[m[1]]=paths[m[2]]+"/"+m[3];
 }
 const known=new Map(input.original_inputs.protected_files.map(r=>[r.path,r.sha256]));
 for(const r of input.parent_named_inputs)if(!r.path.includes("/profile_localized_compact_separator/"))known.set(r.path,r.actual);
 for(const r of input.aliases)known.set(r.path,r.sha256);
 for(const [name,text]of Object.entries(input.packet_files))known.set(paths.G+"/"+name,H.sha256(text));
 for(const r of input.scope_files)known.set(paths.G+"/history/accepted_scope_preparation/"+r.path,r.sha256);
 const region=source.slice(source.indexOf("    for path, pin in ["),source.indexOf("        need(sha(path) == pin"));
 const rx=/\(([A-Z_]+) \/ '([^']+)', ([A-Z_]+|'[a-f0-9]{64}')\)/g;
 for(const m of region.matchAll(rx)){
  const path=paths[m[1]]+"/"+m[2], expected=m[3].startsWith("'")?m[3].slice(1,-1):values[m[3]];
  if(m[3]==="SCOPE_REVIEW"&&expected===undefined){pending.push({path,reason:"actual independent scope review remains unbound"});continue;}
  const actual=known.get(path);check(actual===expected,"named input "+path,{expected,actual});
  named.push({path,expected,actual,pass:true});
 }
 check(named.length+pending.length===36,"all 36 literal pinned inputs accounted");
 check(source.indexOf("need(isinstance(SCOPE_REVIEW")<source.indexOf("need(not (G / 'plan.json')"),"review refusal before filesystem reads");
 const data={cr:input.receipt,spec:input.endpoint,inventory:input.inventory,original_report:input.report,compiled_review:input.primary,original_diagnostics:input.diagnostics,preserved:input.custody,contracts:input.contracts,original_inputs:input.original_inputs,failed:input.contracts.original_failed_compile,previous:input.primary.previous_failed_compile,failed_primary:input.failed_primary,failed_receipt:input.failed_receipt};
 if(input.scope_review)data.scope_review=input.scope_review;
 for(const [variable,value]of Object.entries(data)){
  const re=new RegExp("\\b"+variable+"((?:\\['[^']+'\\])+)", "g");
  const seen=new Set();
  for(const m of source.matchAll(re)){
   const keys=[...m[1].matchAll(/\['([^']+)'\]/g)].map(x=>x[1]),label=variable+m[1];
   if(seen.has(label))continue;seen.add(label);let current=value;
   for(const key of keys){check(current!==null&&typeof current==="object"&&Object.prototype.hasOwnProperty.call(current,key),"actual schema "+label);current=current[key];}
   schemas.push({variable,keys,present:true});
  }
 }

 const {primary:p,receipt:r,report:q,inventory:inv,endpoint:ep,custody:c,original_inputs:inputs}=input;
 check(p.schema==="p196-numeric-repair1-original-strict-compilation-root-acceptance-v1"&&p.status==="ROOT_ACCEPTED_ORIGINAL_STRICT_COMPILATION_OFFICIAL_PENDING","genuine Root strict-only schema");
 check(p.source_commit==="4b9d18f65e7d5fba877bb2990693ba3191549a73"&&p.run_id===51857553506&&p.job_id===160324699064&&p.attempt===1,"actual original identity");
 check(p.module===ep.module&&p.source.sha256===ep.source_sha256&&ep.source_bytes===12883&&ep.endpoint_count===6,"exact source and six endpoints");
 check(ep.module_count===1&&equal(ep.endpoints,ep.qualified_endpoints)&&equal(p.endpoint_compiler_evidence.map(x=>x.endpoint),ep.endpoints),"ordered original endpoint evidence");
 const shorts=["negative_id_is_signed_negation","numeric_clause_length","numeric_clause_iff","checked_certificate_unreachable","checked_numeric_clause_valid","numeric_clause_rejects_reference"];
 check(equal(ep.endpoints,shorts.map(x=>ep.namespace+"."+x)),"six qualified endpoint names");
 check(p.endpoint_compiler_evidence[0].axioms.length===0,"genuine axiom-free first endpoint");
 for(const row of p.endpoint_compiler_evidence)check(row.axioms.every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"original accepted compiler axiom set "+row.endpoint);
 check(r.status==="COMPILER_SUCCESS"&&r.returncode===0&&r.source_sha256===p.source.sha256&&r.object_sha256===p.object.sha256&&r.object_bytes===391976,"same genuine repaired-source object");
 check(H.sha256(input.receipt_raw)===p.compile_receipt.sha256&&H.sha256(input.report_raw)===p.compiled_only_report.sha256,"original raw receipt and report hashes");
 check(r.harness_sha256===H.sha256(input.harness)&&r.compiler_sha256===p.compiler_sha256&&r.compiler_log_sha256===p.compiler_log.sha256,"original strict tool identities");
 check(r.virtual_memory_limit_bytes===8589934592&&r.timeout_seconds===60&&r.official_replay===false&&r.old_import_build===false,"original strict limits and no official replay");
 check(q.schema==="p196-profile-compact-numeric-clause-hosted-compiled-only-v1"&&q.status==="COMPILED_ONLY_OFFICIAL_PENDING"&&q.source_commit===p.source_commit&&q.run_id===p.run_id,"original compiled-only report");
 check(q.original_source_boundary==="ORIGINAL_FAILED_SOURCE_AND_FOUR_EDIT_REPAIR_PRESERVED","explicit repaired-source history");
 check(q.source_sha256===p.source.sha256&&q.object_sha256===p.object.sha256&&q.compile_receipt_sha256===p.compile_receipt.sha256&&q.actual_compile_protection_entries===1812,"report original identities");
 check(p.actual_new_target_compilations===1&&q.new_target_compilations===1&&q.compile_helper_invocations===1,"one repaired-source compile");
 check(p.old_import_compiles===0&&p.old_proof_replays===0&&p.official_kernel_replays===0&&p.fresh_imported_endpoint_audits===0&&!p.full_kernel_acceptance,"original zero official/proof replay");
 check(equal(p.required_official_scope,{same_object:true,kernel_replays:1,fresh_endpoint_audits:6,source_recompile:false}),"one same-object replay and six audits still pending");
 const expectedMap={};for(const row of inputs.protected_files){check(!(row.path in expectedMap),"unique original protected path "+row.path);expectedMap[row.path]=row.sha256;}
 check(Object.keys(expectedMap).length===1811,"all original1811 paths");
 const sourcePath="/workspace/scratch/41adaf5a294f/anchored_successor_normalization/native/lean/"+ep.module.replaceAll(".","/")+".lean";expectedMap[sourcePath]=p.source.sha256;
 check(Object.keys(expectedMap).length===1812&&equal(expectedMap,r.protected_inputs_before)&&equal(expectedMap,r.protected_inputs_after)&&r.protected_inputs_unchanged===true,"exact original1812 before-after maps");
 const accepted={...input.compact_primary.accepted_module_pins};
 check(Object.keys(accepted).length===84&&input.compact_primary.modules.length===1,"genuine Compact accepted84");
 const cp=input.compact_primary.modules[0];check(!(cp.module in accepted),"Compact pair disjoint");accepted[cp.module]={source:cp.source_sha256,object:cp.object_sha256};
 check(inv.accepted_dependency_modules===85&&inv.prospective_total_module_closure===86&&inv.modules.length===85,"actual85 import inventory");
 const graph={};for(const row of inv.modules){
  check(equal(accepted[row.module],{source:row.source_sha256,object:row.object_sha256}),"exact accepted source/object pair "+row.module);
  check(r.protected_inputs_before["/workspace/scratch/41adaf5a294f/"+row.source]===row.source_sha256&&r.protected_inputs_before["/workspace/scratch/41adaf5a294f/"+row.object]===row.object_sha256,"original compile pair protection "+row.module);
  graph[row.module]=row.direct_p196_imports;
 }
 graph[ep.module]=ep.direct_imports;const reach=new Set(),todo=[ep.module];while(todo.length){const m=todo.pop();if(reach.has(m))continue;check(m in graph,"closed import graph "+m);reach.add(m);todo.push(...graph[m]);}
 check(reach.size===86&&Object.keys(graph).every(x=>reach.has(x)),"exact86 transitive closure");
 check(equal(ep.direct_imports,["P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator"]),"no pending family theorem import");
 check(equal(q.complete_closure,{...accepted,[ep.module]:{source:p.source.sha256,object:p.object.sha256}}),"raw reported full closure");
 check(c.schema==="p196-numeric-repair1-original-compile-custody-manifest-v1"&&c.files.length===27&&input.custody_rows.length===28,"all original28 custody files");
 check(input.root_checks.length===201&&input.root_checks.every(x=>x.pass===true),"all genuine201 Root checks");
 check(p.decoded_frames===1319&&p.decoded_original_bodies===20&&p.original_log_acquisitions===1&&p.original_decoder_invocations===1&&p.artifact_downloads===0&&p.archive_reads===0,"actual once-only stdout custody");
 check(input.diagnostics.frames===1319&&input.diagnostics.records.length===23&&input.diagnostics.records.filter(x=>x.status==="EXACT_RAW_BYTES").length===20,"original23 diagnostic roles");
 const byRole=new Map(c.files.filter(x=>x.path.startsWith("original/")).map(x=>[x.path.split("/")[1].split(".")[0],x]));
 for(const row of input.diagnostics.records){if(row.status==="EXACT_RAW_BYTES"){const found=byRole.get(row.role);check(found&&found.sha256===row.sha256&&found.bytes===row.bytes,"exact original body "+row.role);}else check(row.status==="ABSENT_FROM_THIS_EXECUTION","honest original absent role "+row.role);}
 check(input.phase_manifest.schema==="p196-hosted-profile-compact-numeric-clause-source-manifest-v1"&&input.phase_manifest.source_sha256===p.source.sha256&&input.phase_manifest.source_bytes===12883&&input.phase_manifest.files.length===123,"actual repaired phase schema");
 check(!source.includes("original_manifest['accepted_dependencies']")&&!source.includes("original_manifest['target_closure']")&&!source.includes("original_manifest['module']"),"no invented phase fields");
 check(input.source_rows.length===127&&input.math_rows.length===70&&input.scope_files.length===22,"all retained source descriptors");
 for(const row of [...input.source_rows,...input.math_rows,...input.scope_files,...input.custody_rows])check(/^[a-f0-9]{40}$/.test(row.git_blob)&&/^[a-f0-9]{64}$/.test(row.sha256)&&Number.isSafeInteger(row.bytes)&&row.bytes>=0,"typed exact descriptor "+row.path);
 check(p.previous_failed_compile.same_source_retried===false&&input.failed_primary.actual_compiler_calls===1&&input.failed_primary.actual_status==="COMPILER_ERROR"&&input.failed_receipt.returncode===1&&input.failed_primary.theorem_acceptance===false,"original failed-source compilation remains failure");
 check(input.contracts.original_failed_compile.roles.source.sha256===p.previous_failed_compile.source_sha256&&input.contracts.original_failed_compile.roles.source.sha256!==p.source.sha256,"different original and repaired sources");
 check(source.includes("'global_target_compile_ordinal': 2")&&source.includes("'previous_failed_compile': previous")&&source.includes("failed_receipt['protected_inputs_before'] == failed_receipt['protected_inputs_after']"),"explicit two-source history retained and guarded");
 const fresh="/workspace/scratch/41adaf5a294f/profile_compact_numeric_clause/repair1_first_compile/hosted_official_runtime";
 check(!Object.keys(expectedMap).some(x=>x===fresh||x.startsWith(fresh+"/")),"fresh runtime disjoint from original inputs");
 check(input.aliases.some(x=>x.path.endsWith("/repair1_first_compile/hosted_runtime/NATIVE_RUNTIME_READY.json")&&x.sha256==="940a9677bd621ee4ad28ce78038628c0a9bb2c1e057236ed7b04a46b14260594"&&x.bytes===4083),"original READY retained");
 check(source.includes("with path.open('xb')")&&source.includes("not (G / 'plan.json').exists()")&&source.includes("not (G / 'invocations').exists()"),"exclusive outputs and repeat refusal");
 check(source.includes("len(matches) == 1")&&source.includes("source.stat().st_size == 12883")&&source.includes("obj.stat().st_size == OBJECT_BYTES"),"unique same source/object checks");
 return {schema:"p196-numeric-official-freezer-source-metadata-validation-v1",status:pending.length?"PASS_SOURCE_METADATA_SCOPE_REVIEW_PENDING":"PASS_SOURCE_METADATA",checks,failures:[],named_inputs:named,pending_inputs:pending,actual_schema_keys:schemas,unchanged_functions:functions,subject_program_calls:0,AST_parses:0,original_log_calls:0,original_archive_calls:0,proof_calls:0};
}
