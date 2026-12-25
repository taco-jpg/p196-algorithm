function reviewNumericElaborationRepair(input,H,U){
 const checks=[];function need(ok,name){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
 const {oldSource,source,derivation:d,manifest,treeRows,originalManifest,endpointPlan,originalEndpointPlan,inventory,semantic,originalSemantic,failure,compilerLog,api}=input;
 need(H(oldSource)==='522b592e118dbf29f8a4dec665438206a4f59e3d3e9794cb4b3cf0a83a3b9a55'&&U(oldSource).length===12766,'Exact original failed source');
 need(H(source)==='396c21e61a45a61dd83653d2dac86168980e19267f67b09e250a467e86b42848'&&U(source).length===12883,'Exact proposed repaired source');
 need(d.operations===4&&d.substitutions===4&&d.edits.length===4,'Exactly four repair operations');
 let forward=oldSource;
 for(const [i,e] of d.edits.entries()){
   need(H(forward)===e.before_sha256,'Operation '+i+' before hash');
   need(forward.split(e.old).length-1===1&&forward.indexOf(e.old)===e.position_before,'Operation '+i+' unique original anchor');
   forward=forward.replace(e.old,e.new);
   need(H(forward)===e.after_sha256&&forward.indexOf(e.new)===e.position_after,'Operation '+i+' after hash and position');
 }
 need(forward===source,'Exact complete forward text');
 let inverse=source;for(const [i,e] of [...d.edits].reverse().entries()){need(inverse.split(e.new).length-1===1,'Unique inverse anchor '+i);inverse=inverse.replace(e.new,e.old);}
 need(inverse===oldSource,'Exact complete inverse text');
 const publicNames=s=>[...s.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
 need(JSON.stringify(publicNames(source))===JSON.stringify(d.public_endpoint_names)&&d.public_endpoint_names.length===6,'Exact six public endpoint names');
 need(JSON.stringify(publicNames(source))===JSON.stringify(publicNames(oldSource)),'No added or omitted public theorem');
 for(const n of d.public_endpoint_names){
   function statement(s){const r=new RegExp('^theorem '+n+'\\b','m');const match=r.exec(s);need(!!match,'Public declaration '+n);const end=s.indexOf(':= by',match.index);need(end>match.index,'Proof boundary '+n);return s.slice(match.index,end);}
   need(statement(source)===statement(oldSource),'Exact public statement and hypotheses '+n);
 }
 const importLines=s=>s.split('\n').filter(x=>x.startsWith('import '));
 need(JSON.stringify(importLines(source))===JSON.stringify(importLines(oldSource))&&importLines(source).length===1,'Exact unchanged import lines');
 need(importLines(source)[0]==='import P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator','Accepted Compact direct import only');
 need(!/^(?:axiom|constant|opaque|unsafe|partial)\b/m.test(source)&&!/^\s*(?:sorry|admit)\b/m.test(source),'No new unchecked declaration or sorry/admit source');
 need(source.includes('  positive : ∀ key, 0 < value key')&&oldSource.includes('  positive : ∀ key, 0 < value key'),'Positive-ID field unchanged');
 need(d.edits[0].old==='  injective : Function.Injective value'&&d.edits[0].new==='  injective : ∀ key1 key2, value key1 = value key2 → key1 = key2','Intended injectivity proposition made explicit');
 need(source.includes('List.mem_cons.mpr (Or.inl rfl)')&&source.includes('by unfold numericClause; exact List.mem_cons.mpr (Or.inl rfl)'),'Head membership uses the explicit cons constructor');
 need(source.includes('rw [pivotKey, bool_false_iff_not_true, hinterpretation.rc_atom]'),'Rc interpretation rewrite explicitly exposes NativeKey.rc');
 need(source.includes('simpa only [cell, decide_eq_true_eq] using pivot.1.property'),'Decide equality used by rewriting with canonical pivot property');
 need(api.includes("exact (ReachDepth.vertices N).filter (fun c => decide (profileRep c.1 = c.1))"),'Accepted rcCandidates filter API');
 need(api.includes('simp only [rcCandidates, List.mem_filter, decide_eq_true_eq, hvertices]'),'Same accepted API uses decide_eq_true_eq as a rewrite');
 const errors=[
   ["unknown identifier 'Function.Injective'",'Missing injectivity identifier'],
   ['simp made no progress','Unproductive simp'],
   ["did not find instance of the pattern",'Hidden pivotKey rewrite'],
   ["invalid projection, structure has only 0 field(s)",'Equality incorrectly treated as iff']
 ];for(const [pattern,name]of errors)need(compilerLog.includes(pattern),'Retained compiler error '+name);
 need(compilerLog.includes('(decide ?m.10672 = true) = ?m.10672'),'Original compiler confirms proposition equality type');
 need(H(compilerLog)===failure.compiler_log.sha256&&U(compilerLog).length===2829,'Original retained compiler log exact bytes');
 need(failure.outcome==='COMPILER_ERROR'&&failure.actual_compiler_calls===1&&failure.actual_object===null&&failure.theorem_acceptance===false,'Original failed compilation is not accepted');
 need(failure.generated_sorryAx_accepted===false,'Compiler recovery sorryAx explicitly rejected');
 const ep1={...endpointPlan},ep0={...originalEndpointPlan};delete ep1.source_sha256;delete ep1.source_bytes;delete ep0.source_sha256;delete ep0.source_bytes;
 need(JSON.stringify(ep1)===JSON.stringify(ep0),'Endpoint metadata changes only source hash and byte length');
 need(endpointPlan.status==='UNCOMPILED'&&endpointPlan.endpoint_count===6&&endpointPlan.accepted_dependencies===85&&endpointPlan.target_closure===86,'Exact uncompiled six-endpoint scope');
 const se1={...semantic},se0={...originalSemantic};delete se1.source_sha256;delete se0.source_sha256;
 need(JSON.stringify(se1)===JSON.stringify(se0),'Semantic contract changes only repaired source identity');
 need(semantic.append_boundary.actual_enablement===null&&semantic.numeric_clause.observed_emissions===0,'No numeric enablement or emission asserted');
 need(inventory.status==='SOURCE_ONLY_ORIGINAL_ACCEPTED_CLOSURE'&&inventory.source_sha256===d.parent_source_sha256&&inventory.source_bytes===12766,'Inventory explicitly remains the historical original dependency snapshot');
 need(inventory.modules.length===85&&inventory.accepted_dependency_modules===85&&inventory.prospective_total_module_closure===86,'Original 85 import pairs and 86 target closure retained');
 const byName=Object.fromEntries(inventory.modules.map(x=>[x.module,x]));const seen=new Set(),todo=[...inventory.direct_p196_imports];
 while(todo.length){const n=todo.pop();if(seen.has(n))continue;need(!!byName[n],'Dependency graph member '+n);seen.add(n);todo.push(...byName[n].direct_p196_imports);}
 need(seen.size===85&&!seen.has(endpointPlan.module),'Exact accepted transitive closure; target not imported');
 need(treeRows.length===64&&manifest.total_files===64&&manifest.files.length===63,'Exact 64-file immutable repair packet');
 for(const row of manifest.files){const t=treeRows.find(x=>x.path===row.path);need(!!t&&t.size===row.bytes,'Manifest path and size '+row.path);if(row.git_blob)need(t.sha===row.git_blob,'Pinned Git identity '+row.path);}
 for(const row of originalManifest.files){const t=treeRows.find(x=>x.path==='history/original_source_preparation/'+row.path);need(!!t&&t.sha===row.git_blob&&t.size===row.bytes,'Original source packet exact history '+row.path);}
 const originalInventory=treeRows.find(x=>x.path==='history/original_source_preparation/import_inventory.json'), currentInventory=treeRows.find(x=>x.path==='import_inventory.json');
 need(currentInventory.sha===originalInventory.sha,'Every original dependency inventory byte retained');
 const adapterRow=treeRows.find(x=>x.path==='history/original_source_preparation/profile_compact_numeric_adapter.py');
 need(adapterRow.sha==='125a45219fdef8505e75d5a6379203f73b5640c2','Original inert numeric adapter unchanged');
 for(const [name,text] of Object.entries(input.rawTexts)){
   const row=manifest.files.find(x=>x.path===name);if(row)need(H(text)===row.sha256&&U(text).length===row.bytes,'Fetched raw subject identity '+name);
 }
 return{schema:'p196-compact-numeric-elaboration-repair-independent-metadata-checks-v1',status:'PASS_SOURCE_ONLY_PENDING_LEAN',checks:checks.length,results:checks,
   exact_inverse_operations:4,exact_substitutions:4,endpoint_count:6,public_statements_unchanged:true,imports_unchanged:true,new_assumptions:false,
   dependency_inventory_is_original_historical_snapshot:true,new_compile_operations_must_bind_repaired_source_identity:true,
   compiler_calls:0,checker_calls:0,proof_calls:0,source_evaluations:0,AST_calls:0,adapter_calls:0,controls:0,original_log_acquisitions:0,original_decodes:0,archive_reads:0,ref_actions:0};
}
