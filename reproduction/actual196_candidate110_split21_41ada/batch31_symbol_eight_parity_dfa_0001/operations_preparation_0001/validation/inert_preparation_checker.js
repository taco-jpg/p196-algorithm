function checkCanonicalPreparation(s,d,H){
 const rows=[];const compact=x=>{const raw=JSON.stringify(x);return raw&&raw.length>512?{representation:"exact JSON identity",...H.pinText(raw)}:x;};
 const check=(id,actual,expected)=>{const pass=JSON.stringify(actual)===JSON.stringify(expected);rows.push({id,pass,actual:compact(actual),expected:compact(expected)});};
 const has=(path,text,id)=>check(id,s.programs[path].raw.includes(text),true);
 const c=s.cfg,p=s.pending_data.plan,g="require_actual_dependencies.py",co="run_first_compile.py",wr="official/run_same_object.py",rs="restore_inputs.py";
 check("source module",c.module,"P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityDFA0001");
 check("source bytes",c.source.bytes,12184);check("source whole identity",s.files["source/"+c.name+".lean"].pin,c.source);
 check("source commit",c.source_commit,"c22d14b1aa03aa0d7f7ee7033ca49a5e3eb1a5f5");
 check("Root API commit",c.Root_source_API.commit,"b129558ec3218c6630cafc11d5c2f48fa1c0ddaf");
 check("peer API commit",c.source_API.commit,"4792754faa41104690b607526edd9ee0a189129e");
 check("source parent count",s.parent.files.length,22);check("parent consumed commit",s.parent.commit,c.source_commit);check("parent source prefix",s.parent.prefix,c.source_prefix);
 for(const row of s.parent.files)check("parent alias "+row.path,s.files["prepared_source/"+row.path].pin,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
 check("current accepted count",s.readiness.accepted_modules.length,15);check("pending count",s.readiness.pending_modules.length,1);
 check("pending module",s.readiness.pending_modules[0].module,"P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityPacking0001");
 check("pending object remains null",c.Packing_object,null);check("pending FULL remains null",c.Packing_FULL,null);
 check("actual target object remains null",p.actual_object,null);check("actual run remains null",p.actual_run_id,null);
 check("accepted plan count",p.accepted_dependencies,15);check("required plan count",p.required_dependencies,16);check("pending plan count",p.pending_full_dependencies,1);check("target closure",p.target_closure,17);
 check("six endpoints",p.endpoints,c.endpoints);check("endpoint count",p.endpoint_count,6);
 check("endpoint names",JSON.parse(s.files["data/endpoint_plan.json"].raw).endpoints.map(x=>x.qualified_name),c.endpoints);
 check("actual axioms absent",JSON.parse(s.files["data/endpoint_plan.json"].raw).actual_axioms,null);
 check("final fixed layout",s.pending_data.protection.fixed_files.length,44);
 check("unique fixed layout",new Set(s.pending_data.protection.fixed_files.map(x=>x.path)).size,44);
 check("compile layout",s.pending_data.protection.compile_count,45);check("official layout",s.pending_data.protection.official_count,67);check("new official paths",s.pending_data.protection.new_official_paths.length,23);
 check("checkout count",p.checkout_payload_count,29);check("unknown checkout total",p.checkout_payload_bytes,null);check("unknown checkout maximum",p.checkout_maximum_payload_bytes,null);check("unknown checkout tree",p.checkout_payload_tree,null);
 check("current two direct imports",c.direct_imports,["P196.FoldedDFAMonitor.NativeRefinements.GenericLengthModuloMemory0001","P196.FoldedDFAMonitor.NativeRefinements.Batch31SymbolEightParityPacking0001"]);
 check("three FULL slots",s.pending_data.extra_contracts.length,3);check("Packing FULL contract null",s.pending_data.extra_contracts[2],null);
 check("generic FULL exact commit",s.pending_data.extra_contracts[0].accepted_commit,"831f3d983c12b8a9f9aaf102922e8d7b60904677");
 check("Parity FULL exact commit",s.pending_data.extra_contracts[1].accepted_commit,"af7c8ba7c8b80f3e82f82f089218cc977533982d");
 for(const contract of s.pending_data.extra_contracts.filter(Boolean)){
  check("source identity selector keys "+contract.module,Object.keys(contract.source_identity_selectors).sort(),["bytes","git_blob","sha256"]);
  check("object identity selector keys "+contract.module,Object.keys(contract.object_identity_selectors).sort(),["bytes","git_blob","sha256"]);
  check("no undefined FULL selector "+contract.module,contract.required_selectors.every(x=>x.value!==undefined),true);
 }
 has(g,"all(type(item) is dict for item in extra_contracts)","pending FULL slot cannot pass guard");
 has(g,"len(extra_contracts) == 3","exact added import contract count");
 has(g,"full_blob == descriptor['git_blob']","whole FULL Git identity guard");
 has(g,"selected(full, contract['full_acceptance_selector']) is True","true FULL selector mandatory");
 has(g,"source_review['schema'] == 'p196.independent.batch31_symbol_eight_parity_dfa0001.source_API_review.v1'","current peer schema consumed");
 has(g,"root_review['schema'] == 'p196.root.batch31_symbol_eight_parity_DFA.source_API_adoption.v1'","current Root schema consumed");
 has(g,"root_review['review'] == {","actual Root peer descriptor selector");
 has(g,"root_review['independent_publication']['commit']","actual Root peer publication selector");
 has(g,"publication['source_bundle_files'] == 22","current parent count consumed");
 has(g,"source_review['proof_status'] == root_review['proof_status'] == 'UNCOMPILED'","source status remains uncompiled");
 has(g,"'Parity4595_FULL': None, 'Packing8116_FULL': None","historical source review nulls preserved");
 has(g,"len(import_receipt['protected_files']) == 32","current 32 physical import files");
 has(g,c.proposed_strict_restoration_status,"strict current restore status");
 has(g,"len(git_rows) == 29 and len(index['entries']) == 29","current checkout count consumed");
 has(co,"PASS_EXACT_ACCEPTED_CORE_GENERIC_LENGTH_PARITY_AND_PACKING_IMPORT_BINDING","coordinator consumes current guard success");
 has(co,"plan['source_bytes'] == 12184","current source length consumed");
 has(co,"plan['endpoint_count'] == 6","six endpoint guard");
 has(co,JSON.stringify(c.endpoints),"exact six endpoint list consumed");
 has(co,"plan['direct_full_acceptance_pending'] is False","inert pending plan cannot execute");
 has(co,"plan['endpoints'] == "+JSON.stringify(c.endpoints),"current endpoint equality");
 has(co,"official['fresh_endpoint_audits'] == 6","current audit receipt count");
 check("no stale target length in coordinator",/\b8116\b/.test(s.programs[co].raw),false);
 has(rs,"'source_object_import_pairs': 16","restoration receipt count");
 has(rs,c.proposed_strict_restoration_status,"restorer exact current accepted status");
 has(wr,"fresh_endpoint_audits=6","fresh helper six endpoint count");
 has(wr,"'fresh_endpoint_audits': 6","official six endpoint report count");
 has(wr,"inventory['accepted_dependency_modules'] == 16","wrapper sixteen imports");
 has(wr,"inventory['prospective_total_module_closure'] == 17","wrapper seventeen closure");
 has("compile_source/harness/compile_new_module.py",'data["accepted_dependency_modules"]!=16',"operative compiler import count");
 has("compile_source/harness/compile_new_module.py",'data["target_closure_modules"]!=17',"operative compiler closure count");
 has("install_new_source.py","BOUND_16_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION","installer exact final status");
 has("workflow.yml.draft","            "+c.source_prefix+"\n","exact source sparse path");
 check("two exact source directory lines",s.programs["workflow.yml.draft"].raw.split("            "+c.source_prefix+"\n").length-1,2);
 has("workflow.yml.draft","group: "+c.branch.replace("research/","research-"),"distinct concurrency");
 for(const name of ["download_bootstrap_artifacts.py","restore_runtime_portable.py"]){
  check("bootstrap aliases "+name,s.files["templates/"+name+".inert"].pin,s.files["templates/helpers/"+name+".inert"].pin);
 }
 check("14 template/control aliases",Object.keys(s.programs).length+4,14);
 for(const [path,program]of Object.entries(s.programs)){
  const record=s.derivations.find(x=>x.path===path);
  check("derivation final pin "+path,record.current,program.pin);
  check("recorded inverse exact "+path,record.stages.every(x=>x.inverse_exact===true),true);
 }
 const protocol=s.pending_protocol;
 check("protocol roles",protocol.projection.role_count,37);check("role rows",protocol.projection.roles.length,37);
 for(const path of ["owned_decoder/binding_contract.json","original_intake_contract.json","stdout_export_contract.json"]){
  const x=protocol[path];
  check("protocol source "+path,x.source,c.source);check("protocol endpoints "+path,x.endpoints,c.endpoints);
  check("protocol producer pin "+path,[x.producer.bytes,x.producer.sha256,x.producer.git_blob],Object.values(s.programs["print_retained_diagnostics.py"].pin));
  check("protocol decoder pin "+path,[x.decoder.bytes,x.decoder.sha256,x.decoder.git_blob],Object.values(s.programs["owned_decoder/decode_owned_original.js"].pin));
  check("protocol peer relative path "+path,x.current_source_API.path,"compile_source/independent_source_API_review.json");
  check("protocol Root relative path "+path,x.current_Root_source_API.path,"reference/current_Root_source_API_review.json");
  check("protocol execution false "+path,x.execution_authorized,false);
 }
 check("intake six-endpoint prose",protocol["original_intake_contract.json"].sequence[5].includes("six-endpoint"),true);
 check("compiler bound",p.compiler_timeout_seconds,120);check("kernel bound",p.kernel_timeout_seconds,120);check("audit bound",p.fresh_axiom_timeout_seconds,60);
 check("memory bound",p.address_space_limit_bytes,8589934592);check("threads",p.lean_threads,1);check("stack",p.stack_kib,262144);check("fatal warnings",p.warning_as_error,true);
 check("source only",p.source_only,true);check("activation false",p.execution_authorized,false);check("target not compiled",p.target_compiled,false);check("no target FULL",p.full_kernel_acceptance,false);
 for(const k of ["compiler_calls","checker_calls","decoder_calls","original_requests","workflow_activations","ref_mutations"])check("zero "+k,p[k],0);
 check("pending numeric supplier claim",p.current_mathematical_scope.concrete_numeric_hdelta_supplier_established,false);
 check("pending global labeling claim",p.current_mathematical_scope.global_Closed_Safe_labeling_established,false);
 check("pending seed claim",p.current_mathematical_scope.seed_reachability_established,false);
 return {schema:"p196.canonical_DFA12184.inert_preparation_static_checks.v1",status:rows.every(x=>x.pass)?"PASS_INERT_PREPARATION_WITH_EXPLICIT_PACKING_FULL_GATE":"FAILED_PREPARATION_METADATA_CHECKS",passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,rows,subject_calls:0,proof_calls:0,decoder_calls:0,old_source_API_checks_replayed:false,old_programs_executed:false};
}