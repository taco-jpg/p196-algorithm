function inspectOrdinary16Selection(t,b,base,raw323,H) {
 const checks=[]; const add=(id,ok,detail)=>checks.push({id,passed:!!ok,detail});
 const same=(a,c)=>JSON.stringify(a)===JSON.stringify(c);
 const p=JSON.parse(b[t.DIR+"/policy.json"]),q=JSON.parse(base[t.B+"/isolated/b_five_m4_upper_cut_stage1/policy.json"]);
 const inv=JSON.parse(b[t.DIR+"/source_inventory.json"]),imports=JSON.parse(b[t.DIR+"/imports.json"]);
 const cc=JSON.parse(b[t.DIR+"/control_cases.json"]),pr=JSON.parse(b[t.DIR+"/prerequisites.json"]);
 const source=b[p.targets[p.target_order[0]].source_file],audit=b[p.targets[p.target_order[0]].audit_file],target=p.targets[p.target_order[0]];
 const common=b[t.DIR+"/common.py"],main=b[t.DIR+"/test_b_sixteen_ordinary.py"];
 const extract=k=>JSON.parse(common.match(new RegExp("^"+k+" = json.loads\\(r'''(.*)'''\\)","m"))[1]);
 add("current_policy_sha256",H.sha256(b[t.DIR+"/policy.json"])==="c142e0c0a1a9eef00b8ae23f49f6562a97bb0082d705837f1548362ecbf9522a",{actual:H.sha256(b[t.DIR+"/policy.json"])});
 add("literal_target_and_scope_bindings",same(extract("EXPECTED_ORDER"),p.target_order)&&same(extract("EXPECTED_TARGETS"),p.targets)&&same(extract("FIXED_SCOPE"),p.scope),{targets:p.target_order,scope:p.scope});
 for(const [constant,key] of [["REUSE_THREE","reuse_three"],["RETAINED_STAGE1","retained_stage1"],["RETAINED_FINITE8","retained_finite8"],["RETAINED_B_FINITE3","retained_b_finite3"],["RETAINED_B_FINITE6","retained_b_finite6"]])
  add("literal_policy_constant:"+constant,same(extract(constant),p[key]),{policy_field:key});
 for(const k of ["input_modules","expected_provenance_counts","runtime","limits","utility_path","utility_sha256","protected_sha256","preserved_file_sha256","legacy_policy","legacy_history_zip_sha256","retained_stage1","retained_finite8","retained_b_finite3","retained_b_finite6"])
  add("unchanged_baseline_policy:"+k,same(p[k],q[k]),{field:k});
 const inherited=Object.entries(q.program_sha256),newPins=Object.entries(p.program_sha256).filter(([path])=>!(path in q.program_sha256));
 add("all584_inherited_program_pins_exact",inherited.length===584&&inherited.every(([path,hash])=>p.program_sha256[path]===hash),{inherited:inherited.length,total:Object.keys(p.program_sha256).length});
 add("exact27_new_program_pins",newPins.length===27&&Object.keys(p.program_sha256).length===611&&newPins.every(([path])=>path.startsWith(t.DIR+"/")),{added:newPins.length});
 for(const [path,hash] of newPins)add("new_program_whole_hash:"+path,typeof b[path]==="string"&&H.sha256(b[path])===hash,{sha256:hash});
 const inputs=Object.values(p.input_modules).flat(),original323=[...p.input_modules.original314,...p.input_modules.completed36,...p.input_modules.fullhigh];
 add("334_disjoint_original_inputs",inputs.length===334&&new Set(inputs).size===334&&!inputs.includes(p.target_order[0]),{groups:Object.fromEntries(Object.entries(p.input_modules).map(([k,v])=>[k,v.length]))});
 add("323_original_keys_exact",original323.length===323&&same([...original323].sort(),Object.keys(raw323).sort()),{raw_count:Object.keys(raw323).length});
 add("complete335_import_keys",Object.keys(imports).length===335&&same(Object.keys(imports).sort(),[...inputs,...p.target_order].sort()),{imports:Object.keys(imports).length});
 add("original334_import_map_unchanged",inputs.every(n=>same(imports[n],JSON.parse(base[t.B+"/isolated/b_five_m4_upper_cut_stage1/imports.json"])[n])),{count:inputs.length});
 const literalImports=[...source.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 add("selected_two_literal_imports",same(literalImports,target.imports)&&same(imports[p.target_order[0]],literalImports),{imports:literalImports});
 const visited=new Set(),stack=new Set(),cycles=[],missing=[];
 function visit(n){if(!n.startsWith("P196."))return;if(stack.has(n)){cycles.push(n);return;}if(visited.has(n))return;if(!imports[n]){missing.push(n);return;}stack.add(n);for(const d of imports[n])visit(d);stack.delete(n);visited.add(n);}
 for(const n of Object.keys(imports))visit(n);
 add("335_graph_closed_and_acyclic",visited.size===335&&!cycles.length&&!missing.length&&inputs.every(n=>imports[n].every(d=>!d.startsWith("P196.")||inputs.includes(d))),{visited:visited.size,cycles,missing});
 const closure=new Set();function close(n){if(!n.startsWith("P196.")||closure.has(n))return;closure.add(n);for(const d of imports[n]||[])close(d);}literalImports.forEach(close);
 const providers=inv.selected_dependency_boundary.accepted_transitive_closure;
 add("exact_twenty_provider_closure",closure.size===20&&same([...closure].sort(),providers.map(x=>x.module).sort())&&[...closure].every(n=>n in raw323),{modules:[...closure].sort()});
 for(const v of providers){const {module,...binding}=v;add("original323_provider:"+module,same(binding,raw323[module])&&same(binding.imports,imports[module])&&binding.new_compilation===false&&binding.new_replay===false,{module,source_sha256:binding.source_sha256,object_sha256:binding.object_sha256,acceptance_source:binding.acceptance_source});}
 add("selected_original_source_full5_hashes",H.sha256(source)===target.source_sha256&&H.sha256(audit)===target.audit_sha256&&H.bytes(source)===14892&&H.bytes(audit)===3031,{source_sha256:target.source_sha256,audit_sha256:target.audit_sha256});
 const printed=[...audit.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const strictPrinted=[...source.matchAll(/^#print axioms\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
 const typed=[...audit.matchAll(/^#check\s+\([A-Za-z0-9_]+\s*:/gm)].length+[...audit.matchAll(/^example\s*:/gm)].length;
 add("exact_five_endpoint_routes",same(printed,target.endpoints)&&same(strictPrinted,target.endpoints)&&same(target.new_endpoints,target.endpoints)&&typed===5,{printed,typed});
 add("exact_original_source_options",same([...source.matchAll(/^set_option .*$/gm)].map(m=>m[0]),inv.selected[0].selected_source_options)&&source.includes("set_option maxHeartbeats 10000000")&&!/\b(?:sorry|admit|native_decide)\b/.test(source),{options:inv.selected[0].selected_source_options});
 add("source_and_inventory_correspond",inv.selected.length===1&&same(inv.selected_order,p.target_order)&&inv.selected[0].source.installed_path===target.source_file&&inv.selected[0].audit.installed_path===target.audit_file&&same(inv.selected[0].endpoints,target.endpoints),{module:p.target_order[0],source_origin:inv.selected[0].origin_commit,selection:inv.selected[0].selection_commit});
 for(const pin of [{path:p.source_inventory.path,sha:p.source_inventory.sha256},{path:p.imports_file,sha:p.imports_sha256},{path:p.prerequisites.path,sha:p.prerequisites.sha256}])add("current_metadata_link:"+pin.path,H.sha256(b[pin.path])===pin.sha,{sha256:pin.sha});
 const labels=new Set(); for(const c of cc.mutations){let value=p;for(const key of c.path)value=value?.[key];const ok=same(value,c.before)&&!same(value,c.value)&&!labels.has(c.label)&&["scope","retained_controls"].includes(c.validator);labels.add(c.label);add("genuine_current_mutation:"+c.label,ok,{path:c.path,validator:c.validator,before_type:Array.isArray(value)?"array":typeof value});}
 add("all160_current_mutations_nonvacuous",labels.size===160&&cc.mutations.length===160,{count:cc.mutations.length});
 const a=cc.mutations.filter(c=>c.path[0]==="targets"&&["imports","endpoints","new_endpoints"].includes(c.path[2]));
 add("singleton_list_mutations_stay_negative",a.length===3&&a.every(c=>Array.isArray(c.before)&&Array.isArray(c.value)&&c.value.length<c.before.length),{cases:a.map(c=>({label:c.label,before_count:c.before.length,mutated_count:c.value.length}))});
 const direct=[...main.matchAll(/^    def (test_[A-Za-z_0-9]+)\(self\):/gm)].map(m=>m[1]);
 const generated=cc.mutations.length+cc.admission.length+cc.entry.length+cc.existing.length+cc.api.length;
 add("226_declared_main_cases",direct.length===34&&generated===192&&direct.length+generated===226&&new Set(direct).size===direct.length,{direct:direct.length,generated,total:direct.length+generated});
 add("singleton_dependency_two_real_subcases",main.includes('for self_import in (True,False):')&&main.includes('dependency=name if self_import else "P196.UnselectedFreshDependency"')&&main.includes('"acyclic" if self_import else "declared proof dependency"'),{subcases:2});
 add("mutations_validate_before_exception",main.indexOf('self.assertEqual(canonical(target[leaf]),canonical(case["before"]))')<main.indexOf('with self.assertRaises(ValueError):',main.indexOf('def install_mutation')),{scope:"static ordering only"});
 const retained=pr.retained_commands;
 add("23_retained_C_commands_4332",retained.length===23&&retained.reduce((s,x)=>s+x.test_count,0)===4332&&same(retained,JSON.parse(base[t.B+"/isolated/b_five_m4_upper_cut_stage1/prerequisites.json"]).retained_commands),{commands:retained.length,tests:retained.reduce((s,x)=>s+x.test_count,0)});
 add("26_commands_6194_authored_only",pr.required_command_count===26&&pr.required_test_count===4332+226+1320+316&&pr.fixture_execution_claimed===false&&pr.native_execution_claimed===false&&pr.counts_are_authored_declarations===true,{commands:26,tests:6194,executed:false});
 const generatedNames=[...cc.mutations.map(c=>"test_scope_rejects_"+c.label),...cc.admission.map(c=>"test_admission_rejects_"+c.label),...cc.entry.map(c=>"test_original_entry_rejects_"+c.label),...cc.existing.map(c=>"test_existing_"+c.label+"_blocks_requests"),...cc.api.map(c=>"test_transport_rejects_"+c.label)];
 const ex=JSON.parse(b[t.DIR+"/historical_exclusion_replacements.json"]);
 add("all50_historical_replacements_have_current_tests",ex.replacements.length===50&&ex.replacements.every(x=>x.current_ordinary16_tests.length&&x.current_ordinary16_tests.every(n=>direct.includes(n)||generatedNames.includes(n))),{replacements:ex.replacements.length});
 for(const [f,n] of [["test_historical_contracts.py",1320],["test_original_three.py",316]]){
   const s=b[t.DIR+"/"+f];add("genuine_admission_before_adapter:"+f,s.indexOf("common.verify(")>=0&&s.indexOf("common.verify(")<s.indexOf("adapter.load_suite(")&&s.includes("suite.countTestCases()!="+n)&&!s.includes('"GITHUB_REF_NAME":'),{authored_cases:n});
 }
 add("historical_F_adapter_byte_preserved",b[t.DIR+"/historical_f_contract_fixtures.py"]===base[t.B+"/isolated/b_five_m4_upper_cut_stage1/historical_f_contract_fixtures.py"],{git_blob:H.git(b[t.DIR+"/historical_f_contract_fixtures.py"])});
 add("original_three_19_static_cases",([...b[t.DIR+"/original_three_contract_fixtures.py"].matchAll(/^    def test_/gm)].length)===19,{count:19});
 const names=["original_three.json","original_three_case_index.json","original_three_cases_00.json","original_three_cases_01.json","original_three_cases_02.json","original_three_cases_03.json","original_three_fixture_sources.json","original_three_identity_projection.json"];
 for(const n of names)add("original_three_data_byte_preserved:"+n,b[t.DIR+"/"+n]===base[t.B+"/isolated/b_five_m4_upper_cut_stage1/"+n],{git_blob:H.git(b[t.DIR+"/"+n])});
 return {checks,derived:{target:p.target_order[0],provider_modules:[...closure].sort(),direct_test_names:direct,main_cases:direct.length+generated}};
}
