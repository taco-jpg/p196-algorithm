(function verifyFourteenNativeStaticPrework(i,G){
 const parse=x=>JSON.parse(x.text),canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const out=[],check=(id,pass,detail)=>out.push({id,pass:!!pass,detail}),eq=(id,a,b)=>check(id,canon(a)===canon(b),{actual:a,expected:b});
 for(const [role,v] of Object.entries(i.roles))eq("identity:"+role,G.textPin(v.text),v.pin);
 const r=parse(i.roles.required),br=parse(i.roles.baseline_required),map=parse(i.roles.actual_map),sp=parse(i.roles.prepared_plan),sa=parse(i.roles.source_api),outer=parse(i.roles.baseline_outer),terminal=parse(i.roles.baseline_terminal),rt=parse(i.roles.baseline_runtime),phys=parse(i.roles.inherited_physical);
 const target="P196.NeutralNineCap.EightBulkFourteenSeventhBoundary";
 eq("actual_map_count",Object.keys(map).length,625);eq("required_count",Object.keys(r.records).length,105);
 eq("same_required_names",Object.keys(r.records).sort(),Object.keys(br.records).sort());
 for(const [n,record] of Object.entries(r.records)){eq("required_actual:"+n,record,map[n]);eq("required_baseline:"+n,record,br.records[n]);}
 eq("native_input_identity",sp.native_input,outer.accepted_input);eq("one_target",sp.target_order,[target]);eq("one_module",Object.keys(sp.modules),[target]);
 const m=sp.modules[target];eq("source_pin",G.textPin(i.roles.source.text),sa.source);
 eq("source_plan_sha",m.sha256,sa.source.sha256);eq("source_plan_bytes",m.bytes,sa.source.bytes);eq("public_names",m.endpoints,sa.public_endpoints.map(x=>x.name));
 eq("direct_import",m.imports,["P196.NeutralNineCap.EightBulkPhaseNineSixthProfile"]);
 for(const e of sa.public_endpoints){eq("header_pin:"+e.name,G.textPin(e.header),e.header_pin);check("header_in_exact_source:"+e.name,i.roles.source.text.includes(e.header),e.header_pin);check("explicit_both_inlets:"+e.name,e.header.includes("(he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=1)"),e.header_pin);check("same_return_width:"+e.name,e.header.includes("ReturningRightCaps (304*k) R")&&e.header.includes("(hw : 7≤(R 0).length)"),e.header_pin);}
 const active=new Set,done=new Set,order=[];
 function dfs(n){if(done.has(n))return;if(active.has(n))throw Error("Dependency cycle "+n);if(!r.records[n])throw Error("Missing complete required record "+n);active.add(n);for(const dep of r.records[n].imports||[])if(dep.startsWith("P196."))dfs(dep);active.delete(n);done.add(n);order.push(n);}
 for(const n of m.imports)dfs(n);
 eq("actual_import_closure_105",order.length,105);eq("same_closure_membership",order.slice().sort(),Object.keys(r.records).sort());
 const pos=new Map(order.map((n,k)=>[n,k]));for(const n of order)for(const dep of r.records[n].imports||[])if(dep.startsWith("P196."))check("dependency_before_consumer:"+n+":"+dep,pos.get(dep)<pos.get(n),{dependency:dep,consumer:n});
 eq("historical_inventory_is_alphabetical",r.ordered_required_modules,r.ordered_required_modules.slice().sort());
 const current=eval(i.roles.wrapper_generator.text)(i.roles.baseline_wrapper.text,G),inv=parse(i.roles.wrapper_inverse);
 eq("wrapper_generator_current",current.text,i.roles.current_wrapper.text);eq("wrapper_inverse",current.inverse,inv);
 const pd=eval("("+i.roles.python_parser.text+")");let all=0,unchanged=0;const definitions=[];
 for(const role of ["wrapper","packer","assembler","restore","diagnostic"]){const old=i.roles[role==="wrapper"?"baseline_wrapper":role].text,now=role==="wrapper"?i.roles.current_wrapper.text:old;const a=pd(old,G),b=pd(now,G);eq("declaration_count:"+role,a.length,b.length);for(let k=0;k<a.length;k++){eq("header:"+role+":"+k,b[k].header,a[k].header);const same=a[k].definition===b[k].definition;all++;if(same)unchanged++;else{eq("only_common_schema_changed",role+":"+a[k].name,"wrapper:common");eq("common_schema_exact_inverse",b[k].definition.replace("e8-hosted-native-fixed-carry625-fourteen-seventh-boundary-wrapper-plan-v1","e8-hosted-native-fixed-carry625-phase-nine-seventh-wrapper-plan-v1"),a[k].definition);}definitions.push({role,name:a[k].name,baseline:a[k],current:b[k],whole_unchanged:same});}}
 eq("all_definition_count",all,72);eq("all_whole_unchanged",unchanged,71);
 const rows=rt.entries.filter(x=>!x.path.startsWith("research/ci/e8_phase_nine_seventh_carry625_native02_v1/")&&!x.path.startsWith(".github/workflows/"));
 eq("inherited_runtime_rows",rows.length,98);eq("inherited_runtime_missing",phys.missing,[]);
 for(const r of rows){const leaf=Array.isArray(phys.leaves)?phys.leaves.find(x=>x.path===r.path):phys.leaves[r.path];check("inherited_leaf:"+r.path,!!leaf&&leaf.sha===r.pin.git_blob&&leaf.mode===r.mode&&leaf.type===r.type&&leaf.size===r.pin.bytes,{path:r.path,pin:r.pin,leaf});}
 eq("executed_baseline_head",terminal.run.head_sha,"6943a54be7ce42ae67cb85a8715a9ad84e04de1d");
 eq("executed_baseline_tree",terminal.run.head_commit.tree_id,"7f2819779584d36eca6984f5b5f1e98a4c83336b");
 eq("executed_baseline_run",terminal.run.id,52311659576);eq("executed_baseline_attempt",terminal.run.run_attempt,1);eq("executed_baseline_conclusion",terminal.run.conclusion,"success");
 const job=terminal.jobs.jobs.find(j=>j.id===161783518394);check("executed_baseline_job",!!job&&job.conclusion==="success"&&job.run_id===52311659576,{id:job?.id,conclusion:job?.conclusion});
 check("executed_restore_and_gate_passed",!!job&&job.steps.filter(s=>s.number===7||s.number===8).length===2&&job.steps.filter(s=>s.number===7||s.number===8).every(s=>s.conclusion==="success"),job?.steps.filter(s=>s.number===7||s.number===8));
 eq("baseline_semantic_status_not_promoted",terminal.theorem_admission,"PENDING_ORIGINAL_RECORDS");
 eq("fixed_root172_tree",phys.root,"19be1e8292c26c6f67276ff7f4f8c8304bc5544d");
 for(const n of Object.values(phys.nodes)){eq("inherited_canonical_tree:"+n.sha,G.treeHash(n.tree),n.sha);check("inherited_tree_complete:"+n.sha,n.truncated===false,{truncated:n.truncated,entries:n.tree.length});}
 const failures=out.filter(x=>!x.pass);
 return {schema:"p196.fourteen-native01-static-prework-checks.v1",status:failures.length?"FAIL":"STATIC_PREWORK_PASS_ACTUAL_Q14_SOURCE_ADMISSION_PENDING",checks:out,counts:{pass:out.length-failures.length,fail:failures.length},current_target:target,source:i.roles.source.pin,actual_required105:i.roles.required.pin,accepted_input_records:625,checked_dependency_records:105,topological_import_closure:order,historical_inventory_relabelled:false,definition_API:definitions,functions:all,whole_functions_unchanged:unchanged,actual_q14_source_freeze:null,current_native_candidate:null,current_native_result:null,compiler_invocations:0,checker_invocations:0,original_requests:0,opaque_body_reads:0,LOCAL_remote_gets:0,refs:0};
})