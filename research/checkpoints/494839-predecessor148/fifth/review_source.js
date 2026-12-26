function review(input,H){
 const checks=[]; const check=(id,ok,detail=null)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const declarations=eval("("+input.extractor+")");
 const files=input.source_index.files;
 check("three_new_sources",files.length===3);
 const allDecl=[];
 for(const f of files){
  const text=input.sources[f.module];check("source_pin:"+f.module,JSON.stringify(H.pin(text))===JSON.stringify(f.source));
  check("source_status:"+f.module,f.prior_status==="NOT_INVOKED");
  check("imports:"+f.module,JSON.stringify([...text.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(f.imports));
  check("no_unproved_escape:"+f.module,!/\b(sorry|admit|unsafe|by_contra)\b/.test(text));
  const ds=declarations(text);check("complete_declarations:"+f.module,JSON.stringify(ds)===JSON.stringify(f.declarations));
  const ns=text.match(/^namespace (.+)$/m)[1];
  check("exact_prints:"+f.module,JSON.stringify([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]))===JSON.stringify(f.axiom_commands));
  for(const d of ds){check("declaration_pin:"+f.module+":"+d.name,JSON.stringify(H.pin(d.full))===JSON.stringify(d.full_pin));allDecl.push({module:f.module,...d});}
 }
 check("seven_full_declarations",allDecl.length===7);
 check("seven_prints",files.reduce((n,f)=>n+f.axiom_commands.length,0)===7);
 for(const kind of ["finite","actual"]){
  let text=input.templates[kind].text;
  for(const [i,op]of input.lineage.template_transformations[kind].entries()){
   check("template_occurrences:"+kind+":"+i,text.split(op.before).length-1===op.count);text=text.split(op.before).join(op.after);
  }
  const expected=input.sources[files[kind==="finite"?0:1].module];
  check("whole_forward:"+kind,text===expected);
  for(const op of [...input.lineage.template_transformations[kind]].reverse())text=text.split(op.after).join(op.before);
  check("whole_inverse:"+kind,text===input.templates[kind].text);
 }
 for(const r of input.api.records){
  const full=input.api_sources[r.source.git_blob];check("API_source_pin:"+r.module+":"+r.name,full!==undefined&&H.pin(full).git_blob===r.source.git_blob);
  check("API_complete_declaration:"+r.module+":"+r.name,full.includes(r.full));
  check("API_full_pin:"+r.module+":"+r.name,JSON.stringify(H.pin(r.full))===JSON.stringify(r.full_pin));
  check("API_type_pin:"+r.module+":"+r.name,JSON.stringify(H.pin(r.type))===JSON.stringify(r.type_pin));
  if(r.body!==null)check("API_body_pin:"+r.module+":"+r.name,JSON.stringify(H.pin(r.body))===JSON.stringify(r.body_pin));
 }
 for(const c of input.lineage.case_reuse){
  check("saved_selected_zero_case:"+c.code,c.saved_zero_outdegree&&c.used_selected_code);
  const th=input.api.records.find(r=>r.name===c.theorem);
  check("full_reused_case:"+c.code,!!th&&th.full.includes("unfold CaseClosed")&&th.full.includes("decide +kernel"));
  check("adapter_reuses_case:"+c.code,input.sources[files[2].module].includes("exact "+c.part+"."+c.theorem));
 }
 const root=input.sources[files[2].module];
 check("width12_public",root.includes("(hw12 : 12≤width)"));
 check("internal_width13",root.includes("caps_fixed_preimage_width_thirteen")&&root.includes("scalar (b+21)≠7"));
 check("no_future_guard_premise",!/(h27|h36|restrictionGuard|headDomain)/.test(root));
 check("actual_disjunction",root.includes("highCarry (b+23) (rows.getD (b+23) []) 12=1 ∨")&&root.includes("highCarry (b+24) (rows.getD (b+24) []) 12=1"));
 check("conditional_c23_zero_explicit",root.includes("(h23 : highCarry (b+23) (rows.getD (b+23) []) 12=0)"));
 check("actual_caps_cell_consumer",root.includes("exact caps_closed_impossible width rows hc b hb"));
 check("no_five_cell_redecision",!root.includes("decide +kernel"));
 check("all97_import_nodes",input.graph.topological_order.length===97&&input.graph.missing.length===0);
 const seen=new Set(input.graph.toolchain_imports);
 for(const m of input.graph.topological_order){const r=[...input.graph.source_records,...input.graph.original_records].find(x=>x.module===m);
  check("topological:"+m,r.imports.every(x=>seen.has(x)));seen.add(m);
 }
 check("conditional_local_counterexample_scope",input.countermodel.status==="EXPLICIT_LOCAL_ARITHMETIC_WITNESS_NOT_A_CAP");
 return{schema:"p196-ten-one-three-fifteen-author-comparison-v1",status:"STATIC_SOURCE_API_LINEAGE_CHECKS_PASS_NOT_INVOKED",checks,check_count:checks.length,complete_subject_declarations:allDecl,complete_called_APIs:input.api.records,scope:{new_sources:3,public_declarations:7,print_commands:7,original_records:input.graph.original_records.length,source_records:input.graph.source_records.length,graph_nodes:input.graph.topological_order.length,reused_cell_cases:4},execution:{Lean_invocations:0,model_evaluations:0,selector_evaluations:0,original_payload_reads:0}};
}