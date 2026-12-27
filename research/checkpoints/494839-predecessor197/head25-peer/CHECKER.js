function reviewHead25Through27Sources(bundle,H) {
 const checks=[];
 const ck=(name,ok,detail=null)=>{checks.push({name,ok:!!ok,detail});if(!ok)throw Error(name);};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const sources=new Map(bundle.sources.map(s=>[s.pin.git_blob,s]));
 for(const s of bundle.sources) {
  ck("whole.source."+s.metadata.module,eq(H.pin(s.text),s.metadata.pin));
  ck("whole.pin."+s.metadata.module,eq(s.pin,s.metadata.pin));
 }
 for(const r of bundle.api.records){
  const s=sources.get(r.source.git_blob),b=H.utf8(s.text),full=H.utf8(r.full);
  ck("api.source."+r.qualified_name,eq(r.source,s.pin));
  ck("api.span."+r.qualified_name,r.end_byte-r.start_byte===full.length&&full.every((x,i)=>b[r.start_byte+i]===x));
  ck("api.reconstruct."+r.qualified_name,r.type+r.separator+r.body===r.full);
  ck("api.full_pin."+r.qualified_name,eq(H.pin(r.full),r.full_pin));
  ck("api.type_pin."+r.qualified_name,eq(H.pin(r.type),r.type_pin));
  ck("api.body_pin."+r.qualified_name,eq(H.pin(r.body),r.body_pin));
 }
 const pure=sources.get("2de3c61f5dee720fcb82a4aec68c18769818af9b").text;
 const actual=sources.get("6693ebbe36832a222b313ec75f1ee01b610595de").text;
 const get=(module,name)=>bundle.api.records.find(r=>r.module===module&&r.name===name);
 const M="P196.W20ScalarT240.Terminal22Selected16FreshHead25Through27";
 const head=get(M,"head25"),p26=get(M,"pAt26"),p27=get(M,"pAt27");
 const literal=r=>JSON.parse(r.body.trim());
 const rows25=[literal(head)],rows26=literal(p26),rows27=literal(p27);
 const layerRows=[rows25,rows26,rows27];
 for(let i=0;i<3;i++){
  ck("literal.phase"+(25+i),eq(layerRows[i],bundle.result.layers[i].rows));
  ck("saved.layer.phase"+(25+i),bundle.result.layers[i].phase===25+i);
  ck("saved.layer.depth"+(25+i),bundle.result.layers[i].depth===12);
  ck("literal.depth"+(25+i),layerRows[i].every(r=>r.length===12));
 }
 ck("saved.complete",bundle.result.outcome==="COMPLETE");
 ck("saved.pairs",bundle.result.pairs===6&&bundle.result.traces.length===6);
 ck("saved.node_count",bundle.result.node_count===5);
 ck("saved.no.filters",bundle.result.filtering==="NONE: every source and both Fin2 inlets retained");
 for(const s of [25,26]){
  const src=layerRows[s-25],dst=layerRows[s-24];
  for(let i=0;i<src.length;i++){
   const traces=bundle.result.traces.filter(t=>t.phase===s&&t.source_index===i);
   ck("saved.both_inlets."+s+"."+i,eq(traces.map(t=>t.inlet).sort(),[0,1]));
   for(const t of traces){
    ck("saved.source.literal."+t.ordinal,eq(t.source,src[i]));
    ck("saved.target.literal."+t.ordinal,dst.some(q=>eq(q,t.target)));
    ck("saved.raw_drop.literal."+t.ordinal,eq(t.raw,t.dropped)&&eq(t.dropped,t.target));
    ck("saved.source_target_lengths."+t.ordinal,t.source.length===12&&t.target.length===12);
   }
  }
 }
 const forward=get("P196.W20ScalarT240.ActualPrefixForward","caps_forward_mem");
 ck("forward.full_actual_quantifier",forward.type.includes("(hc : capsB width rows = true)")&&forward.type.includes("hkw : k ≤ width"));
 ck("forward.same_row_source",forward.type.includes("(rows.getD (b+s) []).take k ∈ srcs"));
 ck("forward.same_row_destination",forward.type.includes("(rows.getD (b+(s+1)) []).take r ∈ dsts"));
 ck("forward.universal_inlet",forward.type.includes("hstep : ∀ c : Fin 2"));
 for(const s of [25,26]){
  const r=get(M,"step"+s);
  ck("step.full_finite_forall."+s,r.type.includes("∀ c : Fin 2,"));
  ck("step.exact_phase."+s,r.type.includes("forwardPrefix "+s+" q c.val 12"));
  ck("step.exact_source."+s,r.type.includes(s===25?"[head25].all":"pAt26.all"));
  ck("step.exact_target."+s,r.type.includes(s===25?"∈ pAt26":"∈ pAt27"));
  ck("step.full_explicit_bool_goal."+s,r.type.trimEnd().endsWith("=true"));
  ck("step.kernel_proof_only."+s,r.body.trim()==="by\n  decide +kernel");
  ck("step.not_opaque_custom_prop."+s,!/forestStepClaim|treeStepClaim|Certificate/.test(r.type));
 }
 const pureActual=get(M,"caps_head25_endpoint27");
 ck("pure.actual.width12",pureActual.type.includes("(hw12 : 12≤width)"));
 ck("pure.actual.head25",pureActual.type.includes("(h25 : (rows.getD (b+25) []).take 12=head25)"));
 ck("pure.actual.horizon",pureActual.type.includes("(rows.getD (b+27) []).take 12∈pAt27"));
 ck("pure.actual.two_calls",(pureActual.body.match(/caps_forward_mem width rows hc b hb/g)||[]).length===2);
 ck("pure.actual.first_call",pureActual.body.includes("25 (by decide) 12 (by decide) hw12 12 (by decide)"));
 ck("pure.actual.second_call",pureActual.body.includes("26 (by decide) 12 (by decide) hw12 12 (by decide)"));
 ck("pure.actual.first_membership",pureActual.body.includes("by simpa only [List.mem_singleton] using h25"));
 ck("pure.actual.second_membership",pureActual.body.includes("pAt26 pAt27 h26 step26"));
 const parent=get("P196.W20ScalarT240.Terminal22Selected16FreshResidual25Actual","caps_step24_head25");
 const wrapper=get("P196.W20ScalarT240.Terminal22Selected16FreshResidual27Actual","caps_residual24_endpoint27");
 const binder=t=>t.slice(t.indexOf("    (width : Nat)"),t.lastIndexOf(" :\n"));
 ck("wrapper.all_binders_exact",binder(parent.type)===binder(wrapper.type));
 ck("wrapper.exact_parent_call",wrapper.body.includes("width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc"));
 ck("wrapper.exact_leaf_call",wrapper.body.includes("width rows hc b hb (by omega) h25"));
 ck("wrapper.no_code_choice",!/(?:Fin\.ofNat|⟨[0-7],|let code|have code)/.test(wrapper.body));
 ck("wrapper.width_implication",15>=12);
 ck("head25.two_definitions_identical",head.full===get("P196.W20ScalarT240.Terminal22Selected16FreshResidual25Defs","head25").full);
 for(const record of bundle.index.records){
  const s=sources.get(record.pin.git_blob),imports=[...s.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("index.imports."+record.module,eq(imports,record.imports));
  ck("index.namespace."+record.module,s.text.includes("namespace "+record.namespace+"\n"));
  const prints=[...s.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>"#print axioms "+m[1]);
  ck("index.prints."+record.module,eq(prints,record.source_print_commands));
  ck("index.print_names."+record.module,eq(prints.map(p=>record.namespace+"."+p.slice(14)),record.axiom_commands));
  ck("index.source_status."+record.module,record.status==="SOURCE_ONLY_NOT_INVOKED");
  ck("source.no_escape."+record.module,!/\bsorry\b|\badmit\b|native_decide|unsafe|run_tac/.test(s.text));
 }
 ck("module.namespace_distinction",bundle.index.records[1].module.endsWith("Residual27Actual")&&bundle.index.records[1].namespace.endsWith("Residual27"));
 ck("execution.exact_program",bundle.execution.program.git_blob==="03eaee3e3d617c45c91eb7f033d270d77064b551");
 ck("execution.one_original",bundle.execution.original_calls===1&&bundle.execution.retries===0);
 ck("execution.no_native",bundle.execution.native_calls===0&&bundle.execution.old4238_attempt_reads===0);
 ck("execution.result_pin",eq(bundle.execution.result,bundle.result_pin));
 ck("forward.qualification_preserved",bundle.api.qualified_forward.includes("qualified local"));
 return {schema:"p196-head25-through27-independent-source-comparison-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,
  counts:{checks:checks.length,pass:checks.filter(c=>c.ok).length,whole_sources:bundle.sources.length,full_API_records:bundle.api.records.length,own_declarations:7,subject_modules:2,prints:4,saved_trace_joins:6},
  reused_program_peer:bundle.program_peer,
  own_complete_declarations:bundle.api.records.filter(r=>r.module===M||r.module.endsWith("FreshResidual27Actual")),
  called_complete_declarations:bundle.api.records.filter(r=>r.module!==M&&!r.module.endsWith("FreshResidual27Actual")),
  full_source_map:bundle.sources.map(s=>({module:s.metadata.module,pin:s.pin,path:s.metadata.path,imports:[...s.text.matchAll(/^import (.+)$/gm)].map(m=>m[1])})),
  qualifications:{no_transition_replay:true,no_finite_predicate_evaluation:true,no_Lean_or_native_call:true,no_old4238_attempt_read:true,upstream_forward:bundle.api.qualified_forward,source_correctness_only:true}};
}
