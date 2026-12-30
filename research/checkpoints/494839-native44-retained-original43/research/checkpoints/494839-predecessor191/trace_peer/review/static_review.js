function reviewCodeOneThirdTrace(input,H) {
 const {source,refs,own,called,arithmetic,priorReview,priorAPI}=input;
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok,evidence)=>{checks.push({id,pass:!!ok,evidence});};
 const sources=[source,...refs];
 for(const d of sources){
  check("source_pin:"+d.module,eq(H.pin(d.text),d.pin),d.pin);
  check("source_readback:"+d.module,d.remote_full_readback===true,d.pin.git_blob);
 }
 check("arithmetic_pin",eq(H.pin(arithmetic.text),arithmetic.pin),arithmetic.pin);
 check("arithmetic_readback",arithmetic.remote_full_readback===true,arithmetic.pin.git_blob);
 check("prior_review_pin",eq(H.pin(priorReview.text),priorReview.pin),priorReview.pin);
 check("prior_review_closed",priorReview.value.status==="SOURCE_MATH_API_PEER_CLOSED_NATIVE_PENDING",priorReview.value.status);
 check("prior_API_pin",eq(H.pin(priorAPI.text),priorAPI.pin),priorAPI.pin);
 const ownNames=["at23","at24","at25","step22","step23","step24","caps_third_one_to25","caps_pending_third_one_to25","caps_gate_filtered_code_one_trace"];
 check("own_order",eq(own.map(x=>x.name),ownNames),own.map(x=>x.name));
 check("own_count",own.length===9,own.length);
 check("called_count",called.length===15,called.length);
 check("source_decl_names",eq([...source.text.matchAll(/^(?:def|theorem) ([A-Za-z0-9_]+)/gm)].map(x=>x[1]),ownNames),ownNames);
 for(const r of own.concat(called)){
  const d=sources.find(s=>s.pin.git_blob===r.source.git_blob);
  check("API_source:"+r.qualified_name,!!d&&eq(r.source,d.pin),r.source);
  check("API_reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full,{type:r.type_pin,body:r.body_pin});
  check("API_full_pin:"+r.qualified_name,eq(H.pin(r.full),r.full_pin),r.full_pin);
  check("API_type_pin:"+r.qualified_name,eq(H.pin(r.type),r.type_pin),r.type_pin);
  check("API_body_pin:"+r.qualified_name,eq(H.pin(r.body),r.body_pin),r.body_pin);
  check("API_char_interval:"+r.qualified_name,d&&d.text.slice(r.char_start,r.char_end)===r.full,{start:r.char_start,end:r.char_end});
  check("API_byte_interval:"+r.qualified_name,d&&H.utf8(d.text.slice(0,r.char_start)).length===r.start_byte&&H.utf8(d.text.slice(0,r.char_end)).length===r.end_byte,{start:r.start_byte,end:r.end_byte});
  check("API_module:"+r.qualified_name,d&&d.module===r.module,r.module);
 }
 const byName=n=>own.concat(called).find(x=>x.name===n);
 const data=JSON.parse(arithmetic.text),literal=n=>JSON.parse(byName(n).body.trim());
 const seed=literal("thirdOneRow"),a23=literal("at23"),a24=literal("at24"),a25=literal("at25");
 const expectedLayers=[{phase:22,rows:[seed]},{phase:23,rows:[a23]},{phase:24,rows:a24},{phase:25,rows:a25}];
 check("data_schema",data.schema==="p196-code1-third-exact-three-step-overapproximation-v1",data.schema);
 check("data_layers_exact_source_literals",eq(data.layers,expectedLayers),expectedLayers);
 check("data_input_exact_seed",eq(data.input.row,seed)&&data.input.phase===22&&data.input.actual_inlet===1&&eq(data.input.packed_bits,[1,0,0]),data.input);
 check("layer_counts",eq(data.layers.map(x=>x.rows.length),[1,1,2,2]),data.layers.map(x=>x.rows.length));
 check("layer_depths",eq(data.layers.map(x=>[...new Set(x.rows.map(r=>r.length))]),[[15],[15],[15],[14]]),data.layers.map(x=>[...new Set(x.rows.map(r=>r.length))]));
 check("saved_source_pins",eq(data.definition_sources,{
  Spec:refs.find(x=>x.module==="P196.W20ScalarT240.Spec").pin.git_blob,
  Partial:refs.find(x=>x.module==="P196.W20ScalarT240.ExceptionalPrefix").pin.git_blob,
  ActualForward:refs.find(x=>x.module==="P196.W20ScalarT240.ActualPrefixForward").pin.git_blob,
  GateThree:refs.find(x=>x.module==="P196.W20ScalarT240.ActualPackedCarryGates").pin.git_blob
 }),data.definition_sources);
 check("saved_step_phases",eq(data.steps.map(x=>x.phase),[22,23,24]),data.steps.map(x=>x.phase));
 check("saved_step_counts",eq(data.steps.map(x=>x.records.length),[1,2,4]),data.steps.map(x=>x.records.length));
 for(let i=0;i<data.steps.length;i++){
  const st=data.steps[i],src=expectedLayers[i].rows,dst=expectedLayers[i+1].rows;
  const domain=src.flatMap(q=>(i===0?[1]:[0,1]).map(c=>JSON.stringify([q,c]))).sort();
  const actual=st.records.map(r=>JSON.stringify([r.source,r.inlet])).sort();
  check("saved_domain_coverage:"+st.phase,eq(domain,actual),{expected:domain,actual});
  for(let j=0;j<st.records.length;j++){
   const r=st.records[j];
   check("saved_source_member:"+st.phase+":"+j,src.some(q=>eq(q,r.source)),r.source);
   check("saved_target_member:"+st.phase+":"+j,dst.some(q=>eq(q,r.target)),r.target);
   check("saved_inlet_bound:"+st.phase+":"+j,r.inlet===0||r.inlet===1,r.inlet);
   check("saved_gate_annotation:"+st.phase+":"+j,r.gate===true&&r.required===(i===0?1:0),{required:r.required,gate:r.gate});
  }
  check("saved_target_union:"+st.phase,eq([...new Set(st.records.map(r=>JSON.stringify(r.target)))].sort(),dst.map(q=>JSON.stringify(q)).sort()),dst);
 }
 const compact=s=>s.replace(/\s+/g,"");
 check("finite_step22_exact",compact(byName("step22").type)==="theoremstep22:forwardPrefix22thirdOneRow115=at23",byName("step22").type);
 check("finite_step23_exact",compact(byName("step23").type)==="theoremstep23:∀c:Fin2,[at23].all(funq=>decide(forwardPrefix23qc.val15∈at24))=true",byName("step23").type);
 check("finite_step24_exact",compact(byName("step24").type)==="theoremstep24:∀c:Fin2,at24.all(funq=>decide(forwardPrefix24qc.val14∈at25))=true",byName("step24").type);
 for(const n of ["step22","step23","step24"])check("finite_kernel_only:"+n,compact(byName(n).body)==="bydecide+kernel",byName(n).body);
 const prints=[...source.text.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]);
 check("prints_exact",eq(prints,ownNames.slice(3)),prints);
 check("no_forbidden_proof_commands",!/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(source.text.replace(/^#print axioms .*$/gm,"")),source.pin);
 check("direct_import",eq([...source.text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.Terminal22Selected16CodeOnePendingTwoExclusion"]),source.text.split("\n")[0]);
 check("namespace_exact",source.text.includes("namespace W20ScalarT240.Terminal22Selected16CodeOneThirdTrace\n")&&source.text.endsWith("end W20ScalarT240.Terminal22Selected16CodeOneThirdTrace\n"),source.module);
 const trace=byName("caps_third_one_to25");
 const actuals=own.slice(6);
 for(const r of actuals){
  const t=compact(r.type);
  check("same_actual_common_premises:"+r.name,t.includes("(width:Nat)(rows:List(ListNat))(hc:capsBwidthrows=true)(b:Nat)(hb:b=0∨b=80∨b=160)(hw15:15≤width)"),r.type);
  check("no_late_guards_or_saved_witness:"+r.name,!/\bh27\b|\bh36\b|CaseFacts|ProviderCertificate|saved|preimage/.test(r.type),r.type_pin);
 }
 check("trace_actual_H15",trace.body.includes("have hactual' : c.val=highCarry (b+22) (rows.getD (b+22) []) 15 := hactual")&&trace.body.includes("have hc1 : c.val=1 := hactual'.trans hin"),trace.body_pin);
 check("highCarry_definitional",compact(byName("highCarry").body)==="(norm(Q.dropj).reverse(scalarCarryt)).2",byName("highCarry").full);
 check("caps_forward_actual_suffix",byName("caps_forward_prefix").type.includes("c.val = (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2"),byName("caps_forward_prefix").type);
 check("trace_first_call",compact(trace.body).includes("caps_forward_prefixwidthrowshcbhb22(bydecide)15(bydecide)hw1515(bydecide)"),trace.body_pin);
 check("trace_second_call",compact(trace.body).includes("caps_forward_memwidthrowshcbhb23(bydecide)15(bydecide)hw1515(bydecide)[at23]at24(List.mem_singleton.mprh23)step23"),trace.body_pin);
 check("trace_third_call",compact(trace.body).includes("caps_forward_memwidthrowshcbhb24(bydecide)15(bydecide)hw1514(bydecide)at24at25h24step24"),trace.body_pin);
 check("advance_exact_definition",compact(byName("advance").body)==="ift%4=0then1else0",byName("advance").full);
 check("forwardPrefix_exact_definition",compact(byName("forwardPrefix").body)==="((partialRaws srcc).drop(advances)).taker".replace(/\s/g,""),byName("forwardPrefix").full);
 check("forward_mem_covers_both_actual_bits",byName("caps_forward_mem").type.includes("∀ c : Fin 2")&&byName("caps_forward_mem").body.includes("obtain ⟨c, _, hout⟩ := caps_forward_prefix"),byName("caps_forward_mem").full);
 check("pending_actual_supplier",compact(byName("caps_pending_third_one_to25").body)==="byhaveexactRow:=caps_pending_third_one_exactwidthrowshcbhbhw15hcodehmemexactcaps_third_one_to25widthrowshcbhbhw15exactRow.1exactRow.2",byName("caps_pending_third_one_to25").body);
 check("final_same_cover_supplier",byName("caps_gate_filtered_code_one_trace").body.includes("width rows hc b hb hw15 hcode hcover with hFresh | hThird"),byName("caps_gate_filtered_code_one_trace").body_pin);
 check("final_fresh_retained",byName("caps_gate_filtered_code_one_trace").body.includes("exact Or.inl hFresh"),byName("caps_gate_filtered_code_one_trace").body_pin);
 check("final_trace_same_row",byName("caps_gate_filtered_code_one_trace").body.includes("caps_third_one_to25 width rows hc b hb hw15 hThird.1 hThird.2")&&byName("caps_gate_filtered_code_one_trace").body.includes("⟨hThird.1,hThird.2,trace.1,trace.2.1,trace.2.2⟩"),byName("caps_gate_filtered_code_one_trace").body_pin);
 check("no_exclusion_conclusion",actuals.every(r=>!r.type.includes("False")),actuals.map(r=>r.type_pin));
 check("data_qualification_retained",data.qualification.includes("overapproximation")&&data.qualification.includes("no actual cap existence")&&data.qualification.includes("no old temporal query/model/4238/1512 replay"),data.qualification);
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-code1-third-trace-independent-comparison-v1",status:failures.length?"FAIL":"PASS",counts:{checks:checks.length,failed:failures.length,own:own.length,called:called.length,full_Lean_texts:sources.length,prints:prints.length,saved_records:data.steps.reduce((n,s)=>n+s.records.length,0)},source:source.pin,arithmetic:arithmetic.pin,prior_review:priorReview.pin,own,called,source_inventory:sources.map(d=>({module:d.module,path:d.path,...d.pin})),saved_layers:expectedLayers,saved_steps:data.steps,checks,failures,activity:{source_invocations:0,finite_evaluations:0,transition_evaluations:0,model_replays:0,host_probes:0,native_calls:0}};
}