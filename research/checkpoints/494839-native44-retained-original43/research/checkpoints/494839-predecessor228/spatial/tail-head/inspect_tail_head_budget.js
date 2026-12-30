function inspectTailHeadBudgetPacket(packet,H) {
 const checks=[],ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const files=packet.sources,api=packet.api,source=packet.subject;
 for(const f of files)ck("source_identity:"+f.module,same(H.pin(f.text),f.pin));
 for(const r of [...api.own,...api.called]){
  const f=files.find(x=>x.module===r.module);
  ck("record_source:"+r.qualified_name,!!f&&same(f.pin,r.source)&&f.path===r.source_file);
  ck("record_reconstruction:"+r.qualified_name,r.type+r.separator+r.body===r.full);
  for(const k of ["full","type","body"])ck("record_"+k+"_identity:"+r.qualified_name,same(H.pin(r[k]),r[k+"_pin"]));
  ck("record_span:"+r.qualified_name,!!f&&same(H.utf8(f.text).slice(r.span.start_byte,r.span.end_byte),H.utf8(r.full)));
 }
 const chunks=[...source.text.matchAll(/private def chunk(\d\d) : List PositionBudget := \[([\s\S]*?)\n\]/g)];
 ck("fifteen_chunks",chunks.length===15);
 const literalRows=[];
 for(let i=0;i<chunks.length;i++){
  ck("chunk_order:"+i,Number(chunks[i][1])===i);
  const rows=chunks[i][2].split("\n").filter(x=>x.trim().startsWith("⟨")).map(x=>{
   const raw=x.trim().replace(/,$/,"");if(!raw.endsWith("⟩"))throw Error("ROW_DELIMITER");
   return JSON.parse("["+raw.slice(1,-1)+"]");
  });
  ck("sixteen_rows:"+i,rows.length===16);literalRows.push(...rows);
 }
 ck("exact_240_literal_rows",literalRows.length===240);
 const fields=["coefficient_budget","low_carry_positions","high_carry_positions","low_digit_budget","high_digit_budget"];
 for(let i=0;i<240;i++){
  const r=packet.result.budgets[i];
  ck("retained_phase:"+i,r.phase===i);
  for(let j=0;j<5;j++)ck("retained_literal:"+i+":"+fields[j],same(literalRows[i]?.[j],r[fields[j]]));
 }
 const parts=[...source.text.matchAll(/private theorem checked(\d\d) :\n    \(List.range' (\d+) 16\)/g)];
 ck("fifteen_finite_parts",parts.length===15);
 for(let i=0;i<parts.length;i++)ck("finite_span:"+i,Number(parts[i][1])===i&&Number(parts[i][2])===16*i);
 const plain=source.text.replace(/\/-[\s\S]*?-\//g,"");
 ck("no_sorry_axiom_or_native_decide",!/\b(sorry|axiom|unsafe|native_decide)\b/.test(plain));
 ck("four_audits",[...source.text.matchAll(/^#print axioms /gm)].length===4);
 ck("own_declarations",api.own.length===39);
 ck("complete_called_records",api.called.length===27);
 ck("raw_result_identity",same(H.pin(packet.resultText),packet.resultPin));
 ck("lossless_result_parts",packet.parts.join("")===packet.resultText);
 ck("one_retained_execution",packet.execution.program_invocations===1||packet.execution.invocations===1||packet.invoked.count===1);
 ck("complete_feasible_result",packet.result.status==="COMPLETE_FEASIBLE_RELAXATION"&&packet.result.phase_count===240&&packet.result.offset===0);
 ck("no_full_normalization_in_original",packet.result.full_normalization_evaluations===0);
 ck("no_temporal_edges_in_original",packet.result.temporal_edge_evaluations===0);
 ck("not_caps_witness_qualified",api.qualification.includes("not normalization outputs or a caps witness"));
 ck("explicit_interior_counterexample",source.text.includes("theorem not_shared_quotient_words"));
 return {schema:"p196-tail-head-moment-budget-static-comparison-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",counts:{checks:checks.length,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length},checks,scope:"Saved literal, byte, API and custody comparisons only; finite Lean propositions and original arithmetic are not reevaluated.",new_arithmetic_evaluations:0,original_replays:0,native_invocations:0};
}
