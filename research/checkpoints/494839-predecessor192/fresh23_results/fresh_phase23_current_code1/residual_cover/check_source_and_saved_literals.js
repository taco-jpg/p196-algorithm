function checkFreshPhase23ResidualPacket() {
  const H=eval("("+load("semantic_hashing_source")+")")();
  const E=eval("("+load("semantic_lastcolumn_slice_declaration_reader_source")+")");
  const P=eval("("+load("semantic_fresh_literal_projector_source")+")");
  const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[],ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
  const old=load("semantic_fresh23_code1_api_artifact"),gen=load("semantic_fresh23_code1_residual_generation");
  const original=load("semantic_fresh23_code1_original_result"),result=original.value,input=load("semantic_fresh23_code1_input_artifact").value;
  const projection=load("semantic_fresh23_code1_residual_projection");
  const obstruction=load("semantic_fresh23_code1_obstruction_source");
  const news=[obstruction,...gen.sources];
  const map=[...load("semantic_fresh23_code1_source_map"),...news];
  ck("source_map.unique_modules",new Set(map.map(s=>s.module)).size===map.length);
  for(const s of map)ck("whole_source."+s.module,same(H.pin(s.text),s.pin));
  const own=news.flatMap(s=>E(s.text,s.module,s.path,ck).map(r=>({...r,role:"own_current",status:"SOURCE_ONLY_NOT_INVOKED"})));
  const retained=clone(old.value.records);
  for(const r of retained){
    const s=map.find(x=>x.pin.git_blob===r.source.git_blob);
    ck("retained.source."+r.qualified_name,!!s);
    const bytes=H.utf8(s.text),part=H.utf8(r.full);
    ck("retained.interval."+r.qualified_name,same(bytes.slice(r.start_byte,r.end_byte),part));
    ck("retained.reconstruct."+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("retained.pins."+r.qualified_name,same(H.pin(r.full),r.full_pin)&&same(H.pin(r.type),r.type_pin)&&same(H.pin(r.body),r.body_pin));
  }
  const records=[...retained,...own];
  ck("full_API.unique_kernel_names",new Set(records.map(r=>r.qualified_name)).size===records.length);
  const byName=(name,suffix)=>own.find(r=>r.name===name&&(!suffix||r.module.endsWith(suffix)));
  ck("counts.current_own111",own.length===111);
  ck("counts.retained63",retained.length===63);
  ck("result.complete_false",result.outcome==="COMPLETE"&&result.claim_holds===false);
  ck("result.complete2966",result.traces.length===2966&&input.source_rows.length===1483);
  ck("result.missing67",result.missing_target_ordinals.length===67);
  ck("result.no_replay_fields",result.old_4238_attempt_read===false&&result.old_1512_projection_repeated===false&&result.recursive_search_calls===0&&result.native_invocations===0);
  const rows=projection.value.records.map(r=>r.row),key=q=>JSON.stringify(q),set=new Set(rows.map(key));
  ck("residual.exact54",rows.length===54&&set.size===54);
  ck("residual.provenance_original",same(projection.value.original_result,original.pin));
  const seenMissing=[];
  const savedStatus={covered:0,missing:0};
  for(let i=0;i<result.traces.length;i++){
    const t=result.traces[i];
    ck("trace.identity."+i,t.ordinal===i&&t.source_index===Math.floor(i/2)&&t.inward===i%2&&same(t.source,input.source_rows[t.source_index]));
    // Stored flags are read, not recomputed. No arithmetic, edge, gate or guard function is called.
    const savedCovered=t.membership.one||t.membership.two||t.membership.three;
    if(savedCovered)savedStatus.covered++;else savedStatus.missing++;
    ck("trace.saved_implication_flag."+i,t.implication===savedCovered&&t.antecedent===true);
    if(!savedCovered){seenMissing.push(i);ck("trace.missing_target_in_literal_delta."+i,set.has(key(t.target)));}
  }
  ck("trace.missing_ordinals_exact",same(seenMissing,result.missing_target_ordinals));
  ck("trace.original_status_counts",savedStatus.covered===2899&&savedStatus.missing===67);
  const allOrdinals=[];
  for(let i=0;i<projection.value.records.length;i++){
    const r=projection.value.records[i];
    ck("residual.shape."+i,r.row.length===15&&r.row.every(x=>Number.isInteger(x)&&0<=x&&x<=18));
    const expected=result.missing_target_ordinals.filter(o=>same(result.traces[o].target,r.row));
    ck("residual.exact_trace_correspondence."+i,same(r.trace_ordinals,expected));
    ck("residual.exact_source_correspondence."+i,same(r.source_indices,expected.map(o=>result.traces[o].source_index)));
    ck("residual.exact_inlet_correspondence."+i,same(r.inlets,expected.map(o=>result.traces[o].inward)));
    allOrdinals.push(...r.trace_ordinals);
    if(i)ck("residual.strict_lex_order."+i,rows[i-1].some((x,j)=>x<r.row[j]&&rows[i-1].slice(0,j).every((y,k)=>y===r.row[k])));
  }
  ck("residual.each_missing_once",same(allOrdinals.sort((a,b)=>a-b),result.missing_target_ordinals));
  const literalRows=JSON.parse(byName("residual24Rows").body.trim());
  ck("definition.exact_residual_list",same(literalRows,rows));
  const literalTree=P(byName("residual24Tree"));
  ck("definition.exact_residual_tree_literals",same(literalTree.rows,rows));
  ck("definition.tree54",literalTree.syntax.node_tokens===54&&literalTree.syntax.empty_tokens===55);
  const sourceParts=[];
  for(let i=0;i<47;i++){
    const suffix=String(i).padStart(2,"0"),part=byName("sourcePart"+suffix),theorem=byName("part"+suffix);
    const vals=JSON.parse(part.body.trim()),expected=input.source_rows.slice(i*32,Math.min((i+1)*32,1483));
    ck("partition.rows."+suffix,same(vals,expected));sourceParts.push(...vals);
    ck("partition.proof."+suffix,theorem.full==="theorem part"+suffix+" : stepClaim sourcePart"+suffix+" := by\n  unfold stepClaim guardedTripleForestStepClaim\n  decide +kernel\n");
  }
  ck("partition.full1483",same(sourceParts,input.source_rows));
  const union=byName("all_sources");
  ck("partition.46_append_calls",(union.body.match(/append_guarded_triple_sources 23/g)||[]).length===46);
  ck("partition.explicit_right_association",!union.body.includes("and_assoc")&&union.body.includes("simpa only [source_partition] using h00"));
  ck("certificate.target_join",byName("threeTarget24").body.trim()===".join (.leaf Terminal22Selected16Fresh.forced24_0Tree) (.leaf residual24Tree)");
  ck("certificate.source_gate_guard",byName("stepClaim").body.includes("guardedTripleForestStepClaim 23 srcs")&&byName("stepClaim").body.includes("(gateThree 1) (oneGuard 24)"));
  ck("certificate.no_extra_antecedent",!byName("stepClaim").body.includes("→")&&!byName("stepClaim").body.includes("¬"));
  ck("certificate.full_source",byName("CorrectedCertificate").body.trim()==="stepClaim Terminal22Selected16Fresh.forced23_1At");
  ck("certificate.closed_binding",byName("corrected_certificate").body.trim()==="by\n  exact all_sources");
  const first=result.traces[result.missing_target_ordinals[0]];
  ck("counterexample.exact_saved_source",same(JSON.parse(byName("witnessSource").body.trim()),first.source));
  ck("counterexample.exact_saved_inlet",byName("witnessInlet").body.trim()==="⟨"+first.inward+", by decide⟩");
  ck("counterexample.exact_saved_target",byName("witness_target_exact").type.includes(JSON.stringify(first.target)));
  ck("counterexample.refutes_only_certificate",byName("certificate_impossible").type.trim()==="theorem certificate_impossible : ¬ Certificate");
  ck("counterexample.applies_actual_finite_antecedents",byName("certificate_impossible").body.includes("(h witnessInlet)")&&byName("certificate_impossible").body.includes("witness_facts.1 witness_facts.2.1")&&byName("certificate_impossible").body.includes("witness_facts.2.2.1"));
  const diffs=[];
  for(const [newName,oldName] of [["caps_step23_to_cover","caps_step23_of_certificate"],["caps_code3_to_phase24_cover","caps_code3_to_phase24_of_certificate"]]){
    const n=byName(newName),o=retained.find(r=>r.name===oldName);
    const expected=o.type.replace("theorem "+oldName,"theorem "+newName).replace("    (hcertificate : Certificate)\n","").trimEnd()+" ∨\n    (rows.getD (b+24) []).take 15 ∈ residual24Rows";
    ck("actual.full_statement_delta."+newName,n.type.trimEnd()===expected);
    ck("actual.same_original_carries."+newName,n.type.includes("2*highCarry (b+23)")&&n.type.includes("4*highCarry (b+24)")&&n.type.includes("(code : Fin 8)")&&n.type.includes("(hw15 : 15≤width)"));
    diffs.push({old:o.qualified_name,new:n.qualified_name,old_type:o.type,new_type:n.type,operations:["rename theorem","remove only false broad Certificate premise","append exact residual24 alternative"],original_type_pin:o.type_pin,current_type_pin:n.type_pin});
  }
  const a=byName("caps_step23_to_cover");
  ck("actual.same_phase23_gate",a.body.includes("gates.2.1.2.2")&&a.body.includes("(code.val/2)%2=1"));
  ck("actual.same_phase24_guard",a.body.includes("hsrc hgate guards.2.1 corrected_certificate"));
  ck("actual.same_23_to24_transport",a.body.includes("23 (by decide) 15 (by decide) hw15")&&a.body.includes("threeTarget24"));
  ck("actual.exact_join_split",a.body.includes("[threeTarget24,forestMembers,List.mem_append]")&&a.body.includes("[members_residual24Tree]"));
  ck("actual.prior_code3_reused",byName("caps_code3_to_phase24_cover").body.includes("Terminal22Selected16FreshCode3Actual.caps_step22_to_fresh23")&&!byName("caps_code3_to_phase24_cover").body.includes("decide +kernel"));
  const sourceDescriptors=[load("semantic_fresh23_code1_contract_source"),...news].map(s=>{
    const namespace=s.text.match(/^namespace (\S+)/m)?.[1];
    const printed=[...s.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
    const ownR=records.filter(r=>r.module===s.module);
    for(const name of printed)ck("print.exact_endpoint."+s.module+"."+name,ownR.some(r=>r.name===name));
    ck("source.no_escape."+s.module,!/\b(?:sorry|admit|axiom|unsafe|implemented_by|extern)\b/.test(s.text.replace(/^#print axioms .*$/gm,"")));
    return {module:s.module,path:s.path,pin:s.pin,namespace,imports:[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),source_print_commands:printed.map(n=>"#print axioms "+n),printed_declarations:printed.map(n=>namespace+"."+n),declarations:ownR.map(r=>({qualified_name:r.qualified_name,type_pin:r.type_pin,body_pin:r.body_pin})),native_status:"SOURCE_ONLY_NOT_INVOKED"};
  });
  ck("print.all59",sourceDescriptors.reduce((n,s)=>n+s.printed_declarations.length,0)===59);
  const sourceMap=map.map(s=>({module:s.module,path:s.path,pin:s.pin,imports:[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),qualification:"EXACT_SOURCE_NO_NEW_NATIVE_ACCEPTANCE"}));
  return {
    api:{schema:"p196-fresh-phase23-code1-residual-complete-api-v1",records,source_map:sourceMap,counts:{own_current:111,own_retained_conditional:3,called_retained:60,total:174,whole_sources:32,current_sources:5,retained_conditional_sources:1,prints:59},prior_preparation_api:old.pin,standard_library_uses:["List.all_eq_true","of_decide_eq_true","List.mem_append"],qualification:"Complete own and called project declarations; standard-library names are listed, not a new standard-library source audit. All new Lean proofs remain uninvoked."},
    sources:{schema:"p196-fresh-phase23-code1-residual-source-index-v1",records:sourceDescriptors,build_order:sourceDescriptors.map(s=>s.module),counts:{sources:6,new_sources:5,retained_conditional_sources:1,prints:59},status:"SOURCE_ONLY_NOT_INVOKED"},
    partitions:{schema:"p196-fresh-phase23-code1-residual-partitions-v1",source:load("semantic_fresh23_code1_input_artifact").pin,original_result:original.pin,parts:gen.parts,residual_projection:projection.pin,tree_projection:literalTree,counts:gen.counts},
    comparison:{schema:"p196-fresh-phase23-code1-residual-static-comparison-v1",original_result:original.pin,original_counts:result.counts,saved_membership_counts:savedStatus,checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),full_statement_deltas:diffs,source_descriptors:sourceDescriptors,qualification:"Only existing saved flags, literal vectors, source bytes and theorem structure were compared. No original or corrected finite predicate, arithmetic transition, classifier, search or Lean source was executed."}
  };
}