function checkResidual25Packet() {
  const H=eval("("+load("semantic_hashing_source")+")")();
  const E=eval("("+load("semantic_lastcolumn_slice_declaration_reader_source")+")");
  const P=eval("("+load("semantic_fresh_literal_projector_source")+")");
  const clone=x=>JSON.parse(JSON.stringify(x)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),key=x=>JSON.stringify(x);
  const checks=[],ck=(id,pass,detail)=>{checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);};
  const prior=load("semantic_residual24_api_artifact"),gen=load("semantic_residual25_generation");
  const original=load("semantic_residual24_original_result"),R=original.value;
  const input=load("semantic_residual24_input_artifact"),I=input.value;
  const missing=load("semantic_residual24_missing_projection");
  const news=gen.sources,map=[...load("semantic_residual24_prepared").sourceMap,...news];
  ck("whole_source.unique39",map.length===39&&new Set(map.map(s=>s.module)).size===39);
  for(const s of map)ck("whole_source."+s.module,same(H.pin(s.text),s.pin));
  const own=news.flatMap(s=>E(s.text,s.module,s.path,ck).map(r=>({...r,role:"own_saved_result_source",native_status:"SOURCE_ONLY_NOT_INVOKED"})));
  const append=clone(load("semantic_fresh23_code1_api_artifact").value.records.find(r=>r.name==="append_guarded_triple_sources"));
  const retained=[...clone(prior.value.records),append];
  ck("retained.prior73_exact",same(retained.slice(0,73),prior.value.records));
  ck("retained.append_exact",same(append,load("semantic_fresh23_code1_api_artifact").value.records.find(r=>r.name==="append_guarded_triple_sources")));
  for(const r of [...retained,...own]){
    const s=map.find(x=>x.pin.git_blob===r.source.git_blob);
    ck("api.source."+r.qualified_name,!!s);
    const bytes=H.utf8(s.text);
    ck("api.interval."+r.qualified_name,same(bytes.slice(r.start_byte,r.end_byte),H.utf8(r.full)));
    ck("api.reconstruct."+r.qualified_name,r.type+r.separator+r.body===r.full);
    ck("api.full_pin."+r.qualified_name,same(H.pin(r.full),r.full_pin));
    ck("api.type_pin."+r.qualified_name,same(H.pin(r.type),r.type_pin));
    ck("api.body_pin."+r.qualified_name,same(H.pin(r.body),r.body_pin));
  }
  const records=[...retained,...own],get=name=>own.find(r=>r.name===name);
  ck("api.counts",own.length===22&&retained.length===74&&records.length===96);
  ck("api.unique",new Set(records.map(r=>r.qualified_name)).size===96);
  ck("original.pin",same(H.pin(original.text),original.pin));
  ck("original.complete_false",R.outcome==="COMPLETE"&&R.claim_holds===false);
  ck("original.scope",R.traces.length===108&&I.source_rows.length===54&&I.scope.phase===24&&I.scope.target_phase===25);
  ck("original.no_replay",R.old_4238_attempt_read===false&&R.old_1512_projection_repeated===false&&R.recursive_search_calls===0&&R.native_invocations===0);
  ck("projection.original_pin",same(missing.value.original_result,original.pin));
  const rows=gen.residual_targets.map(x=>x.row),seen=new Set(rows.map(key));
  ck("residual44.exact_saved_projection",same(gen.residual_targets,missing.value.targets)&&rows.length===44&&seen.size===44);
  const missingOrd=[],saved={gate_true:0,edge_true:0,guard_true:0,antecedent_true:0,covered:0,missing:0,gate_rejected:0};
  for(let n=0;n<R.traces.length;n++){
    const t=R.traces[n];
    ck("trace.identity."+n,t.ordinal===n&&t.source_index===Math.floor(n/2)&&t.inward===n%2&&same(t.source,I.source_rows[t.source_index]));
    const flags={gate:t.gate.value,edge:t.edge.value,guard:t.target_guard};
    ck("trace.flags_boolean."+n,Object.values(flags).every(x=>typeof x==="boolean"));
    ck("trace.saved_antecedent."+n,t.antecedent===(flags.gate&&flags.edge&&flags.guard));
    const covered=t.membership.one||t.membership.two||t.membership.three;
    ck("trace.saved_implication."+n,t.implication===(!t.antecedent||covered));
    ck("trace.projected_prefixes."+n,same(t.one_prefix,t.target.slice(0,12))&&same(t.two_prefix,t.target.slice(0,13)));
    if(flags.gate)saved.gate_true++;else saved.gate_rejected++;
    if(flags.edge)saved.edge_true++;if(flags.guard)saved.guard_true++;
    if(t.antecedent)saved.antecedent_true++;
    if(covered)saved.covered++;
    if(t.antecedent&&!covered){missingOrd.push(n);saved.missing++;ck("trace.residual_literal."+n,seen.has(key(t.target)));}
  }
  ck("saved.counts",same(saved,{gate_true:89,edge_true:108,guard_true:108,antecedent_true:89,covered:0,missing:89,gate_rejected:19}));
  ck("saved.missing_ordinals",same(missingOrd,R.missing_target_ordinals));
  const coveredOrdinals=[],contexts=[];
  for(let n=0;n<gen.residual_targets.length;n++){
    const r=gen.residual_targets[n],ords=missingOrd.filter(o=>same(R.traces[o].target,r.row));
    ck("target.shape."+n,r.row.length===14&&r.row.every(x=>Number.isInteger(x)&&0<=x&&x<=18));
    ck("target.ordinals."+n,same(r.trace_ordinals,ords));
    ck("target.source_indices."+n,same(r.source_indices,ords.map(o=>R.traces[o].source_index)));
    ck("target.inlets."+n,same(r.inlets,ords.map(o=>R.traces[o].inward)));
    ck("target.common_head."+n,same(r.row.slice(0,12),gen.head25));
    if(n)ck("target.strict_order."+n,rows[n-1].some((x,j)=>x<r.row[j]&&rows[n-1].slice(0,j).every((y,k)=>y===r.row[k])));
    coveredOrdinals.push(...ords);
    contexts.push({...clone(r),phase24_contexts:ords.map(o=>{
      const t=R.traces[o],c=I.source_contexts[t.source_index];
      ck("context.source_identity."+o,c.source_index===t.source_index&&same(c.source,t.source));
      return {trace_ordinal:o,actual_inlet:t.inward,source_index:t.source_index,source_context:clone(c)};
    })});
  }
  ck("target.all89_once",same(coveredOrdinals.sort((a,b)=>a-b),missingOrd));
  ck("literal.residual25Rows",same(JSON.parse(get("residual25Rows").body.trim()),rows));
  const literalTree=P(get("residual25Tree"));
  ck("literal.residual25Tree",same(literalTree.rows,rows));
  ck("literal.tree44",literalTree.syntax.node_tokens===44&&literalTree.syntax.empty_tokens===45);
  ck("literal.head25",same(JSON.parse(get("head25").body.trim()),gen.head25)&&same(gen.head25,[8,12,10,5,11,10,9,13,16,11,11,8]));
  const sourceParts=[];
  for(let n=0;n<2;n++){
    const suffix=String(n).padStart(2,"0"),vals=JSON.parse(get("sourcePart"+suffix).body.trim()),exp=I.source_rows.slice(n*32,Math.min((n+1)*32,54));
    ck("part.rows."+suffix,same(vals,exp));sourceParts.push(...vals);
    ck("part.proof."+suffix,get("part"+suffix).full==="theorem part"+suffix+" : stepClaim sourcePart"+suffix+" := by\n  unfold stepClaim guardedTripleForestStepClaim\n  decide +kernel\n");
  }
  ck("part.all54",same(sourceParts,I.source_rows));
  ck("part.partition_rfl",get("source_partition").body.trim()==="by\n  rfl");
  ck("certificate.exact_gate_guard",get("stepClaim").body.includes("guardedTripleForestStepClaim 24 srcs")&&get("stepClaim").body.includes("(gateThree 0) (oneGuard 25)"));
  ck("certificate.only_residual_destination",get("stepClaim").body.includes("(.leaf .empty) (.leaf .empty) (.leaf residual25Tree)"));
  ck("certificate.one_explicit_append",(get("certificate").body.match(/append_guarded_triple_sources/g)||[]).length===1&&get("certificate").body.includes("sourcePart00 sourcePart01")&&get("certificate").body.includes("part00 part01")&&get("certificate").body.includes("simpa only [source_partition] using h"));
  const first=R.traces[R.missing_target_ordinals[0]];
  ck("counterexample.saved_source",same(JSON.parse(get("witnessSource").body.trim()),first.source));
  ck("counterexample.saved_inlet",get("witnessInlet").body.trim()==="⟨"+first.inward+", by decide⟩");
  ck("counterexample.saved_target",get("witness_target_exact").type.includes(key(first.target)));
  ck("counterexample.certificate_only",get("certificate_impossible").type.trim()==="theorem certificate_impossible : ¬ Certificate");
  ck("counterexample.complete_antecedents",get("certificate_impossible").body.includes("witness_facts.1 witness_facts.2.1 witness_facts.2.2.1"));
  ck("counterexample.membership_false",get("certificate_impossible").body.includes("rw [witness_facts.2.2.2] at membership"));
  ck("common_head.closed_finite",get("residual25_prefix_all").body.trim()==="by\n  decide +kernel");
  ck("common_head.membership",get("residual25_prefix").body.includes("List.all_eq_true.mp residual25_prefix_all q hq"));
  const old=retained.find(r=>r.name==="caps_step24_of_certificate");
  const base=old.type.replace("    (hcertificate : Certificate)\n","");
  const oldHyp=base.slice(base.indexOf("    (width"),base.lastIndexOf(") :")+1);
  const diffs=[];
  for(const name of ["caps_step24_to_residual25","caps_step24_to_cover","caps_step24_head25"]){
    const r=get(name),hyp=r.type.slice(r.type.indexOf("    (width"),r.type.lastIndexOf(") :")+1);
    ck("actual.same_hypotheses."+name,hyp===oldHyp);
    ck("actual.same_full_code."+name,r.type.includes("(code : Fin 8)")&&r.type.includes("2*highCarry (b+23)")&&r.type.includes("4*highCarry (b+24)")&&r.type.includes("(hremaining : code.val/2=1)"));
    diffs.push({old:old.qualified_name,current:r.qualified_name,original_type:old.type,current_type:r.type,old_type_pin:old.type_pin,current_type_pin:r.type_pin,changes:["rename endpoint","remove only false Certificate premise","strengthen result using exact44 literal destination"]});
  }
  const a=get("caps_step24_to_residual25");
  ck("actual.same_gate",a.body.includes("gates.2.2.2.2")&&a.body.includes("(code.val/4)%2=0"));
  ck("actual.same_guard",a.body.includes("hsrc hgate guards.2.2.1 certificate"));
  ck("actual.same_transport",a.body.includes("24 (by decide) 15 (by decide) hw15")&&a.body.includes("(.leaf .empty) (.leaf .empty) (.leaf residual25Tree)"));
  ck("actual.empty_one_two",a.body.includes("take 12 ∈ ([] : List (List Nat)) at hOne")&&a.body.includes("take 13 ∈ ([] : List (List Nat)) at hTwo")&&a.body.includes("cases hOne")&&a.body.includes("cases hTwo"));
  ck("actual.third_member",a.body.includes("[forestMembers,members_residual25Tree] using hThird"));
  const cover=get("caps_step24_to_cover");
  const expected=base.replace("theorem caps_step24_of_certificate","theorem caps_step24_to_cover").trimEnd()+" ∨\n    (rows.getD (b+25) []).take 14 ∈ residual25Rows";
  ck("actual.cover_exact_old_plus44",cover.type.trimEnd()===expected);
  ck("actual.common_head_same_row",get("caps_step24_head25").body.includes("residual25_prefix ((rows.getD (b+25) []).take 14) hm")&&get("caps_step24_head25").body.includes("simpa only [List.take_take] using hp"));
  const conditional=load("semantic_residual24_contract_source"),subjects=[conditional,...news];
  const subjectDescriptors=subjects.map(s=>{
    const namespace=s.text.match(/^namespace (\S+)/m)?.[1],prints=[...s.text.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
    const rs=records.filter(r=>r.module===s.module);
    for(const n of prints)ck("print.endpoint."+s.module+"."+n,rs.some(r=>r.name===n));
    ck("source.no_escape."+s.module,!/\b(?:sorry|admit|axiom|unsafe|implemented_by|extern)\b/.test(s.text.replace(/^#print axioms .*$/gm,"")));
    return {module:s.module,path:s.path,pin:s.pin,namespace,imports:[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),source_print_commands:prints.map(n=>"#print axioms "+n),printed_declarations:prints.map(n=>namespace+"."+n),declarations:rs.map(r=>({qualified_name:r.qualified_name,type_pin:r.type_pin,body_pin:r.body_pin})),native_status:"SOURCE_ONLY_NOT_INVOKED",role:s.module===conditional.module?"retained_conditional_source":"new_saved_result_source"};
  });
  ck("source.counts5_24_15",subjects.length===5&&subjectDescriptors.reduce((n,s)=>n+s.declarations.length,0)===24&&subjectDescriptors.reduce((n,s)=>n+s.printed_declarations.length,0)===15);
  const sourceMap=map.map(s=>({module:s.module,path:s.path,pin:s.pin,imports:[...s.text.matchAll(/^import (\S+)/gm)].map(m=>m[1]),qualification:"EXACT_SOURCE_NO_NEW_NATIVE_ACCEPTANCE"}));
  return {
    api:{schema:"p196-fresh-residual24-to25-corrected-complete-api-v1",records,source_map:sourceMap,counts:{new_own:22,retained_conditional_own:2,called_retained:72,total:96,whole_sources:39,new_sources:4,retained_conditional_sources:1,prints:15},prior_api:prior.pin,append_api_basis:load("semantic_fresh23_code1_api_artifact").pin,standard_library_uses:["List.all_eq_true","of_decide_eq_true","List.take_take"],qualification:"Complete project declarations and exact source spans. Standard-library names are listed, not a new library audit. All new Lean sources remain uninvoked."},
    sources:{schema:"p196-fresh-residual24-to25-corrected-source-index-v1",records:subjectDescriptors,build_order:subjectDescriptors.map(s=>s.module),counts:{sources:5,new_sources:4,own_declarations:24,prints:15},status:"SOURCE_ONLY_NOT_INVOKED"},
    projection:{schema:"p196-fresh-residual25-target-context-projection-v1",original_input:input.pin,original_result:original.pin,missing_projection:missing.pin,records:contexts,common_head:gen.head25,second_extra_values:[...new Set(rows.map(q=>q[12]))].sort((a,b)=>a-b),counts:{targets:44,source_rows:45,trace_occurrences:89},qualification:"Only literal projection, complete original-context joins and saved-flag comparison; no predicate or transition replay."},
    partitions:{schema:"p196-fresh-residual25-partitions-v1",input:input.pin,original_result:original.pin,parts:gen.source_parts.map((rows,n)=>({part:n,source_indices:rows.map((_,j)=>n*32+j),rows,inlets:[0,1]})),tree_projection:literalTree,counts:gen.counts},
    comparison:{schema:"p196-fresh-residual25-static-comparison-v1",original_result:original.pin,saved_counts:saved,checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),full_statement_deltas:diffs,source_descriptors:subjectDescriptors,qualification:"Only source bytes, declaration identities, stored flags and literal rows were compared. No arithmetic transition, gate, partialEdgeB, guard, contains, model, query or Lean source was executed."}
  };
}