function checkFresh51Preparation(x) {
  const checks=[];
  const ck=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw new Error(name);};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const I=x.input.value,R=x.original_result.value,P=x.program.text,D=x.driver.text,C=x.consumer.text;
  ck("original.scope",R.status==="COMPLETE"&&R.query_count===55&&R.matched_queries===4&&R.unmatched_queries===51);
  const misses=R.records.filter(r=>!r.any_literal_match);
  ck("roots.exact_order",same(I.roots.map(r=>r.prefix),misses.map(r=>r.row)));
  ck("roots.count",I.roots.length===51&&I.context_table.length===51);
  const qIds=new Set(),nIds=new Set();
  I.roots.forEach((r,i)=>{
    const original=misses[i],c=I.context_table[i],q=x.lookup_input.value.query_contexts.find(z=>z.query_index===original.query_index);
    ck("root."+i+".source_row",same(r.prefix,original.row));
    ck("root."+i+".query",r.original_query_index===original.query_index);
    ck("root."+i+".node",r.original_node_id===original.original_node_id);
    ck("root."+i+".all_upstream_contexts",same(r.original_context_ids,original.context_ids));
    ck("root."+i+".lookup_context",same(q.row,r.prefix)&&q.original_node_id===r.original_node_id&&same(q.context_ids,r.original_context_ids));
    ck("root."+i+".index",r.id===i&&r.endpoint_index===i&&same(r.context_ids,[i]));
    ck("root."+i+".depth",r.prefix.length===10&&r.prefix.every(z=>Number.isSafeInteger(z)&&0<=z&&z<=18));
    ck("root."+i+".saved_miss",original.groups.length===3&&original.groups.every(g=>g.matched===false&&g.provider_indices.length===0));
    ck("root."+i+".context_identity",c.id===i&&c.root===i&&c.endpoint_index===i&&c.original_query_index===r.original_query_index&&c.original_node_id===r.original_node_id);
    ck("root."+i+".context_payload",same(c.prefix,r.prefix)&&same(c.original_context_ids,r.original_context_ids));
    ck("root."+i+".not_chosen_code",c.code===null&&c.code_constraint==="code.val/2=1");
    ck("root."+i+".source_data",c.source_data===I.provenance.source_data.git_blob&&c.selection_result===x.original_result.pin.git_blob);
    qIds.add(r.original_query_index);nIds.add(r.original_node_id);
  });
  ck("distinct.ids",qIds.size===51&&nIds.size===51);
  ck("all_upstream_contexts",I.roots.reduce((n,r)=>n+r.original_context_ids.length,0)===66);
  ck("old_context_table",same(I.original_context_table,x.lookup_input.value.context_table));
  ck("old_leftRows",same(I.left_rows,x.old_input.value.left_rows));
  ck("terminal_domain45_source",same(I.terminal_domain45,JSON.parse(x.terminal_source.text.split("\n").find(l=>l.startsWith("  | 45 => ")).split("=>")[1])));
  ck("terminal_domain45_count",I.terminal_domain45.length===97&&I.terminal_domain45.every(r=>r.length===4));
  ck("limits.nodes",I.limits.max_nodes===51*(2**10-1));
  ck("limits.bits",I.limits.max_bit_obligations===2*51*(2**9-1));
  ck("limits.witness",I.limits.max_context_witnesses===51*2**9);
  ck("limits.wall_output",I.limits.wall_ms===15000&&I.limits.max_output_bytes===64*1024*1024);
  ck("depth_schedule",same(I.natural_depths,[10,9,9,9,9,8,8,8,8,7]));
  const cut=(s,a,b)=>s.slice(s.indexOf(a),s.indexOf(b,s.indexOf(a)));
  ck("whole_math_helper_unchanged",cut(P,"  const div =","  // Exact full")===cut(x.old_program.text,"  const div =","  // Exact full"));
  ck("whole_partial_edge_unchanged",cut(P,"  const partialEdgeParts","  const depth=")===cut(x.old_program.text,"  const partialEdgeParts","  const depth="));
  ck("natural_depth_unchanged",P.includes("const depth=s=>13-div(s-21,4);"));
  ck("both_bits",P.includes("for(const eta of [0,1])")&&P.includes("edges.length===2*nodes.filter(n=>n.phase<45).length"));
  ck("exact_phases",P.includes("for(let s=36;s<45;s++)")&&P.includes("ck(37<=t && t<=45"));
  ck("full_guard",P.includes("restriction_terminal_ok=t!==45")&&P.includes("target_terminal_ok=t!==45")&&P.includes("!equal(prefix4,[4,5,10,9])"));
  ck("all_contexts_propagated",P.includes("for(const c of carried)")&&P.includes("target.contexts.add(c)")&&P.includes("original_context_table:input.original_context_table"));
  ck("finalization_preserved",P.slice(P.indexOf('  retain({stage:"PRE_SERIALIZATION"'))===x.old_program.text.slice(x.old_program.text.indexOf('  retain({stage:"PRE_SERIALIZATION"')));
  function inverseCheck(a,b,iv,label){
    let f=a.text;for(const op of iv.value.operations){ck(label+".forward_count."+op.label,f.split(op.before).length-1===op.count);f=f.split(op.before).join(op.after);}
    ck(label+".whole_forward",f===b.text);
    let r=b.text;for(const op of iv.value.operations.slice().reverse()){ck(label+".reverse_count."+op.label,r.split(op.after).length-1===op.count);r=r.split(op.after).join(op.before);}
    ck(label+".whole_reverse",r===a.text);
  }
  inverseCheck(x.old_program,x.program,x.program_inverse,"program");
  inverseCheck(x.old_driver,x.driver,x.driver_inverse,"driver");
  ck("driver.marker_latch",D.includes('release.status==="PARENT_RELEASED_SINGLE_FIXED_EVALUATION"')&&D.includes('consumed.status==="CONSUMED_BEFORE_INVOCATION"'));
  ck("driver.no_retry",D.includes("bundle.calls_before===0 && bundle.retries===0")&&D.includes('status:"FAILED_NO_AUTOMATIC_RETRY"'));
  ck("driver.actual_pins",D.includes(x.boundary.pin.git_blob)&&D.includes(x.program.pin.git_blob)&&D.includes(x.input.pin.git_blob));
  ck("consumer.finite_obligations",C.includes("structure Certificate where")&&C.includes("36≤s → s≤44")&&C.includes("(lateOneGuard (s+1))"));
  ck("consumer.nine_transports",(C.match(/exact caps_forest_forward_mem/g)||[]).length===9);
  for(let s=36;s<=44;s++){
    const k=I.natural_depths[s-36],r=I.natural_depths[s-35];
    ck("consumer.source."+s,C.includes("      "+s+" (by decide) "+k+" (by decide) (by omega)"));
    ck("consumer.target."+(s+1),C.includes("take "+r+"∈forestMembers (cert.forest "+(s+1)+")"));
    ck("consumer.actual_guard."+(s+1),C.includes("rw [← oneGuard_late_eq "+(s+1)+" (by decide) (by decide)]"));
    ck("consumer.same_membership."+s,C.includes("at"+s+" hg"+(s+1)+" (cert.steps "+s+" (by decide) (by decide))"));
  }
  ck("consumer.same_residual_context",C.includes("code hcode hremaining hsrc")&&C.includes("caps_residual24_endpoint36_unmatched")&&C.includes("(hremaining : code.val/2=1)"));
  ck("consumer.packed_equation",C.includes("highCarry (b+22) (rows.getD (b+22) []) 12+")&&C.includes("2*highCarry (b+23) (rows.getD (b+23) []) 12+")&&C.includes("4*highCarry (b+24) (rows.getD (b+24) []) 12)"));
  ck("consumer.empty_is_premise",C.includes("(hempty : forestMembers (cert.forest 45)=[])"));
  ck("consumer.no_escape",!/(^|\s)(sorry|admit|axiom|unsafe)(\s|$)|native_decide/.test(C));
  return {schema:"p196-fresh51-static-preparation-check-v1",status:"PASS_SOURCE_ONLY_NO_EVALUATION",counts:{checks:checks.length,failed:checks.filter(c=>!c.pass).length},checks,qualification:"Saved-literal/identity/source comparison only. No transition, guard, original comparator, new evaluator, native or host call."};
}