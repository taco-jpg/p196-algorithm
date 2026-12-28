function checkPhase11SixFour(packet,H){
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const api=packet.api;
  const map=Object.fromEntries(api.whole_sources.map(s=>[s.module,s]));
  check("counts",equal(api.counts,{own:19,called:20,whole_sources:18,prints:13}));
  for(const s of api.whole_sources){
    check("whole_pin:"+s.module,equal(H.pin(s.source_text),s.pin));
    check("path:"+s.module,s.path===(s.status==="NOT_INVOKED"?"source/":"reference/")+s.module.replaceAll(".","/")+".lean.txt");
  }
  for(const r of [...api.own,...api.called]){
    const s=map[r.module],full=s?.source_text.slice(r.span.char_start,r.span.char_end);
    check("full_span:"+r.qualified_name,full===r.full);
    check("source_pin:"+r.qualified_name,!!s&&equal(r.source,s.pin));
    check("byte_span:"+r.qualified_name,!!s&&H.utf8(s.source_text.slice(0,r.span.char_start)).length===r.span.byte_start&&H.utf8(s.source_text.slice(0,r.span.char_end)).length===r.span.byte_end);
    check("type_body:"+r.qualified_name,r.type+r.separator+r.body===r.full);
    check("full_digest:"+r.qualified_name,equal(H.pin(r.full),r.full_pin));
    check("type_digest:"+r.qualified_name,equal(H.pin(r.type),r.type_pin));
    check("body_digest:"+r.qualified_name,equal(H.pin(r.body),r.body_pin));
  }
  const algebra=map["P196.W20ScalarT240.Terminal11SixFourCarryAlgebra"].source_text;
  const actual=map["P196.W20ScalarT240.Terminal11SixFourCarryActual"].source_text;
  check("no_proof_escape",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(algebra+"\n"+actual));
  check("algebra_import",algebra.startsWith("import P196.W20ScalarT240.Terminal76BoundaryAlgebra\n"));
  check("actual_imports",equal([...actual.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[
    "P196.W20ScalarT240.Terminal11SixFourCarryAlgebra",
    "P196.W20ScalarT240.Terminal11SevenFutureActual",
    "P196.W20ScalarT240.Terminal17PairProfileActual",
    "P196.W20ScalarT240.MovingColumnDeadEnds"]));
  for(const source of [algebra,actual])check("fixed_options:"+H.pin(source).git_blob,source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000"));
  for(const p of api.prints)check("print:"+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector&&r.visibility==="public"));
  const transports=[...actual.matchAll(/caps_forward_prefix width rows hc base hb\n\s+(\d+) \(by decide\) (\d+) \(by decide\) (?:hw|hw3) (\d+) \(by decide\)/g)].map(m=>m.slice(1).map(Number));
  check("six_actual_transports",equal(transports,[[11,4,4],[12,4,3],[13,3,3],[14,3,3],[15,3,3],[16,3,2]]));
  check("same_deadend_rows",actual.includes("(rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])\n    e11 e12 clock11 advance11 clock12 advance12 4 (by decide) hw"));
  check("actual_a_and_b",actual.includes("(aa.symm.trans a1) (ba.symm.trans b1) (ca.symm.trans c1)"));
  check("same_scalar_target",actual.includes("phase_next base 12 hb (by decide)] using hc13"));
  check("source_cut13",actual.includes("first_port a.val b.val c.val ab bb cb low"));
  check("same_phase17",actual.includes("width rows hc base hb hw2 (9+e.val) (by omega) q17"));
  check("actual_output",actual.includes("refine ⟨aa.symm.trans a1,ba.symm.trans b0,q12fixed,?_⟩"));
  check("source_only",api.status==="SOURCE_ONLY_NOT_INVOKED"&&packet.semantic.status==="SOURCE_ONLY_NOT_INVOKED");
  check("fixed_entry",equal(packet.semantic.entry,{caps:"capsB width rows=true",bases:[0,80,160],minimum_width:4,row_phase:11,prefix:[1,7,6,4]}));
  check("pure_scope",equal(packet.native.algebra_projection.scope,{new:1,retained:6,total:7,prints:10}));
  check("limits",equal(packet.native.limits,{wall_seconds_per_source:1200,address_space_bytes:6442450944,threads:1}));
  check("no_author_invocation",packet.native.no_author_native&&packet.native.no_query_replay&&packet.native.no_old_source_rebuild);
  for(const row of packet.native.algebra_projection.accepted_rows)check("accepted_pure_source:"+row.module,(row.source_sha256??row.source?.sha256)===map[row.module]?.pin.sha256);
  check("actual_inventory_explicit",packet.native.actual_projection.status==="BIND_EXACT_RETAINED_OBJECT_INVENTORY_BEFORE_FIRST_INVOCATION");
  return {schema:"phase11-six-four-carry-static-comparison-v1",status:"SOURCE_ONLY",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,
    evaluated_finite_predicates:0,native_invocations:0,query_invocations:0,
    qualification:"Static source/API/caller binding only. The new two-source theorem remains uninvoked and requires its independent source peer and sole native verification."};
}

function checkPhase11SixFourCurrent(packet,H){
 const out=checkPhase11SixFour(packet,H),checks=out.checks;
 const add=(name,pass)=>checks.push({name,pass:!!pass});
 const inv=packet.inverse,old=packet.old_api,now=packet.api,op=inv.operations[0];
 add("inverse_one_region",inv.operations.length===1);
 add("whole_before_pin",JSON.stringify(H.pin(inv.before_source))===JSON.stringify(inv.historical_source));
 add("whole_after_pin",JSON.stringify(H.pin(inv.after_source))===JSON.stringify(inv.current_source));
 add("inverse_forward",inv.before_source.slice(0,op.char_offset)+op.after+inv.before_source.slice(op.char_offset+op.before.length)===inv.after_source);
 add("inverse_reverse",inv.after_source.slice(0,op.char_offset)+op.before+inv.after_source.slice(op.char_offset+op.after.length)===inv.before_source);
 add("inverse_target",inv.before_source.slice(op.char_offset,op.char_offset+op.before.length)===op.before);
 add("inverse_byte_offset",H.utf8(inv.before_source.slice(0,op.char_offset)).length===op.byte_offset);
 for(const before of old.own){const after=now.own.find(r=>r.module===before.module&&r.name===before.name);add("preserved_type:"+before.qualified_name,after?.type===before.type);
  if(before.name!=="caps_phase11_1764_profile")add("preserved_full:"+before.qualified_name,after?.full===before.full);}
 add("unchanged_called",JSON.stringify(old.called)===JSON.stringify(now.called));
 add("unchanged_prints",JSON.stringify(old.prints)===JSON.stringify(now.prints));
 add("typed_actual_carry",inv.after_source.includes("have ccut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=c.val :=\n    ca.symm\n  rw [value13,ccut] at rec13"));
 add("old_folded_rewrite_removed",!inv.after_source.includes("rw [value13,← ca] at rec13"));
 return {...out,schema:"phase11-six-four-carry-static-comparison-v2",pass:checks.filter(c=>c.pass).length,fail:checks.filter(c=>!c.pass).length,pre_native_revision:true,original_source_invocations:0};
}
