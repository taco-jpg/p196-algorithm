function checkPhase11SixFourFuture(packet,H){
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const api=packet.api;
  const map=Object.fromEntries(api.whole_sources.map(s=>[s.module,s]));
  check("counts",equal(api.counts,{own:13,called:20,whole_sources:20,prints:7}));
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
  const algebra=map["P196.W20ScalarT240.Terminal11SixFourFutureAlgebra"].source_text;
  const actual=map["P196.W20ScalarT240.Terminal11SixFourFutureActual"].source_text;
  check("no_proof_escape",!/(^|\s)(sorry|admit|axiom|unsafe|native_decide)(\s|$)/m.test(algebra+"\n"+actual));
  check("algebra_import",algebra.startsWith("import P196.W20ScalarT240.Terminal76BoundaryAlgebra\n"));
  check("actual_imports",equal([...actual.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[
    "P196.W20ScalarT240.Terminal11SixFourFutureAlgebra",
    "P196.W20ScalarT240.Terminal11SixFourCarryActual",
    "P196.W20ScalarT240.MovingColumnDualTrap"]));
  for(const source of [algebra,actual])check("fixed_options:"+H.pin(source).git_blob,source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 10000"));
  for(const p of api.prints)check("print:"+p.selector,api.own.some(r=>r.module===p.module&&r.qualified_name===p.selector&&r.visibility==="public"));
  const transports=[...actual.matchAll(/caps_forward_prefix width rows hc base hb\n\s+(\d+) \(by decide\) (\d+) \(by decide\) hw3 (\d+) \(by decide\)/g)].map(m=>m.slice(1).map(Number));
  check("four_actual_transports",equal(transports,[[13,3,3],[14,3,3],[15,3,3],[16,3,2]]));
  check("same_dual_rows",actual.includes("(rows.getD (base+11) []) (rows.getD (base+12) []) (rows.getD (base+13) [])\n    e11 e12 clock11 advance11 clock12 advance12 4 (by decide) hw"));
  check("dual_carry_arguments",actual.includes("lo12 hb12\n    (by simpa only [phase_next base 12 hb (by decide)] using hc13)\n    prev"));
  check("dual_previous_digit",actual.includes("(scalarCarry (base+12)) 3=9 := by"));
  check("prior_actual_source",map["P196.W20ScalarT240.Terminal11SixFourCarryActual"].pin.git_blob==="7f7e20b5e4eec11271f81231ebe805abc154b2df");
  check("prior_actual_call",actual.includes("Terminal11SixFourCarry.caps_phase11_1764_profile width rows hc base hb hw hentry"));
  check("typed_c13",actual.includes("have ccut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=c.val :=\n    ca.symm"));
  check("typed_e15",actual.includes("have ecut : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=e.val :=\n    ea.symm"));
  check("last_actual_selection",actual.includes("width rows hc base hb hw2 (7+e.val) (by omega) q17"));
  check("actual_output",actual.includes("refine ⟨ccut.trans c1,ecut.trans e0,q14,q15,?_,?_⟩"));
  for(const name of ["take_getD","phase_lt","phase_next","actual_edge"]){
    const current=api.own.find(r=>r.module.endsWith("FutureActual")&&r.name===name);
    const old=packet.prior_api.own.find(r=>r.module.endsWith("CarryActual")&&r.name===name);
    check("utility_full_preserved:"+name,current?.full===old?.full);
  }
  check("entry",equal(packet.semantic.entry,{caps:"capsB width rows=true",bases:[0,80,160],minimum_width:4,row_phase:11,prefix:[1,7,6,4]}));
  check("actual_ports",equal(packet.semantic.same_actual_ports,[{phase:13,cut:3,value:1},{phase:15,cut:3,value:0}]));
  check("outputs",equal(packet.semantic.outputs,[{phase:14,prefix:[17,16,5]},{phase:15,prefix:[8,15,12]},{phase:16,prefix:[17,11,5]},{phase:17,prefix:[10,7]}]));
  check("source_only",api.status==="SOURCE_ONLY_NOT_INVOKED"&&packet.semantic.status==="SOURCE_ONLY_NOT_INVOKED");
  check("pure_scope",equal(packet.native.algebra_projection.scope,{new:1,retained:6,total:7,prints:5}));
  check("limits",equal(packet.native.limits,{wall_seconds_per_source:1200,address_space_bytes:6442450944,threads:1}));
  check("native_wait",packet.native.status==="WAITING_FOR_PRIOR_CARRY_ORIGINALS_AND_OWNER_BINDING"&&packet.native.prior_carry_packet.status==="SOURCE_PEER_CLOSED_NATIVE_PENDING");
  check("no_author_invocation",packet.native.no_accepted_source_recompile&&packet.native.no_original_query&&packet.native.no_author_native);
  for(const row of packet.native.algebra_projection.accepted_rows)check("accepted_pure_source:"+row.module,(row.source_sha256??row.source?.sha256)===map[row.module]?.pin.sha256);
  return {schema:"phase11-six-four-future-static-comparison-v1",status:"SOURCE_ONLY",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,evaluated_finite_predicates:0,native_invocations:0,query_invocations:0,qualification:"Static source/API/caller binding only; no independent peer or compiler success is asserted."};
}
