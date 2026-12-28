function reviewBoundaryPackets(H,p1,p2,i1,i2,si1,si2,inverse,oldActual,readbacks){
 const checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(name,pass,detail={})=>checks.push({name,pass:!!pass,...detail});
 const all={};for(const s of p2.whole_sources)all[s.module]=s;
 function one(api,index,sourceIndex,label,expected){
  check(label+":counts",eq(api.counts,expected));
  check(label+":index_file_count",Object.keys(index.files).length===index.file_count);
  check(label+":whole_module_unique",new Set(api.whole_sources.map(s=>s.module)).size===api.whole_sources.length);
  for(const s of api.whole_sources){
   check(label+":whole_pin:"+s.module,eq(H.pin(s.source_text),s.pin));
   check(label+":whole_path:"+s.module,index.files[s.path]?.git_blob===s.pin.git_blob);
   check(label+":shared_whole:"+s.module,all[s.module]?.source_text===s.source_text);
  }
  for(const [n,r]of [...api.own,...api.called].entries()){
   const s=all[r.module],id=label+":"+n+":"+r.name;
   check(id+":source_present",!!s);if(!s)continue;
   check(id+":source_pin",eq(s.pin,r.source));
   check(id+":index_path",index.files[r.source_file]?.git_blob===r.source.git_blob);
   const z=r.span,a=z.byte_start??z.start_byte,b=z.byte_end??z.end_byte,bytes=H.utf8(s.source_text);
   check(id+":bounds",Number.isInteger(a)&&Number.isInteger(b)&&0<=a&&a<b&&b<=bytes.length);
   check(id+":full_span",eq(Array.from(bytes.slice(a,b)),Array.from(H.utf8(r.full))));
   if(z.char_start!==undefined){
    check(id+":char_span",s.source_text.slice(z.char_start,z.char_end)===r.full);
    check(id+":char_byte_start",H.utf8(s.source_text.slice(0,z.char_start)).length===a);
    check(id+":char_byte_end",H.utf8(s.source_text.slice(0,z.char_end)).length===b);
   }
   check(id+":reconstruction",r.type+r.separator+r.body===r.full);
   check(id+":full_pin",eq(H.pin(r.full),r.full_pin));
   check(id+":type_pin",eq(H.pin(r.type),r.type_pin));
   check(id+":body_pin",eq(H.pin(r.body),r.body_pin));
  }
  const ownModules=[...new Set(api.own.map(r=>r.module))];
  for(const mod of ownModules){
   const s=all[mod],rs=api.own.filter(r=>r.module===mod);
   const names=[...s.source_text.matchAll(/^(?:private\s+)?(?:theorem|def)\s+([A-Za-z0-9_]+)\b/gm)].map(m=>m[1]);
   check(label+":complete_own_order:"+mod,eq(names,rs.map(r=>r.name)));
   check(label+":no_placeholder:"+mod,!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(s.source_text.replace(/^#print axioms .*$/gm,"")));
   check(label+":remote_readback:"+mod,readbacks.some(x=>x.module===mod&&eq(x.pin,s.pin)));
   const imports=[...s.source_text.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
   for(const im of imports)check(label+":import_available:"+mod+":"+im,!!all[im]);
   const printCommands=[...s.source_text.matchAll(/^#print axioms [^\n]+$/gm)].map(m=>m[0]);
   check(label+":prints_exact:"+mod,eq(printCommands,api.prints.filter(p=>p.module===mod).map(p=>p.command)));
   const ix=sourceIndex.sources.find(x=>x.module===mod);
   check(label+":source_index_pin:"+mod,!!ix&&eq(ix.source,s.pin));
   if(ix){
    check(label+":source_index_names:"+mod,eq(ix.declarations.map(d=>d.name),rs.map(r=>r.name)));
    for(const d of ix.declarations){
     const r=rs.find(q=>q.name===d.name);
     check(label+":source_index_declaration:"+mod+":"+d.name,!!r&&r.type===d.type&&eq(r.full_pin,d.full_pin));
    }
    for(const im of ix.imports){
     const mod2=im.to??im.module;
     check(label+":source_index_import:"+mod+":"+mod2,!!all[mod2]&&eq(all[mod2].pin,im.source));
    }
   }
  }
  for(const p of api.prints)check(label+":print_resolves:"+p.name,api.own.some(r=>r.module===p.module&&r.qualified_name===p.name));
 }
 one(p1,i1,si1,"packet1",{own:18,called:42,whole_sources:21,prints:13});
 one(p2,i2,si2,"packet2",{own:9,called:64,whole_sources:23,prints:7});
 const current=all["P196.W20ScalarT240.Terminal76BoundaryActual"].source_text;
 check("inverse_old_pin",eq(H.pin(oldActual),inverse.previous));
 check("inverse_current_pin",eq(H.pin(current),inverse.current));
 check("inverse_old_whole",inverse.old_source===oldActual);
 check("inverse_current_whole",inverse.current_source===current);
 check("inverse_three_insertions",inverse.edits.length===3&&inverse.edits.every(e=>e.before===""));
 let forward=oldActual;
 for(const e of [...inverse.edits].sort((a,b)=>b.start-a.start)){
  check("inverse_old_region:"+e.start,forward.slice(e.start,e.start+e.before.length)===e.before);
  check("inverse_old_byte_position:"+e.start,H.utf8(oldActual.slice(0,e.start)).length===e.old_byte_start);
  forward=forward.slice(0,e.start)+e.after+forward.slice(e.start+e.before.length);
 }
 check("inverse_whole_forward",forward===current);
 let reverse=current;
 for(const e of [...inverse.edits].sort((a,b)=>b.new_start-a.new_start)){
  check("inverse_new_region:"+e.new_start,reverse.slice(e.new_start,e.new_start+e.after.length)===e.after);
  check("inverse_new_byte_position:"+e.new_start,H.utf8(current.slice(0,e.new_start)).length===e.new_byte_start);
  reverse=reverse.slice(0,e.new_start)+e.before+reverse.slice(e.new_start+e.after.length);
 }
 check("inverse_whole_reverse",reverse===oldActual);
 for(const r of p1.own.filter(r=>r.module.endsWith(".Terminal76BoundaryActual")&&r.name!=="caps_return_cover"))
  check("old_complete_declaration_preserved:"+r.name,oldActual.includes(r.full));
 for(const p of oldActual.match(/^#print axioms [^\n]+$/gm)||[])
  check("old_print_preserved:"+p,current.includes(p));
 const key=r=>r.module+"|"+r.qualified_name;
 const inherited=new Map(p2.called.map(r=>[key(r),r]));
 for(const r of [...p1.own,...p1.called]){
  const n=inherited.get(key(r));
  check("packet2_inherits_complete_record:"+key(r),!!n&&n.full===r.full&&n.type===r.type&&n.separator===r.separator&&n.body===r.body&&eq(n.source,r.source)&&eq(n.span,r.span));
 }
 const byName=Object.fromEntries([...p1.own,...p2.own].map(r=>[r.name,r]));
 check("Chain_signature_not_local_let",byName.Chain.type==="def Chain (x c d e f : Nat) : Prop");
 for(const n of ["caps_next_base_second","caps_third76_range","caps_third76_nine_ten_excluded","caps_return_cover","caps_third18_excluded","caps_third17_boundary_profile","caps_phase76_seven_fourth_cover","caps_phase76_seven_large_fourth_excluded","caps_seventeen_eight_excluded","caps_third17_excluded"]){
  const t=byName[n].type;
  check("actual_caps:"+n,t.includes("capsB width rows = true"));
  check("same_base:"+n,/b\s*=\s*0 ∨ b\s*=\s*80 ∨ b\s*=\s*160/.test(t));
 }
 check("phase79_genuine_target",byName.caps_transport.body.includes("LatePrefixBoundary.caps_phase79_partial_edge")&&byName.caps_transport.body.includes("((b+80)%240)"));
 check("phase0_actual_carry",byName.caps_next_base_second.body.includes("(scalarCarry ((b+80)%240))"));
 check("uniform_called_four_arithmetic_suppliers",["phase79_second_cover","phase78_second_cover","phase77_second_cover","phase76_third_cover"].every(n=>byName.caps_return_cover.body.includes("Terminal76NextBaseArithmetic."+n)));
 check("shared76_source_fourth",byName.caps_phase76_seven_fourth_cover.type.includes("(rows.getD (b+76) []).getD 3 0"));
 check("shared76_actual_cut77",byName.caps_phase76_seven_fourth_cover.body.includes("highCarryAt (rows.getD (b+77) []) (scalarCarry (b+77)) 2 = 0"));
 check("shared76_no_zero_deeper_assumption",byName.caps_phase76_seven_fourth_cover.body.includes("highCarryAt_eq")&&!byName.caps_phase76_seven_fourth_cover.type.includes("highCarryAt"));
 check("third17_width4",byName.caps_third17_excluded.type.includes("(hw : 4 ≤ width)"));
 check("third17_same_canonical_run",byName.caps_third17_excluded.body.includes("let trace := actualState b A B C D")&&byName.caps_third17_excluded.body.includes("caps_run width rows hc b hb"));
 check("third17_shared_cover_contradiction",byName.caps_third17_excluded.body.includes("caps_phase76_seven_large_fourth_excluded")&&byName.caps_third17_excluded.body.includes("profile.2.2.1 range.2"));
 check("third18_same_carry_attachment",byName.caps_third18_excluded.body.includes("caps_eighteen_hiC3_zero")&&byName.caps_third18_excluded.body.includes("run_eighteen_low_inlet"));
 check("old_query_not_used",p1.qualifications.old_query.includes("INVOKED_OUTCOME_UNAVAILABLE"));
 check("native_and_query_not_invoked",p1.qualifications.native_invoked===false&&p1.qualifications.query_invoked===false&&p2.qualifications.native_invoked===false&&p2.qualifications.query_invoked===false);
 return {schema:"p196-boundary-seven-source-independent-static-comparison-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,scope:"Independent whole source/API/inverse/import/actual-interface review. No Lean, arithmetic-predicate, temporal graph, query, or native execution."};
}