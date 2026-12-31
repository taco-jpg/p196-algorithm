function reviewFiveThreeFuture(api,parent,registry,selection,consumption,inverse,P){
 const checks=[];const ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}: {})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(raw,p)=>{const h=P.textPin(raw);return h.git_blob===p.git_blob&&h.bytes===p.bytes&&h.sha256===p.sha256};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const own=new Map(api.subjects.map(s=>[s.module,s]));
 const nodes=new Map(api.current_boundary.nodes.map(s=>[s.module,s]));
 const accepted=new Map(registry.map(s=>[s.module,s]));
 const selected=new Map(selection.subjects.map(s=>[s.module,s]));
 const consumed=new Set(consumption.consumed_source_ids);
 const decls=new Map(api.retained_defining_contracts.map(d=>[d.module+"|"+d.name,d]));
 ck("canonical1053",registry.length===1053);
 ck("canonical732",consumption.count===732&&consumed.size===732);
 ck("frozen61_76",selection.subjects.length===76);
 ck("own2",api.subjects.length===2);
 ck("own35",api.own_declarations.length===35);
 ck("ordered19",api.subjects.reduce((n,s)=>n+s.audits.length,0)===19);
 for(const s of api.subjects){
  ck("own.identity."+s.module,pin(s.full_source,s.source));
  ck("own.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1])));
  ck("own.options."+s.module,eq(s.options,Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0])));
  ck("own.audits."+s.module,eq(s.literal_ordered_audits,Array.from(s.full_source.matchAll(/^#print axioms\s+.*$/gm),m=>m[0])));
  ck("own.unconsumed."+s.module,!consumed.has(s.source.git_blob));
  ck("own.unselected."+s.module,!selected.has(s.module));
  ck("own.unaccepted."+s.module,!accepted.has(s.module));
  ck("own.no_shortcut."+s.module,!/\bsorry\b|\badmit\b|native_decide|run_tac|#eval|#reduce/.test(s.full_source));
  for(const a of s.audit_records){const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);ck("audit.public."+s.module+"."+a.name,d?.visibility==="public"&&d.kind==="theorem");ck("audit.label."+s.module+"."+a.name,a.expected_printed_name===d?.qualified_name);}
 }
 for(const s of api.whole_sources){
  ck("whole.identity."+s.module,pin(s.full_source,s.source));
  ck("whole.graph_source."+s.module,eq(s.source,nodes.get(s.module)?.source));
  ck("whole.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1])));
  ck("whole.graph_imports."+s.module,eq(s.imports,nodes.get(s.module)?.imports));
 }
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const s=whole.get(d.module);
  ck("decl.source."+d.module+"."+d.name,!!s&&eq(d.source,s.source));
  ck("decl.body."+d.module+"."+d.name,!!s&&s.full_source.includes(d.full_declaration));
  ck("decl.type_prefix."+d.module+"."+d.name,d.full_declaration.startsWith(d.full_type));
  ck("decl.identity."+d.module+"."+d.name,pin(d.full_declaration,d.declaration_identity));
  if(own.has(d.module)){
   ck("decl.offset."+d.module+"."+d.name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
   if(d.kind==="theorem"){const match=/\s*:=\s*by\b/.exec(d.full_declaration);ck("decl.full_type."+d.name,!!match&&d.full_type===d.full_declaration.slice(0,match.index).trimEnd());}
  }
 }
 for(const d of [...parent.retained_defining_contracts,...parent.own_declarations])ck("parent.declaration_exact."+d.module+"."+d.name,eq(d,decls.get(d.module+"|"+d.name)));
 for(const s of parent.whole_sources)ck("parent.whole_exact."+s.module,eq(s,whole.get(s.module)));
 for(const d of api.direct_contracts)ck("direct.exact."+d.module+"."+d.name,eq(d,decls.get(d.module+"|"+d.name)));
 for(const b of api.direct_private_helper_bindings){
  ck("alias.local."+b.local_alias,api.own_declarations.some(d=>eq(d,b.local_declaration)));
  ck("alias.binding."+b.local_alias,whole.get(b.binding_module)?.full_source.includes(b.full_binding));
  ck("alias.binding_source."+b.local_alias,eq(b.binding_source,whole.get(b.binding_module)?.source));
  ck("alias.target."+b.local_alias,eq(b.target_declaration,decls.get(b.target_module+"|"+b.target_name)));
 }
 const expected=api.current_boundary.nodes.flatMap(n=>n.imports.map(i=>({from:n.module,to:i,kind:i.startsWith("P196.")?"project":"sdk"})));
 ck("graph.edges_exact",eq(expected,api.current_boundary.edges));
 ck("graph.unique_nodes",nodes.size===600&&nodes.size===api.current_boundary.nodes.length);
 ck("graph.unique_edges",new Set(expected.map(e=>e.from+"|"+e.to)).size===expected.length);
 ck("graph.edge_counts",expected.filter(e=>e.kind==="project").length===1251&&expected.filter(e=>e.kind==="sdk").length===31);
 const positions=new Map(api.current_boundary.topological_modules.map((n,i)=>[n,i]));let ac=0,sc=0,oc=0;
 for(const n of api.current_boundary.nodes){
  if(n.status==="ACCEPTED1053_RESTORE_ONLY"){ac++;ck("graph.accepted_source."+n.module,eq(n.source,accepted.get(n.module)?.source));ck("graph.accepted_imports."+n.module,eq(n.imports,accepted.get(n.module)?.imports));}
  else if(selected.has(n.module)){sc++;ck("graph.selected_source."+n.module,eq(n.source,selected.get(n.module)?.source));ck("graph.selected_imports."+n.module,eq(n.imports,selected.get(n.module)?.imports));}
  else{oc++;ck("graph.pending_source."+n.module,eq(n.source,whole.get(n.module)?.source));ck("graph.pending_unconsumed."+n.module,!consumed.has(n.source.git_blob));}
 }
 ck("graph.status_counts",ac===536&&sc===53&&oc===11);
 for(const e of expected){ck("edge.closed."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));ck("edge.order."+e.from+"->"+e.to,e.kind==="sdk"||positions.get(e.to)<positions.get(e.from));}
 ck("graph.no_missing",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
 const fixed=decls.get("P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra|selected_of_equations");
 ck("prior_r14_complete",fixed?.full_type.includes("Selected {c71:=c.val")&&fixed.full_type.endsWith("p2:=p2}"));
 for(let i=0;i<api.subjects.length;i++){const s=api.subjects[i],op=inverse.operations[i],rev=inverse.reverse[api.subjects.length-1-i];ck("addition."+s.module,op.before===null&&op.after===s.full_source&&eq(op.after_identity,s.source));ck("reverse."+s.module,rev.after===null&&rev.before===s.full_source&&eq(rev.before_identity,s.source));}
 const actual=api.subjects[1].full_source;
 const tokens=[
  "prior : Terminal5TenThird.ActualProfile width rows base 3",
  "Acut : A.val=H rows base 5 4",
  "old.forward.selected_values.2 old.forward.I5cut old.forward.forward5",
  "simpa only [shape.2.2.2] using old.forward.prior.future",
  "have link5 : a5.val=(u+A.val)/10 := old.acut.trans rec5",
  "have link7 : c7.val=(w+C.val)/10 := old.ccut.trans rec7",
  "have link9 : e9.val=(y+E.val)/10 := old.ecut.trans rec9",
  "have gate7 : (w+C.val)/10=1 := link7.symm.trans ac.2",
  "have gate9 : (y+E.val)/10=1 := link9.symm.trans old.phase9_cut2_one",
  "Terminal11SevenFuture.caps_phase11_17_future_profile",
  "Terminal11SevenFuture.profile_lower_six",
  "future:=⟨a11,b12,c13,d14,e15,f16,s12,u13,v14,w15,z16,{",
  "trace:=trace,profile:=future,q12:=q12,q13:=q13,q14:=q14,q15:=q15,q16:=q16,q17:=q17",
  "have hw4 : 4≤width := Nat.le_trans (by decide : 4≤9) old.seed.width_nine",
  "Terminal69FiveSeventhReturnSixth.caps_phase57_five_seventeen_four69two_seventh69_five_return_sixth_profile"
 ];
 for(let i=0;i<tokens.length;i++)ck("same_actual_token."+i,actual.includes(tokens[i]));
 ck("full105",api.witnesses.prior_original===105&&api.witnesses.original_names.length===105);
 ck("same105_prior",actual.includes("prior : Terminal69FiveSeventhReturnSixth.OriginalProfile "+api.witnesses.original_application));
 ck("conditional_only",actual.includes("columns : (Q rows base 69).getD 6 0=5 →"));
 ck("all6_future_cuts",api.witnesses.retained_future_cuts.length===6);
 ck("all5_future_coordinates",api.witnesses.retained_future_coordinates.length===5);
 const findings=checks.filter(c=>!c.ok);
 return {schema:"P196_FIVE_THREE_NINE_FUTURE_AUTHOR_CHECKS_V1",status:findings.length?"FINDINGS":"CLOSED_AUTHOR_TEXT_CHECKS",check_count:checks.length,findings,checks,execution:{lean:false,source:false,provider:false,finite_certificate:false,controller:false,ref:false},qualification:"Own JavaScript text/hash/import/inverse checks only. No Lean elaboration, finite certificate evaluation or independent source peer."};
}