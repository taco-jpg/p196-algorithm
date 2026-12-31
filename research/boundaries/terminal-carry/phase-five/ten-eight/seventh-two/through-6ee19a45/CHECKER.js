function checkSevenTwoPacket(api,context,P){
 const checks=[];const check=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const whole=new Map(api.whole_sources.map(s=>[s.module,s]));
 const nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
 const accepted=new Map(context.registry.map(s=>[s.module,s]));
 const selected=new Map(context.selection.subjects.map(s=>[s.module,s]));
 const consumed=new Set(context.ledger.consumed_source_ids);
 check("source.whole.unique",whole.size===api.whole_sources.length);
 check("cone.unique",nodes.size===api.current_boundary.nodes.length);
 for(const s of api.whole_sources){
  check("whole.hash."+s.module,eq(P.textPin(s.full_source),pin(s.source)));
  check("whole.imports."+s.module,eq([...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),s.imports));
  check("whole.cone."+s.module,nodes.has(s.module)&&eq(pin(nodes.get(s.module).source),pin(s.source)));
 }
 for(const s of api.subjects){
  check("own.hash."+s.module,eq(P.textPin(s.full_source),pin(s.source)));
  check("own.options."+s.module,eq([...s.full_source.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]),s.options));
  check("own.audit.order."+s.module,eq([...s.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),s.ordered_audits.map(a=>a.name)));
  check("own.audit.printed."+s.module,eq(s.expected_printed_names,s.ordered_audits.map(a=>a.qualified_name)));
  for(const a of s.ordered_audits){
   const d=s.declarations.find(d=>d.name===a.name);
   check("own.audit.public."+s.module+"."+a.name,!!d&&d.visibility==="public"&&!d.anonymous);
   check("own.audit.namespace."+s.module+"."+a.name,a.qualified_name===s.namespace+"."+a.name);
  }
  check("own.fresh."+s.module,!consumed.has(s.source.git_blob));
  check("own.outside65."+s.module,!selected.has(s.module));
  check("own.no.admitted."+s.module,!/\b(sorry|admit|native_decide)\b/.test(s.full_source));
 }
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const s=whole.get(d.module),tag=d.module+"."+d.name;
  check("decl.source."+tag,!!s&&eq(pin(s.source),pin(d.source)));
  check("decl.body."+tag,!!s&&s.full_source.includes(d.full_declaration));
  check("decl.hash."+tag,eq(P.textPin(d.full_declaration),pin(d.declaration_identity)));
  check("decl.type.prefix."+tag,d.full_declaration.startsWith(d.full_type));
 }
 for(const d of api.own_declarations){
  if(d.kind==="theorem"){
   const end=d.full_declaration.indexOf(":= by");
   check("own.theorem.complete_type."+d.name,end>=0&&d.full_type===d.full_declaration.slice(0,end).trimEnd());
  }
  if(d.anonymous){
   check("own.instance.name.not.guessed."+d.name,d.qualified_name===null&&d.internal_name_not_asserted===true);
   check("own.instance.body."+d.name,d.full_declaration.startsWith("private instance")&&d.full_declaration.includes("infer_instance"));
  }
 }
 const projectEdges=api.current_boundary.edges.filter(e=>e.kind==="project"),sdkEdges=api.current_boundary.edges.filter(e=>e.kind==="sdk");
 check("cone.edges.exact",eq(api.current_boundary.edges,api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})))));
 const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
 for(const e of projectEdges){check("edge.target."+e.from+"."+e.to,nodes.has(e.to));check("edge.topological."+e.from+"."+e.to,order.get(e.to)<order.get(e.from));}
 for(const e of sdkEdges)check("edge.sdk.exact."+e.from+"."+e.to,["Std","Lean"].includes(e.to));
 for(const n of api.current_boundary.nodes){
  if(n.status==="ACCEPTED1084_RESTORE_ONLY"){
   const r=accepted.get(n.module);check("accepted.current."+n.module,!!r&&eq(pin(r.source),pin(n.source)));
  }else if(n.status==="SELECTED_NATIVE65_NO_OUTCOME_ASSERTED"){
   const r=selected.get(n.module);check("selection.current."+n.module,!!r&&eq(pin(r.source),pin(n.source)));
  }else check("outside.current."+n.module,!selected.has(n.module)&&!consumed.has(n.source.git_blob));
 }
 check("counts.modules",nodes.size===592&&api.counts.project_modules===592);
 check("counts.edges",projectEdges.length===1236&&sdkEdges.length===31);
 check("counts.own",api.own_declarations.length===44&&api.subjects.length===2);
 check("counts.retained",api.retained_defining_contracts.length===1188);
 check("counts.whole",api.whole_sources.length===90);
 check("counts.audit",api.subjects.reduce((n,s)=>n+s.audits.length,0)===12);
 check("counts.private",api.direct_private_helper_bindings.length===2&&api.public_alias_bindings.length===1);
 for(const d of api.direct_defining_contracts)check("direct.full."+d.module+"."+d.name,[...api.own_declarations,...api.retained_defining_contracts].some(x=>eq(x,d)));
 const edges=new Set(projectEdges.map(e=>e.from+"|"+e.to));
 for(const a of api.direct_private_helper_bindings){
  check("alias.local."+a.local_alias,api.own_declarations.some(d=>eq(d,a.local_declaration)));
  check("alias.binding."+a.local_alias,whole.get(a.binding_module).full_source.includes(a.full_binding));
  check("alias.target."+a.local_alias,whole.get(a.target_module).full_source.includes(a.target_declaration.full_declaration));
  for(const route of [a.import_route,a.target_import_route])for(let i=1;i<route.length;i++)check("alias.route."+route[i-1]+"."+route[i],edges.has(route[i-1]+"|"+route[i]));
 }
 for(const a of api.public_alias_bindings){
  check("public.alias.body."+a.alias,whole.get(a.target_declaration.module).full_source.includes(a.target_declaration.full_declaration));
  for(let i=1;i<a.import_route.length;i++)check("public.alias.route."+a.import_route[i-1]+"."+a.import_route[i],edges.has(a.import_route[i-1]+"|"+a.import_route[i]));
 }
 const actual=api.subjects[1].full_source,decl=n=>api.subjects[1].declarations.find(d=>d.name===n).full_declaration;
 check("original.witness105",api.original_caller.ordered_witnesses.length===105);
 check("original.full.prior",decl("OriginalProfile").includes("prior : Terminal5TenEightFifthFour.OriginalProfile "+context.original_args));
 check("original.type.unchanged",api.subjects[1].declarations.find(d=>d.name==="OriginalProfile").full_type===context.parent.own_declarations.find(d=>d.name==="OriginalProfile").full_type);
 check("original.no.new.width",!api.subjects[1].declarations.find(d=>d.name==="profile_original").full_type.includes("hw6"));
 check("original.same.field",decl("profile_original").includes("old.prior.third_eight six seven eight height75 nine"));
 check("original.same.high",decl("profile_original").includes("w5 a11 b12 c13 d14 e15 f16 s12 u13 v14 w15 z16 history seven5"));
 check("original.width.inherited",decl("high_columns_seven_fifth_ne_two").includes("old.prior.prior.width_seven"));
 check("original.same.base",decl("high_columns_seven_fifth_ne_two").includes("(nextBase_allowed base hb) hw6 old.values seven5"));
 check("original.same.early",actual.includes("profile"+".prior".repeat(16)+".fifth"));
 check("original.old.values",actual.includes("selected.2.2.1,selected.2.2.2"));
 check("original.fifth4.retained",actual.includes("profile.prior.fifth_four_excluded six seven eight height75 nine"));
 check("original.seven2.conditional",actual.includes("profile.seven_two_excluded six seven eight height75 nine"));
 check("generic.real.width",decl("caps_phase5_ten_eight_seven_fifth_ne_two").includes("(hw6 : 6≤width)"));
 check("generic.same.values",decl("caps_phase5_ten_eight_seven_fifth_ne_two").includes("(values : Terminal5TenEightColumns.ThirdEightValues rows base)"));
 check("generic.same.fourth7",decl("caps_phase5_ten_eight_seven_fifth_ne_two").includes("(seven : (Q rows base 5).getD 3 0=7)"));
 check("generic.same.sixth",decl("profile_transport").includes("let y : Fin 19 := ⟨(Q rows base 5).getD 5 0,Nat.lt_succ_of_le extended.2⟩"));
 for(const c of api.physical_columns.cuts){
  check("cut.identity."+c.phase,actual.includes(c.name+".val=H rows base "+c.phase+" "+c.source_depth));
  check("cut.forward.call."+c.phase,decl("profile_transport").includes("width rows hc base hb "+c.phase+" (by decide) "+c.source_depth+" (by decide) hw"+c.source_depth+" "+c.target_depth+" (by decide)"));
  check("cut.model.chain."+c.phase,decl("profile_transport").includes("rw ["+(c.phase===5?"source6":"q"+c.phase)+"] at image"));
 }
 const seam="row13 y.val A.val B.val C.val D.val E.val F.val G.val J.val";
 check("seam.actual13",decl("TransportProfile").includes("q13 : (Q rows base 13).take 4="+seam));
 check("seam.late14",decl("TransportProfile").includes("q14 : (Q rows base 14).take 4=tail14 ("+seam+") K.val"));
 check("seam.future.same",decl("profile_future_gate").includes(": FutureGate ("+seam+") K.val L.val M.val N.val O.val P.val R.val S.val"));
 check("seam.early.same",decl("profile_early_gate").includes(": EarlyGate y.val A.val B.val C.val D.val E.val F.val G.val J.val"));
 for(let r=6;r<=21;r++){
  const c=api.physical_columns.cuts[r-6],small=r<=8?4:r<=12?3:r<=16?2:r<=20?1:2,part=r<=13?"early":"future";
  check("gate.crop."+r,decl("profile_"+part+"_gate").includes("(crop_model _ _ "+c.target_depth+" "+small+" (by decide) tr.q"+r+").symm.trans q"+r+"old"));
 }
 for(const [r,n]of[[18,1],[19,6],[20,12]]){
  const h=decl("caps_late_head_prefixes");
  check("head.domain."+r,h.includes("headDomain (base+"+r+")=["+n+"]"));
  check("head.supplier."+r,h.includes("caps_head_domain width rows hc (base+"+r+") time"+r));
  check("head.actual."+r,h.includes("actual_extend width rows hc base hb "+r+" 0 (by decide) hw1"));
 }
 check("rigid.same.base",decl("caps_phase5_ten_eight_seven_fifth_ne_two").includes("(Terminal21RigidFuture.caps_phase21_to24_rigid width rows hc base hb).1"));
 check("rigid.full.type",api.direct_defining_contracts.some(d=>d.name==="caps_phase21_to24_rigid"&&d.full_type.includes("(rows.getD (base+21) []).take 2=[9,5]")));
 check("rigid.accepted",nodes.get("P196.W20ScalarT240.Terminal21RigidFutureActual").status==="ACCEPTED1084_RESTORE_ONLY");
 check("finite.all16.same",decl("caps_phase5_ten_eight_seven_fifth_ne_two").includes("exact seven_two_impossible y A B C D E F G J K L M N O P R S early late"));
 check("pure.root.exact",api.subjects[0].full_source===context.root_pure);
 check("pure.peer.exact",api.pure_independent_peer.full_index.sources.some(p=>eq(pin(p),pin(api.subjects[0].source))));
 const inv=context.inverse,part=inv.partial_revision;
 check("inverse.forward",context.partial.slice(0,part.offset_utf16)+part.after===actual);
 check("inverse.reverse",actual.slice(0,part.offset_utf16)+part.before===context.partial);
 check("inverse.new.actual",inv.new_modules[1].full_source===actual);
 check("inverse.new.pure",inv.new_modules[0].full_source===api.subjects[0].full_source);
 check("parent.api.bound",api.parent.api.git_blob===context.parent_api.git_blob);
 check("baseline.exact",eq(api.baseline,context.parent.baseline));
 check("no.execution",Object.values(api.execution).every(v=>v===0));
 const findings=checks.filter(c=>!c.ok);
 return{schema:"P196_THIRD8_SEVEN2_AUTHOR_STATIC_CHECKS_V1",status:findings.length?"FINDINGS":"PASS_STATIC_ONLY",count:checks.length,findings,checks,qualification:"Identity, source text, exact caller/cut/seam/API/closure comparisons only; no Lean elaboration, source/provider/controller invocation or finite certificate evaluation."};
}