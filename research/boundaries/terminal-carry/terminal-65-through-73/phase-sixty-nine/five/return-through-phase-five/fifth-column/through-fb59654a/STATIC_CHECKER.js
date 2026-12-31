function reviewFiveThreeFifth(api,registry,ledger,inverse,baseline,P){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}: {})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(raw,p)=>{const v=P.textPin(raw);return v.git_blob===p.git_blob&&v.bytes===p.bytes&&v.sha256===p.sha256;};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s])),own=new Map(api.subjects.map(s=>[s.module,s])),nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n])),reg=new Map(registry.map(r=>[r.module,r])),consumed=new Set(ledger.consumed_source_ids),retained=new Map(api.retained_defining_contracts.map(d=>[d.module+"|"+d.name,d]));
 ck("canonical.registry1073",registry.length===1073);ck("canonical.ledger756",ledger.count===756&&consumed.size===756);
 ck("subjects2",api.subjects.length===2);ck("own34",api.own_declarations.length===34);ck("audits18",api.subjects.reduce((n,s)=>n+s.audits.length,0)===18);
 for(const s of api.subjects){
  ck("own.identity."+s.module,pin(s.full_source,s.source));
  ck("own.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1])));
  ck("own.options."+s.module,eq(s.options,Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0])));
  ck("own.audits."+s.module,eq(s.literal_ordered_audits,Array.from(s.full_source.matchAll(/^#print axioms\s+.*$/gm),m=>m[0])));
  ck("own.unconsumed."+s.module,!consumed.has(s.source.git_blob));ck("own.unaccepted."+s.module,!reg.has(s.module));
  ck("own.no_shortcut."+s.module,!/\bsorry\b|\badmit\b|native_decide|run_tac|#eval|#reduce|decide \+kernel/.test(s.full_source));
  for(const a of s.audit_records){const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);ck("audit.public."+s.module+"."+a.name,d?.visibility==="public"&&d.kind==="theorem");ck("audit.label."+s.module+"."+a.name,a.expected_printed_name===d?.qualified_name);}
 }
 for(const s of api.whole_sources){ck("whole.identity."+s.module,pin(s.full_source,s.source));ck("whole.node."+s.module,eq(s.source,nodes.get(s.module)?.source));ck("whole.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+([^\s]+)$/gm),m=>m[1])));ck("whole.node_imports."+s.module,eq(s.imports,nodes.get(s.module)?.imports));}
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const s=whole.get(d.module);ck("decl.source."+d.module+"."+d.name,!!s&&eq(d.source,s.source));ck("decl.body."+d.module+"."+d.name,!!s&&s.full_source.includes(d.full_declaration));ck("decl.type."+d.module+"."+d.name,d.full_declaration.startsWith(d.full_type));ck("decl.identity."+d.module+"."+d.name,pin(d.full_declaration,d.declaration_identity));
  if(own.has(d.module)){ck("decl.offset."+d.module+"."+d.name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);if(d.kind==="theorem"){const m=/\s*:=\s*by\b/.exec(d.full_declaration);ck("decl.outer_type."+d.name,!!m&&d.full_type===d.full_declaration.slice(0,m.index).trimEnd());}}
 }
 const changed=new Map(api.inherited_current_rebindings.map(r=>[r.module,r]));
 for(const s of baseline.whole){const candidate=changed.get(s.module)?.historical_whole||whole.get(s.module);ck("parent.whole."+s.module,pin(JSON.stringify(candidate),s.identity));}
 for(const d of baseline.declarations){const r=changed.get(d.module),candidate=r?r.historical_contracts.find(x=>x.name===d.name):retained.get(d.module+"|"+d.name);ck("parent.decl."+d.module+"."+d.name,!!candidate&&pin(JSON.stringify(candidate),d.identity));}
 for(const r of api.inherited_current_rebindings){ck("rebind.whole."+r.module,eq(r.current_whole,whole.get(r.module)));for(const d of r.current_contracts)ck("rebind.decl."+r.module+"."+d.name,eq(d,retained.get(d.module+"|"+d.name)));ck("rebind.header_set."+r.module,r.historical_contracts.every(d=>r.current_contracts.some(e=>e.name===d.name&&e.full_type===d.full_type)));}
 for(const d of api.direct_contracts)ck("direct."+d.module+"."+d.name,eq(d,retained.get(d.module+"|"+d.name)));
 for(const b of api.direct_private_helper_bindings){ck("alias.local."+b.local_alias,api.own_declarations.some(d=>eq(d,b.local_declaration)));ck("alias.binding."+b.local_alias,whole.get(b.binding_module)?.full_source.includes(b.full_binding));ck("alias.source."+b.local_alias,eq(b.binding_source,whole.get(b.binding_module)?.source));ck("alias.target."+b.local_alias,eq(b.target_declaration,retained.get(b.target_module+"|"+b.target_name)));}
 const expected=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 ck("graph.edges",eq(expected,api.current_boundary.edges));ck("graph.unique_nodes",nodes.size===606&&nodes.size===api.current_boundary.nodes.length);ck("graph.unique_edges",new Set(expected.map(e=>e.from+"|"+e.to)).size===expected.length);ck("graph.edge_counts",expected.filter(e=>e.kind==="project").length===1265&&expected.filter(e=>e.kind==="sdk").length===31);
 const order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i])),counts={};
 for(const n of nodes.values()){counts[n.status]=(counts[n.status]||0)+1;if(n.status==="ACCEPTED1073_RESTORE_ONLY"){ck("accepted.source."+n.module,eq(n.source,reg.get(n.module)?.source));ck("accepted.imports."+n.module,eq(n.imports,reg.get(n.module)?.imports));}else{ck("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));if(n.status!=="ORIGINAL61_EXPLICIT_UNINVOKED")ck("pending.whole."+n.module,eq(n.source,whole.get(n.module)?.source));}}
 ck("graph.status_counts",eq(counts,api.current_boundary.status_counts));ck("graph.accepted550",counts.ACCEPTED1073_RESTORE_ONLY===550);ck("graph.old_uninvoked41",counts.ORIGINAL61_EXPLICIT_UNINVOKED===41);ck("graph.fresh_repairs2",counts.MEASURED_ORIGINAL61_REPAIR_UNINVOKED===2);
 for(const e of expected){ck("edge.closed."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));ck("edge.order."+e.from+"->"+e.to,e.kind==="sdk"||order.get(e.to)<order.get(e.from));}
 ck("graph.closed",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
 const fullR14=retained.get("P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra|selected_of_equations");ck("inherited.r14_type_complete",fullR14?.full_type.length===1295&&fullR14.full_type.endsWith("p2:=p2}"));
 ck("parent.phase5_peer",api.parents.phase5_to17.peer_index.git_blob==="e6a28e4274d02261eeba239dc7e57dbab6831f6a");ck("parent.early_peer",api.parents.early_forward.independent_peer.status==="CLOSED_NO_SOURCE_AMENDMENT"&&api.parents.early_forward.peer_index.git_blob==="0aef3372fe7578c26f50c1e134cc3bb4d41a75d8");
 for(let i=0;i<2;i++){const s=api.subjects[i],op=inverse.operations[i],rev=inverse.reverse[1-i];ck("addition."+s.module,op.before===null&&op.after===s.full_source&&eq(op.after_identity,s.source));ck("reverse."+s.module,rev.after===null&&rev.before===s.full_source&&eq(rev.before_identity,s.source));}
 const actual=api.subjects[1].full_source;
 const tokens=[
 "prior : Terminal5TenThreeNineFuture.ColumnProfile",
 "future : ∃ a11 b12 c13 d14 e15 f16 : Fin 2,",
 "Terminal11SixFourth.ActualProfile width rows base t a11 b12 c13 d14 e15 f16",
 "Terminal11SixFourth.profile_fourth width rows hc base hb t q11",
 "Terminal11SixFourth.selected_values t a11.val c13.val future.selected",
 "have link5 : A5.val=(x+a.val)/10 := old.Acut.trans rec5",
 "have link6 : B6.val=(u+b.val)/10 := old.Bcut.trans rec6",
 "have link7 : C7.val=(v+c.val)/10 := old.Ccut.trans rec7",
 "have link8 : D8.val=(w+d.val)/10 := old.Dcut.trans rec8",
 "have link9 : E9.val=(y+e.val)/10 := old.Ecut.trans rec9",
 "have link10 : F10.val=(z+f.val)/10 := old.Fcut.trans rec10",
 "have gate5 : (x+a.val)/10=1 := link5.symm.trans Aone",
 "have gate6 : (u+b.val)/10=0 := link6.symm.trans Bzero",
 "have gate7 : (v+c.val)/10=1 := link7.symm.trans Cone",
 "have gate9 : (y+e.val)/10=1 := link9.symm.trans Eone",
 "have hw : 5≤width := Nat.le_trans (by decide : 5≤9) old.prior.seed.width_nine",
 "have nine : u5=9 := old.future.selected.1",
 "rcases old.prior.forward.middle with first | second | third",
 "prior : Terminal5TenThreeNineFuture.OriginalProfile",
 "profile_columns width rows hc (nextBase base) (nextBase_allowed base hb) hw"];
 tokens.forEach((t,i)=>ck("same_source."+i,actual.includes(t)));
 ck("caller.no_new_premise",api.original_caller.no_new_public_premise===true);
 ck("caller.original_binders",api.own_declarations.filter(d=>d.kind==="theorem"&&d.name.startsWith("caps_phase57")).every(d=>d.full_type.includes(api.original_caller.full_binders.trim())));
 ck("witness105",api.witnesses.prior===105);
 ck("six_crops",eq(api.crops,[[5,5,5],[6,5,5],[7,5,5],[8,5,4],[9,4,4],[10,4,4]]));
 return {schema:"P196_FIVE_THREE_NINE_FIFTH_TEXT_CHECKS_V1",status:checks.every(c=>c.ok)?"PASS_STATIC_ONLY":"FINDINGS",count:checks.length,findings:checks.filter(c=>!c.ok),checks,execution:{source:0,provider:0,compiler:0,kernel:0,classifier:0,controller:0,native:0,ref:0}};
}
