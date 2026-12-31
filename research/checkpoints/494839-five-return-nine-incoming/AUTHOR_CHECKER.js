function reviewIncoming(api,registry,ledger,inverse,baseline,P){
 const checks=[],ck=(id,ok,detail)=>checks.push({id,ok:!!ok,...(!ok?{detail}:{})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(raw,p)=>{const q=P.textPin(raw);return !!p&&q.git_blob===p.git_blob&&q.bytes===p.bytes&&q.sha256===p.sha256;};
 const whole=new Map(api.whole_sources.map(s=>[s.module,s])),nodes=new Map(api.current_boundary.nodes.map(n=>[n.module,n])),own=new Map(api.subjects.map(s=>[s.module,s])),reg=new Map(registry.map(r=>[r.module,r])),consumed=new Set(ledger.consumed_source_ids),ret=new Map(api.retained_defining_contracts.map(d=>[d.module+"|"+d.name,d]));
 ck("canonical1073",registry.length===1073);ck("consumed756",ledger.count===756&&consumed.size===756);
 ck("own2",own.size===2);ck("own23",api.own_declarations.length===23);ck("audits13",api.subjects.reduce((n,s)=>n+s.audits.length,0)===13);
 for(const s of api.subjects){
  ck("own.identity."+s.module,pin(s.full_source,s.source));
  ck("own.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));
  ck("own.options."+s.module,eq(s.options,Array.from(s.full_source.matchAll(/^set_option\s+.*$/gm),m=>m[0])));
  ck("own.audits."+s.module,eq(s.literal_ordered_audits,Array.from(s.full_source.matchAll(/^#print axioms\s+.*$/gm),m=>m[0])));
  ck("own.pending."+s.module,!reg.has(s.module)&&!consumed.has(s.source.git_blob));
  ck("own.no_shortcut."+s.module,!/\bsorry\b|\badmit\b|native_decide|run_tac|#eval|#reduce|decide \+kernel/.test(s.full_source));
  for(const a of s.audit_records){const d=api.own_declarations.find(d=>d.module===s.module&&d.name===a.name);ck("audit.public."+s.module+"."+a.name,d?.visibility==="public"&&d.kind==="theorem");ck("audit.label."+s.module+"."+a.name,a.expected_printed_name===d?.qualified_name);}
 }
 for(const s of whole.values()){ck("whole.identity."+s.module,pin(s.full_source,s.source));ck("whole.node."+s.module,eq(s.source,nodes.get(s.module)?.source));ck("whole.imports."+s.module,eq(s.imports,Array.from(s.full_source.matchAll(/^import\s+(\S+)$/gm),m=>m[1])));ck("whole.node_imports."+s.module,eq(s.imports,nodes.get(s.module)?.imports));}
 for(const d of [...api.own_declarations,...api.retained_defining_contracts]){
  const s=whole.get(d.module);ck("decl.source."+d.module+"."+d.name,eq(d.source,s?.source));ck("decl.body."+d.module+"."+d.name,s?.full_source.includes(d.full_declaration));ck("decl.type."+d.module+"."+d.name,d.full_declaration.startsWith(d.full_type));ck("decl.identity."+d.module+"."+d.name,pin(d.full_declaration,d.declaration_identity));
  if(own.has(d.module)){ck("decl.offset."+d.module+"."+d.name,s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);if(d.kind==="theorem"){const m=/\s*:=\s*by\b/.exec(d.full_declaration);ck("decl.outer_type."+d.name,!!m&&d.full_type===d.full_declaration.slice(0,m.index).trimEnd());}}
 }
 for(const s of baseline.whole)ck("parent.whole."+s.module,pin(JSON.stringify(whole.get(s.module)),s.identity));
 for(const d of baseline.declarations)ck("parent.decl."+d.module+"."+d.name,pin(JSON.stringify(ret.get(d.module+"|"+d.name)),d.identity));
 for(const n of baseline.nodes){let current=nodes.get(n.module);if(current?.status==="PARENT_SOURCE_ONLY_OUTSIDE62_UNINVOKED")current={...current,status:"SOURCE_ONLY_OWN_UNCOMPILED_OUTSIDE62"};ck("parent.node."+n.module,pin(JSON.stringify(current),n.identity));}
 for(const d of api.direct_contracts)ck("direct."+d.module+"."+d.name,eq(d,ret.get(d.module+"|"+d.name)));
 for(const b of api.direct_private_helper_bindings){ck("alias.local."+b.local_alias,api.own_declarations.some(d=>eq(d,b.local_declaration)));ck("alias.binding."+b.local_alias,whole.get(b.binding_module)?.full_source.includes(b.full_binding));ck("alias.source."+b.local_alias,eq(b.binding_source,whole.get(b.binding_module)?.source));ck("alias.target."+b.local_alias,eq(b.target_declaration,ret.get(b.target_module+"|"+b.target_name)));}
 const expected=api.current_boundary.nodes.flatMap(n=>n.imports.map(to=>({from:n.module,to,kind:to.startsWith("P196.")?"project":"sdk"})));
 ck("graph.edges",eq(expected,api.current_boundary.edges));ck("graph.nodes608",nodes.size===608&&nodes.size===api.current_boundary.nodes.length);ck("graph.unique_edges",new Set(expected.map(e=>e.from+"|"+e.to)).size===expected.length);ck("graph.counts",expected.filter(e=>e.kind==="project").length===1269&&expected.filter(e=>e.kind==="sdk").length===31);
 const counts={},order=new Map(api.current_boundary.topological_modules.map((m,i)=>[m,i]));
 for(const n of nodes.values()){counts[n.status]=(counts[n.status]||0)+1;if(n.status==="ACCEPTED1073_RESTORE_ONLY"){ck("accepted.source."+n.module,eq(n.source,reg.get(n.module)?.source));ck("accepted.imports."+n.module,eq(n.imports,reg.get(n.module)?.imports));}else{ck("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));if(n.status!=="ORIGINAL61_EXPLICIT_UNINVOKED")ck("pending.whole."+n.module,eq(n.source,whole.get(n.module)?.source));}}
 ck("graph.statuses",eq(counts,api.current_boundary.status_counts));ck("graph.accepted550",counts.ACCEPTED1073_RESTORE_ONLY===550);ck("graph.uninvoked41",counts.ORIGINAL61_EXPLICIT_UNINVOKED===41);ck("graph.repairs2",counts.MEASURED_ORIGINAL61_REPAIR_UNINVOKED===2);
 for(const e of expected){ck("edge.closed."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):nodes.has(e.to));ck("edge.order."+e.from+"->"+e.to,e.kind==="sdk"||order.get(e.to)<order.get(e.from));}
 ck("graph.closed",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
 for(let i=0;i<2;i++){const s=api.subjects[i],op=inverse.operations[i],rev=inverse.reverse[1-i];ck("addition."+s.module,op.before===null&&op.after===s.full_source&&eq(op.after_identity,s.source));ck("reverse."+s.module,rev.after===null&&rev.before===s.full_source&&eq(rev.before_identity,s.source));}
 const raw=api.subjects[1].full_source,tokens=[
 "have fwd := old.prior.prior.forward","rcases old.prior.prior.phase2 with first | second",
 "phase2_nine_source p z2 I2.val (Nat.le_of_lt_succ I2.isLt) ports image9",
 "Nat.le_trans (by decide : 6≤9) old.prior.prior.seed.width_nine",
 "have q2 : (Q rows (nextBase base) 2).take 6=[3,9,15,p,5,s2] := ext2.1",
 "have q3 : (Q rows (nextBase base) 3).take 6=[9,13,5,10,9,s3] := ext3.1",
 "have q4 : (Q rows (nextBase base) 4).take 6=[0,7,12,0,9,s4] := ext4.1",
 "have link2 : I2.val=(s2+J2.val)/10 := fwd.I2cut.trans rec2",
 "have link3 : I3.val=(s3+J3.val)/10 := fwd.I3cut.trans rec3",
 "have link4 : I4.val=(s4+J4.val)/10 := fwd.I4cut.trans rec4",
 "have gate3 : (s3+J3.val)/10=0 := link3.symm.trans cuts.1",
 "have gate4 : (s4+J4.val)/10=0 := link4.symm.trans cuts.2.1",
 "exact old.fifth.xvalue.trans","rcases old.fifth.values with hx | hx | hx | hx | hx",
 "prior : Terminal5TenThreeNineFifth.ReturnFifthHistory",
 "prior : Terminal5TenThreeNineFifth.OriginalProfile",
 "col.prior.prior.prior.forward.xvalue",
 "Terminal5TenThreeNineFifth.caps_phase57_five_seventeen_four69two_seventh69_five_return_nine_fifth_profile"
 ];tokens.forEach((t,i)=>ck("same."+i,raw.includes(t)));
 ck("caller.no_new_premise",api.original_caller.no_new_public_premise===true);
 ck("caller.binders",api.own_declarations.filter(d=>d.kind==="theorem"&&d.name.startsWith("caps_phase57")).every(d=>d.full_type.includes(api.original_caller.full_binders.trim())));
 ck("witness105",api.witnesses.prior===105);ck("conditional36",api.witnesses.conditional_retained===36);ck("crops",eq(api.crops,[[2,6,6],[3,6,6],[4,6,5]]));
 ck("r14.type_complete",ret.get("P196.W20ScalarT240.Terminal69FiveFourteenNextThirteenAlgebra|selected_of_equations")?.full_type.length===1295);
 return {schema:"P196_FIVE_THREE_NINE_INCOMING_TEXT_CHECKS_V1",status:checks.every(x=>x.ok)?"PASS_STATIC_ONLY":"FINDINGS",count:checks.length,findings:checks.filter(x=>!x.ok),checks,execution:{source:0,provider:0,compiler:0,kernel:0,classifier:0,controller:0,native:0,ref:0}};
}