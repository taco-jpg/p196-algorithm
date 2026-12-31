function reviewR13Packet(input,P){
const a=input.api,C=[],ok=(name,value)=>C.push({name,ok:!!value});
const eq=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
const S=new Map([...a.whole_sources,...a.subjects].map(x=>[x.module,x]));
const N=new Map(a.current_boundary.nodes.map(x=>[x.module,x]));
const R=new Map(input.registry.map(x=>[x.module,x])),T=new Map(input.selection.subjects.map(x=>[x.module,x]));
ok("subject.count",a.subjects.length===2);ok("audit.count",a.subjects[0].audits.length===17&&a.subjects[1].audits.length===4);
for(const s of S.values()){
 ok("source.hash."+s.module,eq(P.textPin(s.full_source),s.source));
 ok("source.node."+s.module,eq(N.get(s.module)?.source,s.source));
 ok("source.imports."+s.module,P.equal([...s.full_source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),s.imports));
}
for(const s of a.subjects){
 ok("audit.order."+s.module,P.equal([...s.full_source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[0]),s.literal_ordered_audits));
 ok("source.no_shortcut."+s.module,!/\b(sorry|admit|native_decide|axiom)\b/.test(s.full_source));
 ok("source.no_evaluation."+s.module,!/decide\s*\+kernel|#eval|#reduce/.test(s.full_source));
 for(const r of s.audit_records){const d=a.own_declarations.find(x=>x.module===s.module&&x.qualified_name===r.qualified_name);ok("audit.public."+r.qualified_name,d?.kind==="theorem"&&d.visibility==="public");ok("audit.printed."+r.qualified_name,r.expected_printed_name===r.qualified_name);}
}
for(const [scope,D]of [["own",a.own_declarations],["retained",a.retained_defining_contracts]]){
 const seen=new Set();for(const d of D){const k=d.module+"::"+d.name,s=S.get(d.module);
 ok(scope+".unique."+k,!seen.has(k));seen.add(k);
 ok(scope+".source."+k,eq(s?.source,d.source));
 ok(scope+".body."+k,!!s&&s.full_source.includes(d.full_declaration));
 ok(scope+".body_hash."+k,eq(P.textPin(d.full_declaration),d.declaration_identity));
 ok(scope+".type."+k,typeof d.full_type==="string"&&d.full_type.length>0);
 }
}
for(const d of [...a.direct_contracts,...a.inherited_profile_contracts])ok("direct."+d.module+"::"+d.name,P.equal(a.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name),d));
for(const x of a.direct_private_helper_bindings){
 ok("alias.owner."+x.alias,eq(S.get(x.binding_module)?.source,x.binding_source));
 ok("alias.body."+x.alias,S.get(x.binding_module)?.full_source.includes(x.full_binding));
 ok("alias.target_source."+x.alias,eq(S.get(x.target_module)?.source,x.target_source));
 ok("alias.target_name."+x.alias,x.full_binding.includes("`"+x.target_module)&&x.full_binding.includes("`"+x.target_qualified_name));
 ok("alias.private."+x.alias,x.target_declaration.visibility==="private");
 ok("alias.target_body."+x.alias,P.equal(a.retained_defining_contracts.find(d=>d.module===x.target_module&&d.name===x.target_name),x.target_declaration));
 ok("alias.local."+x.alias,x.local_declaration.full_declaration.includes(x.alias));
}
const raw=a.subjects[1].full_source,parent=S.get("P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual").full_source;
const params=s=>s.slice(s.indexOf("structure OriginalProfile")+25,s.indexOf(" : Prop where",s.indexOf("structure OriginalProfile")));
ok("original.same_parameters",params(raw)===params(parent));
const must=[
["original.full_prior","prior : Terminal69FiveSeventhColumnRefined.OriginalProfile "],
["same.early_typed","have early : Terminal0SixOneFifth.ActualProfile width rows (nextBase base)\n      p2 z0 y1 J0 J1 J2 J3 J4 A0 A1 :="],
["same.early_route","root.prior.prior.prior.prior.prior.fifth"],
["same.flow","have flow := old.prior.prior.prior"],
["same.not_eleven","Terminal76OneSixthNextFifthElevenClosed.columns_not_eleven\n    width rows hc base hb n76 v77 v78 v79 z0 A76 B77 C78 D79 flow"],
["same72","late.w72value.trans same72nine"],
["width.internal","profile_return_columns width rows hc base hb (old.five_width_nine five)"],
["actual79.length","have length79 : (Q rows base 79).length=width := ports79.1"],
["actual79.crop","take_succ_getD (Q rows base 79) 5"],
["actual79.inlet","LatePrefixBoundary.caps_phase79_inlet\n    width rows hc base hb 6 (by decide) hw6"],
["actual0.base","ActualPrefixForward.caps_forward_prefix\n    width rows hc (nextBase base) hbnext 0"],
["actual1.base","ActualPrefixForward.caps_forward_prefix\n    width rows hc (nextBase base) hbnext 1"],
["same.source_port","same_source_ten_four z0 y1 p2 A1.val early.selected z10 a1zero"],
["same.phase2","(Q rows (nextBase base) 2).take 4=[3,9,15,4]"],
["next.sixth","next_sixth : n0≤5 ∨ n0=9"]];
for(const [name,s]of must)ok(name,raw.includes(s));
ok("late.public",parent.includes("\nstructure LateColumnProfile")&&!parent.includes("private structure LateColumnProfile"));
ok("late.no_private_type_binding",!raw.includes('elab "p196FiveThirteenLateProfile"'));
for(const c of a.witnesses.new_cuts){const base=typeof c.phase==="number"?"base "+c.phase:"(nextBase base) "+c.phase.slice(-1);
 ok("cut."+c.new,raw.includes(c.new+".val=H rows "+base+" "+c.depth));
 ok("link."+c.new,raw.includes(c.old+".val=("+c.source_coordinate+"+"+c.new+".val)/10"));
}
const E=a.current_boundary.edges,edgeSet=new Set(E.map(e=>e.from+"->"+e.to+"::"+e.kind));
for(const e of input.parentBoundary.edges)ok("graph.old."+e.from+"->"+e.to,edgeSet.has(e.from+"->"+e.to+"::"+e.kind));
const derived=[];for(const n of N.values())for(const to of n.imports)derived.push({from:n.module,to,kind:a.current_boundary.sdk_modules.includes(to)?"sdk":"project"});
ok("graph.exact_edges",P.equal(derived,E));ok("graph.unique_nodes",N.size===a.current_boundary.nodes.length);
ok("graph.no_missing",a.current_boundary.missing.length===0);ok("graph.no_cycles",a.current_boundary.cycles.length===0);
const pos=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));ok("graph.topology_complete",pos.size===N.size);
for(const e of E){ok("graph.target."+e.from+"->"+e.to,e.kind==="sdk"?["Std","Lean"].includes(e.to):N.has(e.to));if(e.kind==="project")ok("graph.order."+e.from+"->"+e.to,pos.get(e.to)<pos.get(e.from));}
const count={accepted:0,selected61:0,outside61:0};
for(const n of N.values()){
 if(n.status==="ACCEPTED1053_RESTORE_ONLY"){count.accepted++;ok("status.accepted."+n.module,eq(R.get(n.module)?.source,n.source));}
 else if(n.status==="SELECTED_NATIVE61_OUTCOME_UNKNOWN"){count.selected61++;const t=T.get(n.module);ok("status.selected."+n.module,eq(t?.source,n.source)&&t.index===n.native61_index);}
 else{count.outside61++;ok("status.outside."+n.module,!R.has(n.module)&&!T.has(n.module));}
}
for(const [k,v]of Object.entries(count))ok("counts."+k,a.counts[k]===v);
const old=input.record60.dispositions.find(d=>d.module==="P196.W20ScalarT240.Terminal76OneSixthNextFifthElevenClosedActual");
ok("no11.original60",old?.index===57&&old.classification==="EXPLICIT_UNINVOKED"&&old.invocations===0&&old.source.git_blob==="ba67b18c33b06f8a50c221eec2cb2509e06a874e");
ok("no11.unconsumed",!input.ledgerRaw.includes("ba67b18c33b06f8a50c221eec2cb2509e06a874e"));
for(const s of a.subjects){const op=input.inverse.operations.find(x=>x.after.git_blob===s.source.git_blob);
 ok("inverse.path."+s.module,op?.before===null&&op.path===s.relative_source);
 ok("inverse.body."+s.module,op?.after_text===s.full_source);ok("inverse.hash."+s.module,eq(op?.after,s.source));
 ok("new.unconsumed."+s.module,!input.ledgerRaw.includes(s.source.git_blob));
}
ok("elaborator.count",a.own_elaborators.length===1&&raw.includes(a.own_elaborators[0].full_declaration));
for(const [key,v]of [["own_declarations",a.own_declarations.length],["retained_contracts",a.retained_defining_contracts.length],["whole_sources",a.whole_sources.length],["recursive_modules",N.size],["project_import_edges",E.filter(e=>e.kind==="project").length],["sdk_import_edges",E.filter(e=>e.kind==="sdk").length]])ok("counts."+key,a.counts[key]===v);
return{schema:"P196_FIVE_THIRTEEN_RETURN_AUTHOR_STATIC_CHECKS_V1",scope:"SOURCE_TEXT_IDENTITIES_CONTRACTS_BINDINGS_AND_IMPORTS_ONLY",counts:{checks:C.length,findings:C.filter(c=>!c.ok).length},findings:C.filter(c=>!c.ok),checks:C,execution:{Lean:false,source:false,classifier:false,certificate:false,provider_replay:false,native:false,controller:false,workflow:false,ref:false}};
}
