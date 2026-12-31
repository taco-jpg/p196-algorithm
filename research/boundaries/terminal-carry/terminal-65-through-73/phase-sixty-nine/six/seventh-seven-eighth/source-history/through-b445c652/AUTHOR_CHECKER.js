function checkSixSevenPacket(I,P) {
 const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:P.equal(a,b)}),ok=(n,b)=>checks.push({name:n,pass:!!b});
 const whole=new Map(I.whole_sources.map(x=>[x.module,x])),nodes=new Map(I.boundary.nodes.map(x=>[x.module,x])),reg=new Map(I.registry.map(x=>[x.module,x]));
 const own=I.subjects.flatMap(x=>x.declarations),all=own.concat(I.retained_contracts),dm=new Map(all.map(x=>[x.module+"::"+x.name,x]));
 eq("own.source_count",I.subjects.length,2);eq("own.audit_counts",I.subjects.map(x=>x.audits.length),[17,8]);eq("own.declarations",own.length,40);
 for(const s of I.subjects){
  eq("subject.identity."+s.module,P.textPin(s.full_source),s.source);eq("subject.imports."+s.module,[...s.full_source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),s.imports);
  eq("subject.audit_order."+s.module,[...s.full_source.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),s.audits.map(x=>x.name));
  ok("subject.no_admit."+s.module,!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b/.test(s.full_source));
  eq("subject.graph_binding."+s.module,nodes.get(s.module).source,s.source);
 }
 for(const row of I.whole_sources){
  eq("whole.identity."+row.module,P.textPin(row.full_source),row.source);
  eq("whole.imports."+row.module,[...row.full_source.matchAll(/^import\s+(\S+)/gm)].map(x=>x[1]),row.imports);
  if(nodes.has(row.module)){eq("whole.current_node."+row.module,row.source,nodes.get(row.module).source);eq("whole.node_imports."+row.module,row.imports,nodes.get(row.module).imports);}
 }
 for(const d of all){
  const raw=whole.get(d.module)?.full_source;
  ok("contract.whole_owner."+d.module+"::"+d.name,typeof raw==="string");
  if(typeof raw!=="string")continue;
  eq("contract.owner_pin."+d.module+"::"+d.name,d.source,whole.get(d.module).source);
  ok("contract.exact_body."+d.module+"::"+d.name,raw.includes(d.full_declaration.trimEnd()));
  ok("contract.type_prefix."+d.module+"::"+d.name,d.full_declaration.startsWith(d.full_type));
  const p=P.textPin(d.full_declaration);
  eq("contract.body_identity."+d.module+"::"+d.name,p,{git_blob:d.declaration_identity.git_blob,bytes:d.declaration_identity.bytes,sha256:d.declaration_identity.sha256});
 }
 for(const d of I.direct_contracts)eq("direct.exact."+d.qualified_name,d,dm.get(d.module+"::"+d.name));
 const edgeSet=new Set(I.boundary.edges.map(x=>x.from+"=>"+x.to+"|"+x.kind));
 eq("graph.unique_edges",edgeSet.size,I.boundary.edges.length);
 for(const n of I.boundary.nodes){
  for(const imp of n.imports){const sdk=["Std","Lean"].includes(imp);ok("graph.edge."+n.module+"=>"+imp,edgeSet.has(n.module+"=>"+imp+"|"+(sdk?"sdk":"project")));if(!sdk)ok("graph.import_present."+n.module+"=>"+imp,nodes.has(imp));}
  if(reg.has(n.module)){eq("graph.accepted_source."+n.module,n.source,reg.get(n.module).source);eq("graph.accepted_imports."+n.module,n.imports,reg.get(n.module).imports);eq("graph.accepted_status."+n.module,n.status,"ACCEPTED1053_RESTORE_ONLY");}
 }
 eq("graph.no_missing",I.boundary.missing,[]);eq("graph.no_cycles",I.boundary.cycles,[]);
 eq("graph.node_count",I.boundary.nodes.length,580);eq("graph.project_edges",I.boundary.edges.filter(x=>x.kind==="project").length,1208);eq("graph.sdk_edges",I.boundary.edges.filter(x=>x.kind==="sdk").length,31);
 const order=new Map(I.boundary.topological_modules.map((x,n)=>[x,n]));
 for(const e of I.boundary.edges.filter(x=>x.kind==="project"))ok("graph.topological."+e.from+"=>"+e.to,order.get(e.to)<order.get(e.from));
 const oldIDs=I.binding_changes.map(x=>x.old_source.git_blob);
 for(const n of I.boundary.nodes)ok("graph.no_consumed_predecessor."+n.module,!oldIDs.includes(n.source.git_blob));
 for(const b of I.binding_changes){
  const row=I.record.dispositions.find(x=>x.index===b.original60_index);
  eq("repair.old_source."+b.original60_index,row.source,b.old_source);eq("repair.old_rejected."+b.original60_index,row.classification,"CONSUMED_COMPLETE_REJECTED");
  eq("repair.current."+b.original60_index,nodes.get(b.module).source,b.current_source);ok("repair.current_fresh."+b.original60_index,!I.ledger.consumed_source_ids.includes(b.current_source.git_blob));ok("repair.current_not_accepted."+b.original60_index,!reg.has(b.module));
 }
 const edge=(a,b)=>edgeSet.has(a+"=>"+b+"|project");
 for(const a of I.aliases){
  const owner=whole.get(a.binding_module),target=whole.get(a.target_module);
  eq("alias.binding_pin."+a.alias,a.binding_source,owner.source);ok("alias.literal_binding."+a.alias,owner.full_source.includes(a.full_binding));
  eq("alias.target_pin."+a.alias,a.target_source,target.source);ok("alias.exact_target."+a.alias,target.full_source.includes(a.target_declaration.full_declaration.trimEnd()));
  eq("alias.local_decl."+a.alias,a.local_declaration,own.find(x=>x.module===a.use_module&&x.name===a.local_alias));
  eq("alias.use_pin."+a.alias,a.use_source,I.subjects[1].source);
  for(const [kind,route]of[["use",a.import_route],["target",a.target_import_route]])for(let j=1;j<route.length;j++)ok("alias.route."+a.alias+"."+kind+"."+j,edge(route[j-1],route[j]));
 }
 const inv=I.inverse,op=inv.operations[0];
 eq("completion.old_pin",P.textPin(inv.full_before),inv.old);eq("completion.current_pin",P.textPin(inv.full_after),inv.current);eq("completion.current_source",inv.full_after,I.subjects[1].full_source);
 eq("completion.old_span",inv.full_before.slice(op.offset_utf16,op.offset_utf16+op.before.length),op.before);
 eq("completion.new_span",inv.full_after.slice(op.offset_utf16,op.offset_utf16+op.after.length),op.after);
 eq("completion.forward",inv.full_before.slice(0,op.offset_utf16)+op.after+inv.full_before.slice(op.offset_utf16+op.before.length),inv.full_after);
 eq("completion.reverse",inv.full_after.slice(0,op.offset_utf16)+op.before+inv.full_after.slice(op.offset_utf16+op.after.length),inv.full_before);
 const source=I.subjects[1].full_source;
 for(const s of[
  "prior : Terminal69SixSeventhNinthAncestry.OriginalProfile ",
  "future : Terminal69SixSeventhFuturePorts.OriginalProfile ",
  "old.prior.early_columns six","old.columns six","future.future_columns six",
  "future.prior.J71cut.symm.trans fields.1","future.prior.J73cut.symm.trans fields.2.1",
  "profile_incoming\n    width rows hc base hb hw9 entry67 entry68 old67",
  "col.I67cut.symm.trans fields.2.1",
  "incoming : ∃ x67 y68 r69 : Nat, ∃ A67 B68 : Fin 2,",
  "∃ x69 y70 z71 w72 t73 : Nat, ∃ A69 B70 C71 D72 E73 : Fin 2,",
  "change (Q rows base 67).getD (width-1) 0=scalar (base+67) at tail",
  "exact False.elim ((scalar67_not_five base hb) (value67.symm.trans tail))",
  "phase69_cut8_zero := refined.2.2","phase71_eighth_eleven := refined.2.1",
  "phase75_seventh_values := actual_last"
 ])ok("caller.literal."+s,source.includes(s));
 const wrapper=own.find(x=>x.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_profile");
 for(const text of["(hc : capsB width rows=true)","(hb : base=0 ∨ base=80 ∨ base=160)","(hfive : (Q rows base 57).getD 2 0=5)","(hseventeen : (Q rows base 57).getD 3 0=17)","(hfifth : (Q rows base 57).getD 4 0=17)","(hone : (Q rows base 69).getD 2 0=1)","(htwo : (Q rows base 69).getD 3 0=2)"])ok("caller.premise."+text,wrapper.full_type.includes(text));
 ok("caller.no_external_width",!/\(hw\d?\s*:/.test(wrapper.full_type));ok("caller.no_six_premise",!/\(six\s*:/.test(wrapper.full_type));
 return{schema:"P196_SIX_SEVEN_EIGHT_AUTHOR_STATIC_CHECKS_V1",status:checks.every(x=>x.pass)?"SOURCE_API_STATIC_CHECKS_CLOSED":"FINDINGS",checks_count:checks.length,findings:checks.filter(x=>!x.pass),checks,qualification:"Author static source/API/import/inverse checking only. No Lean elaboration, source/provider execution, classifier evaluation, independent mathematical peer or acceptance claim."};
}
