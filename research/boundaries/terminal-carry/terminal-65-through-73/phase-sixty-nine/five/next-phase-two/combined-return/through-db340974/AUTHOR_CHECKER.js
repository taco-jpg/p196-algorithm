function reviewFiveSameReturn(input,P){
const a=input.api,C=[],check=(name,pass)=>C.push({name,ok:!!pass});
const eq=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
const sources=new Map(a.whole_sources.map(s=>[s.module,s]));
const nodes=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
const registry=new Map(input.registry.map(r=>[r.module,r]));
const selection=new Map(input.selection.subjects.map(r=>[r.module,r]));
check("one.new.subject",a.subjects.length===1);
check("whole.unique",sources.size===a.whole_sources.length);
check("graph.unique",nodes.size===a.current_boundary.nodes.length);
check("new.declarations.seven",a.own_declarations.length===7);
check("audits.four",a.subjects[0].audits.length===4);
for(const s of sources.values()){
 check("whole.hash."+s.module,eq(P.textPin(s.full_source),s.source));
 check("whole.node."+s.module,eq(nodes.get(s.module)?.source,s.source));
 check("whole.imports."+s.module,P.equal([...s.full_source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),s.imports));
}
for(const scope of ["own_declarations","retained_defining_contracts"]){
 const seen=new Set();
 for(const d of a[scope]){
  const key=d.module+"::"+d.name,s=sources.get(d.module);
  check(scope+".unique."+key,!seen.has(key));seen.add(key);
  check(scope+".source."+key,eq(s?.source,d.source));
  check(scope+".whole_body."+key,!!s&&s.full_source.includes(d.full_declaration));
  check(scope+".header."+key,d.full_declaration.startsWith(d.full_type));
  check(scope+".body_hash."+key,eq(P.textPin(d.full_declaration),d.declaration_identity));
 }
}
for(const d of a.direct_contracts)
 check("direct.exact."+d.module+"::"+d.name,P.equal(a.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name),d));
const raw=a.subjects[0].full_source;
const parent=sources.get("P196.W20ScalarT240.Terminal69FiveSeventhColumnRefinedActual").full_source;
const params=s=>s.slice(s.indexOf("structure OriginalProfile")+"structure OriginalProfile".length,s.indexOf(" : Prop where",s.indexOf("structure OriginalProfile")));
check("same.original105.parameters",params(raw)===params(parent));
check("same.original105.order",a.witnesses.original_order.length===105&&new Set(a.witnesses.original_order).size===105);
check("same.new_witnesses.zero",a.witnesses.new_count===0);
check("same.three_old_applications",raw.split(a.witnesses.same_parameter_application+" old").length-1===3);
for(const target of ["Terminal69FiveSeventhThirteenReturn.profile_original","Terminal69FiveFourteenNextThirteen.profile_original"])
 check("same.full_profile_call."+target,raw.includes(target+"\n    "+a.witnesses.same_parameter_application+" old"));
for(const snippet of [
"prior : Terminal69FiveSeventhColumnRefined.OriginalProfile",
"thirteen : Terminal69FiveSeventhThirteenReturn.OriginalProfile",
"fourteen : Terminal69FiveFourteenNextThirteen.OriginalProfile",
"rcases (old.five_eighth_values five).1 with h13 | h14",
"⟨n9,a76one,v11,b77zero,v2,v4,d79one,z10,a1zero,y2,p4⟩",
"Or.inl ⟨h13,p4,z10,y2,a1zero⟩",
"Or.inr ⟨h14,p13,z5,y6,a0one,a1one⟩",
"(thirteen.thirteen_actual five h13).2.2.1",
"fourteen.next_row five h14",
"five_p2 : (Q rows base 69).getD 6 0=5 → p2=4 ∨ p2=13",
"exact Or.inl h13.2.1",
"exact Or.inr h14.2.1",
"Terminal69FiveSeventhColumnRefined.caps_phase57_five_seventeen_four69two_seventh69_five_refined_profile",
"width rows hc base hb hfive hseventeen hfifth hone htwo"
])check("composition.fragment."+snippet,raw.includes(snippet));
check("source.no_shortcut",!/\b(sorry|admit|native_decide|axiom)\b/.test(raw));
check("source.no_evaluation",!/#eval|#reduce|decide\s*\+kernel/.test(raw));
check("source.no_math_classifier",!/\bomega\b|\bdecide\b/.test(raw));
check("source.no_private_alias",!/\bprivate\b|\belab\b/.test(raw));
check("source.no_new_width_premise",!/\(hw\s*:|\(width_bound\s*:/.test(raw));
check("source.caller.reused",raw.split(a.original_caller).length-1===3);
check("source.audit_order",P.equal([...raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]),a.subjects[0].literal_ordered_audits));
for(const audit of a.subjects[0].audit_records){
 const d=a.own_declarations.find(d=>d.qualified_name===audit.qualified_name);
 check("audit.public."+audit.qualified_name,d?.visibility==="public"&&d.kind==="theorem");
 check("audit.label."+audit.qualified_name,audit.expected_printed_name===d?.qualified_name);
}
for(const [family,bindings] of [["r13",a.inherited_alias_closures.r13],["r14",a.inherited_alias_closures.r14]]){
 for(const v of bindings){
  const name=v.alias??v.local_alias;
  check(family+".alias.owner."+name,eq(sources.get(v.binding_module)?.source,v.binding_source));
  check(family+".alias.binding."+name,!!sources.get(v.binding_module)?.full_source.includes(v.full_binding));
  check(family+".alias.target_source."+name,eq(sources.get(v.target_module)?.source,v.target_source));
  check(family+".alias.target_body."+name,!!sources.get(v.target_module)?.full_source.includes(v.target_declaration.full_declaration));
  check(family+".alias.visibility."+name,v.target_declaration.visibility==="private");
 }
}
const computedEdges=[];
let accepted=0,selected=0,outside=0;
for(const n of nodes.values()){
 const reg=registry.get(n.module),sel=selection.get(n.module);
 if(reg&&eq(reg.source,n.source)){accepted++;check("status.accepted."+n.module,n.status==="ACCEPTED1053_RESTORE_ONLY");}
 else if(sel&&eq(sel.source,n.source)){selected++;check("status.selected61."+n.module,/UNKNOWN/.test(n.status));}
 else {outside++;check("status.outside61."+n.module,!/ACCEPTED|UNKNOWN/.test(n.status)&&/OUTSIDE|SOURCE_ONLY/.test(n.status));}
 for(const im of n.imports){
  const sdk=im==="Std"||im==="Lean";
  check("import.exists."+n.module+"->"+im,sdk||nodes.has(im));
  computedEdges.push({from:n.module,to:im,kind:sdk?"sdk":"project"});
 }
}
check("graph.edges.exact",P.equal(computedEdges,a.current_boundary.edges));
check("graph.count.accepted",accepted===a.counts.accepted);
check("graph.count.selected",selected===a.counts.selected61);
check("graph.count.outside",outside===a.counts.outside61);
const seen=new Set(),active=new Set(),cycles=[];
function walk(m){if(m==="Std"||m==="Lean"||seen.has(m))return;if(active.has(m)){cycles.push(m);return;}active.add(m);const n=nodes.get(m);if(n)for(const im of n.imports)walk(im);active.delete(m);seen.add(m);}
walk(a.subjects[0].module);
check("graph.reachable_all",seen.size===nodes.size);
check("graph.no_cycles",cycles.length===0);
const order=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
for(const e of computedEdges.filter(e=>e.kind==="project"))
 check("graph.topological."+e.from+"->"+e.to,order.get(e.to)<order.get(e.from));
check("graph.module_count",nodes.size===a.counts.recursive_modules);
check("graph.project_edge_count",computedEdges.filter(e=>e.kind==="project").length===a.counts.project_import_edges);
check("graph.sdk_edge_count",computedEdges.filter(e=>e.kind==="sdk").length===a.counts.sdk_import_edges);
check("whole.count",sources.size===a.counts.whole_sources);
check("contracts.count",a.retained_defining_contracts.length===a.counts.retained_contracts);
check("inverse.only_new_file",input.inverse.operations.length===1&&input.inverse.operations[0].before===null);
check("inverse.full_new_body",input.inverse.operations[0].full_after===raw);
check("inverse.new_identity",eq(input.inverse.operations[0].after,a.subjects[0].source));
check("inverse.delete_exact",input.inverse.operations[0].reverse.operation==="DELETE_EXACT_ADDED_FILE"&&eq(input.inverse.operations[0].reverse.expected_source,a.subjects[0].source));
for(const q of a.parent_packet_merge.contract_extent_differences)check("parent.extent."+q.module+"::"+q.name,q.only_trailing_whitespace===true&&q.new_length===q.old_length+1);
check("parent.node_conflicts.zero",a.parent_packet_merge.conflicts.length===0);
check("parent.R13.peer.closed",a.parents.r13.independent_peer.git_blob==="f93fb6535aadd96893d6c0f6f7ab84065e33ebf4");
return {schema:"P196_FIVE_SAME_RETURN_AUTHOR_CHECKS_V1",status:"STATIC_AUTHOR_REVIEW_ONLY",count:C.length,findings:C.filter(x=>!x.ok),checks:C,execution:{source:false,lean:false,certificate:false,controller:false}};
}