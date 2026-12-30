
function checkFiveSix(a,ctx,H){
const checks=[];function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error(name);}
const whole=new Map(a.whole_sources.map(s=>[s.module,s])),nodes=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
for(const s of a.whole_sources){ck("whole_pin:"+s.module,H.equal(H.textPin(s.full_source),s.source));ck("whole_imports:"+s.module,H.equal(s.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7)),s.imports));ck("whole_node:"+s.module,H.equal(nodes.get(s.module)?.source,s.source));}
for(const d of [...a.own_declarations,...a.retained_defining_contracts]){const s=whole.get(d.module);ck("defining_source:"+d.qualified_name,!!s&&H.equal(s.source,d.source));ck("defining_body:"+d.qualified_name,s.full_source.includes(d.full_declaration));const p=H.textPin(d.full_declaration),q=d.declaration_identity;ck("declaration_pin:"+d.qualified_name,p.git_blob===q.git_blob&&p.bytes===q.bytes&&p.sha256===q.sha256);}
for(const s of a.subjects){ck("subject_source:"+s.module,H.equal(H.textPin(s.full_source),s.source));ck("subject_audits:"+s.module,H.equal(s.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")),s.literal_ordered_audits));ck("no_holes:"+s.module,!/\b(sorry|admit|sorryAx|native_decide)\b|^axiom\s|^unsafe\s/m.test(s.full_source));ck("unconsumed:"+s.module,!ctx.consumed.includes(s.source.git_blob));}
ck("unique_nodes",nodes.size===a.current_boundary.nodes.length);
for(const n of nodes.values())for(const d of n.imports)ck("import:"+n.module+":"+d,!d.startsWith("P196.")||nodes.has(d));
for(const e of a.current_boundary.edges)ck("edge:"+e.from+":"+e.to,nodes.get(e.from)?.imports.includes(e.to)&&(e.kind!=="project"||nodes.has(e.to)));
const actual=a.subjects[1].full_source;
ck("caller_exact",actual.includes(a.caller.unchanged_assumptions));
ck("same105_order",a.witnesses.current.length===105&&H.equal(a.witnesses.current,ctx.parent_witnesses));
ck("same105_prior",actual.includes("prior : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base "+a.witnesses.current.map(x=>x.name).join(" ")));
for(const b of a.direct_private_helper_bindings){ck("private_use:"+b.alias,actual.includes(b.local_declaration.full_declaration));ck("private_target:"+b.alias,whole.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));}
ck("two_aliases",a.direct_private_helper_bindings.length===2);
ck("six_actual_witnesses",a.witnesses.new_nat.length===3&&a.witnesses.new_bits.length===3);
ck("whole8_guard_reused",actual.includes("Terminal69EightSeventhEleventhClosed.caps_phase57_five_seventeen_four69two_seventh69_not_eight"));
return {schema:"P196_FIVE_SIX_COMPLETE_API_TEXT_CHECKS_V1",status:"CLOSED_SOURCE_ONLY_UNCOMPILED",checks,counts:{checks:checks.length,...a.counts},source_execution:false};
}
