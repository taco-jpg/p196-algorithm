
function checkSixSeven(api,ctx,H){
const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
const sources=new Map(api.whole_sources.map(x=>[x.module,x]));
for(const s of api.subjects){
ck("subject_pin:"+s.module,H.equal(H.textPin(s.full_source),s.source));
ck("subject_whole:"+s.module,sources.get(s.module)?.full_source===s.full_source);
ck("subject_imports:"+s.module,H.equal(s.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),s.imports));
ck("subject_audits:"+s.module,H.equal(s.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")),s.literal_ordered_audits));
ck("subject_clean:"+s.module,!/\b(sorry|admit|sorryAx|native_decide)\b|^axiom\s|^unsafe\s/m.test(s.full_source));
ck("subject_unconsumed:"+s.module,!ctx.consumed.includes(s.source.git_blob));
}
for(const s of api.whole_sources){
ck("whole_pin:"+s.module,H.equal(H.textPin(s.full_source),s.source));
ck("whole_imports:"+s.module,H.equal(s.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7).trim()),s.imports));
}
for(const d of [...api.own_declarations,...api.retained_defining_contracts,...api.direct_supplier_contracts]){
const s=sources.get(d.module);
ck("declaration_source:"+d.module+":"+d.name,!!s&&H.equal(s.source,d.source));
ck("declaration_body:"+d.module+":"+d.name,s.full_source.includes(d.full_declaration));
const p=H.textPin(d.full_declaration),q=d.declaration_identity;
ck("declaration_pin:"+d.module+":"+d.name,p.git_blob===q.git_blob&&p.bytes===q.bytes&&p.sha256===q.sha256);
}
const nodes=new Map(api.current_boundary.nodes.map(x=>[x.module,x]));
ck("unique_nodes",nodes.size===api.current_boundary.nodes.length);
ck("no_missing_cycles",api.current_boundary.missing.length===0&&api.current_boundary.cycles.length===0);
for(const n of nodes.values()){
for(const dep of n.imports)ck("edge:"+n.module+":"+dep,!dep.startsWith("P196.")||nodes.has(dep));
const whole=sources.get(n.module);if(whole)ck("node_whole_pin:"+n.module,H.equal(whole.source,n.source));
}
for(const e of api.current_boundary.edges)ck("declared_edge:"+e.from+":"+e.to,nodes.get(e.from)?.imports.includes(e.to)&&(e.kind!=="project"||nodes.has(e.to)));

const inv=api.specification_correction.complete_inverse_body;
let fresh=inv.full_old_source;for(const op of inv.operations){ck("repair_unique:"+op.offset_utf16,fresh.split(op.old).length===2);fresh=fresh.replace(op.old,op.replacement);}
ck("repair_forward",fresh===api.subjects[0].full_source&&fresh===inv.full_current_source);
let old=fresh;for(const op of inv.inverse_operations){ck("reverse_unique:"+op.offset_utf16,old.split(op.old).length===2);old=old.replace(op.old,op.replacement);}
ck("repair_reverse",old===inv.full_old_source);
const actual=api.subjects[1].full_source,pure=api.subjects[0].full_source;
ck("existing_source_gate_call",pure.includes("hc hd image71 gate71 gate72"));
ck("source_gate_declared",pure.includes("(source_gate : (y+c)/10=1)"));
ck("caller_assumptions_unchanged",api.caller.unchanged_assumptions===api.caller.parent_unchanged_assumptions&&actual.includes(api.caller.unchanged_assumptions));
ck("original105_order",api.witnesses.witness_order.length===105&&H.equal(api.witnesses.witness_order,ctx.parentWitnessOrder));
ck("same105_prior",actual.includes("prior : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base "+api.witnesses.witness_order.map(x=>x.name).join(" ")));
ck("same105_future",actual.includes("future : Terminal69SixSeventhFuturePorts.OriginalProfile width rows base "+api.witnesses.witness_order.map(x=>x.name).join(" ")));
for(const row of api.witnesses.fresh_rows){
ck("actual_coordinate:"+row.s,actual.includes("let x"+row.s+" := (Q rows base "+row.s+").getD "+row.xi+" 0"));
ck("actual_cut:"+row.s,actual.includes("change F"+row.s+".val=H rows base "+row.s+" "+row.k+" at F"+row.s+"cut"));
ck("actual_forward:"+row.s,actual.includes("width rows hc base hb "+row.s+" (by decide) (by decide) "+row.k+" (by decide) hw"+row.k+" "+row.r+" (by decide)"));
}
ck("prior_late_retained",actual.includes("prior : Terminal69SixSeventhFuturePorts.FutureColumns"));
ck("three_aliases",api.direct_private_helper_bindings.length===3);
for(const b of api.direct_private_helper_bindings){
ck("alias_use:"+b.alias,actual.includes(b.local_declaration.full_declaration));
ck("alias_target:"+b.alias,!!sources.get(b.target_module)&&sources.get(b.target_module).full_source.includes(b.target_declaration.full_declaration));
}
return {schema:"P196_SIX_EIGHTH7_ROOT_SOURCE_CHECKS_V1",status:"CLOSED_SOURCE_ONLY_UNCOMPILED",checks,counts:{checks:checks.length,subjects:api.subjects.length,own:api.own_declarations.length,retained:api.retained_defining_contracts.length,whole:sources.size,nodes:nodes.size,audits:api.subjects.reduce((n,s)=>n+s.literal_ordered_audits.length,0)},source_execution:false};
}
