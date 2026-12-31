
function checkActualRepairs(a,inv,ctx,H,parse){
const checks=[];const ck=(n,p)=>{checks.push({name:n,pass:!!p});if(!p)throw Error(n);};
let headers=0,unchanged=0,audits=0;
for(const r of inv.repairs){
const s=a.subjects.find(x=>x.original60_index===r.index),ev=ctx.failures.find(x=>x.index===r.index);
ck("old_exact_evidence:"+r.index,r.full_old_source===ev.records["SOURCE.lean.txt"].raw);
ck("old_pin:"+r.index,H.equal(H.textPin(r.full_old_source),r.old_source));
ck("new_pin:"+r.index,H.equal(H.textPin(r.full_current_source),r.current_source)&&H.equal(s.source,r.current_source)&&s.full_source===r.full_current_source);
let f=r.full_old_source;for(const op of r.operations){ck("forward_unique:"+r.index,f.split(op.old).length===2);f=f.replace(op.old,op.replacement);}ck("forward_exact:"+r.index,f===r.full_current_source);
let b=f;for(const op of r.inverse_operations){ck("reverse_unique:"+r.index,b.split(op.old).length===2);b=b.replace(op.old,op.replacement);}ck("reverse_exact:"+r.index,b===r.full_old_source);
const p=parse(r.full_old_source,r.module,r.old_source,H),q=parse(f,r.module,r.current_source,H);
ck("headers:"+r.index,H.equal(p.declarations.map(x=>[x.name,x.full_type]),q.declarations.map(x=>[x.name,x.full_type])));
for(let i=0;i<p.declarations.length;i++)if(!r.changed_declarations.includes(p.declarations[i].name)){ck("unchanged_body:"+r.index+":"+p.declarations[i].name,p.declarations[i].full_declaration===q.declarations[i].full_declaration);unchanged++;}
ck("imports_options_audits:"+r.index,H.equal(p.imports,q.imports)&&H.equal(p.options,q.options)&&H.equal(p.audits,q.audits));
ck("consumed_old_fresh_new:"+r.index,ctx.consumed.includes(r.old_source.git_blob)&&!ctx.consumed.includes(r.current_source.git_blob));
ck("rejected_original:"+r.index,ctx.rows.find(x=>x.index===r.index)?.classification==="CONSUMED_COMPLETE_REJECTED");
ck("no_holes:"+r.index,!/\b(sorry|admit|sorryAx|native_decide)\b|^axiom\s|^unsafe\s/m.test(f));
headers+=q.declarations.length;audits+=q.audits.length;
}

const wholes=new Map([...a.whole_defining_sources,...a.subjects].map(x=>[x.module,x]));
for(const s of a.whole_defining_sources)ck("whole_pin:"+s.module,H.equal(H.textPin(s.full_source),s.source));
for(const d of [...a.own_declarations,...a.complete_retained_declarations,...a.direct_contracts]){const s=wholes.get(d.module);ck("defining_source:"+d.qualified_name,!!s&&H.equal(s.source,d.source));ck("defining_body:"+d.qualified_name,s.full_source.includes(d.full_declaration));}
const accepted=new Map(ctx.registry.map(x=>[x.source.git_blob,x])),own=new Set(a.subjects.map(s=>s.source.git_blob)),nodes=new Map(a.dependency_boundary.modules.map(x=>[x.module,x]));
let providers=0;
for(const n of nodes.values()){if(!own.has(n.source.git_blob)){const p=accepted.get(n.source.git_blob);ck("accepted_provider:"+n.module,!!p&&p.module===n.module&&H.equal(p.source,n.source)&&H.equal(p.imports,n.imports));providers++;}
for(const dep of n.imports)ck("dependency:"+n.module+":"+dep,!dep.startsWith("P196.")||nodes.has(dep));}
ck("exact_totals",headers===27&&unchanged===24&&audits===9&&providers===426);
return{schema:"P196_NATIVE60_ACTUAL_THREE_ROOT_CHECKS_V1",status:"CLOSED_FRESH_SOURCE_ONLY_UNINVOKED",checks,counts:{checks:checks.length,headers,unchanged_declarations:unchanged,audits,accepted_import_providers:providers,nodes:nodes.size},source_execution:false};
}
