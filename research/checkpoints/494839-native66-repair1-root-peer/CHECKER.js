function verifyRepairOne(a,iv,registry,batch,fetched,pin,eq){
 const checks=[],c=(name,v)=>checks.push({name,pass:!!v}),reg=new Map(registry.map(x=>[x.module,x]));
 c("fetched source",a.full_source===fetched);c("current pin",eq(pin(a.full_source),a.subject.source));c("original pin",eq(pin(a.original_full_source),a.original_source));c("whole inverse originals",iv.whole_original_source===a.original_full_source&&iv.whole_repaired_source===a.full_source);
 let f=a.original_full_source,b=a.full_source;for(const op of iv.operations){c("unique old",f.split(op.before).length===2);f=f.replace(op.before,op.after);}for(const op of iv.operations.slice().reverse()){c("unique new",b.split(op.after).length===2);b=b.replace(op.after,op.before);}c("forward",f===a.full_source);c("reverse",b===a.original_full_source);
 for(const p of["import ","set_option ","#print axioms "])c("literal "+p,eq(a.full_source.split("\n").filter(x=>x.startsWith(p)),a.original_full_source.split("\n").filter(x=>x.startsWith(p))));
 c("no escape",!/\b(?:sorry|admit|sorryAx|native_decide)\b|^axiom\s/m.test(a.full_source));c("old rejection",batch.results.some(x=>x.source.git_blob===a.original_source.git_blob&&x.status==="REJECTED"&&x.exit_code===1));c("fresh uninvoked",!batch.results.some(x=>x.source.git_blob===a.subject.source.git_blob));
 for(const d of a.declarations)c("declaration "+d.name,a.full_source.includes(d.full_declaration));
 const sources=[...a.direct_supplier_whole_sources,...a.additional_exact_support_sources],byPin=new Map(sources.map(s=>[s.source.git_blob,s]));
 for(const s of sources){c("full supplier "+s.module,eq(pin(s.full_source),s.source));const r=reg.get(s.module),p=batch.results.find(x=>x.module===s.module&&x.status==="PASS");c("supplier source "+s.module,r?eq(r.source,s.source):!!p&&eq(p.source,s.source));}
 for(const x of a.private_alias_bindings){c("alias syntax "+x.own_abbreviation,byPin.get(x.syntax_source.git_blob)?.full_source.includes(x.syntax_declaration));c("alias target "+x.own_abbreviation,byPin.get(x.target_source.git_blob)?.full_source.includes(x.target_full_declaration));}
 const nodes=new Map(a.boundary.nodes.map(n=>[n.module,n])),pos=new Map(a.boundary.topological_order.map((n,i)=>[n,i]));let accepted=0,fresh=0,observed=0;
 for(const n of nodes.values()){const r=reg.get(n.module),p=batch.results.find(x=>x.module===n.module&&x.status==="PASS");if(r){accepted++;c("canonical source "+n.module,eq(r.source,n.source));c("canonical imports "+n.module,eq(r.imports,n.imports));}else if(n.module===a.subject.module){fresh++;c("fresh node",eq(n.source,a.subject.source));}else{observed++;c("PASS node",!!p&&eq(p.source,n.source));}c("ordered node "+n.module,pos.has(n.module));}
 for(const e of a.boundary.project_edges)c("edge "+e.from+" -> "+e.to,nodes.get(e.from)?.imports.includes(e.to)&&pos.get(e.to)<pos.get(e.from));
 c("counts",accepted===356&&fresh===1&&observed===1&&a.private_alias_bindings.length===5&&a.declarations.length===14&&a.subject.audits.length===5);
 return{checks,comparisons:checks.length,findings:checks.filter(x=>!x.pass),counts:{accepted,fresh,observed,nodes:nodes.size}};
}
