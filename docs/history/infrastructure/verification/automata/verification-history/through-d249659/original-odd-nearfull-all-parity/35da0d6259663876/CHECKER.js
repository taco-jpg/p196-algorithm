function reviewAllParity(api, raw, container, actualRows, inverse, H) {
 function norm(v){return Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;}
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),out=[],ck=(name,pass)=>out.push({name,pass:!!pass});
 const pool=new Map(container.modules.map(p=>[p.module,p])),actual=new Map(actualRows.map(p=>[p.module,p]));
 pool.set(api.subject.module,{...api.subject});
 ck("subject exact independent source",eq(H.textPin(raw),api.subject.source)&&raw===api.subject.source_text);
 ck("source forbidden proof shortcuts absent",!(/\b(sorry|admit|axiom|native_decide)\b/.test(raw)));
 ck("imports exact",eq([...raw.matchAll(/^import (.+)$/gm)].map(x=>x[1]),api.subject.imports));
 ck("two defs nine theorems",api.own_declarations.length===11&&api.own_declarations.filter(x=>x.kind==="def").length===2&&api.own_declarations.filter(x=>x.kind==="theorem").length===9);
 ck("nine literal ordered audits",api.ordered_audits.length===9&&eq(raw.split("\n").filter(x=>x.startsWith("#print axioms ")),api.ordered_audits.map(x=>x.command)));
 for(const d of api.own_declarations){ck("own interval "+d.name,raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("own header "+d.name,d.full_declaration.startsWith(d.full_header)&&eq(H.textPin(d.full_header),d.header_identity));ck("own identity "+d.name,eq(d.source,api.subject.source)&&eq(H.textPin(d.full_declaration),d.declaration_identity));}
 for(const d of api.direct_defining_contracts){const p=pool.get(d.module);ck("contract interval "+d.qualified_name,p&&p.source_text.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);ck("contract header "+d.qualified_name,d.full_declaration.startsWith(d.full_header)&&eq(H.textPin(d.full_header),d.header_identity));ck("contract identity "+d.qualified_name,eq(d.source,p?.source)&&eq(H.textPin(d.full_declaration),d.declaration_identity));}
 for(const p of pool.values()){ck("full source "+p.module,eq(H.textPin(p.source_text),p.source));ck("full imports "+p.module,eq([...p.source_text.matchAll(/^import (.+)$/gm)].map(x=>x[1]),p.imports));}
 ck("exact26 source closure",pool.size===26&&api.complete_source_closure.module_count===26);
 ck("exact24 passed providers",api.current_provider_catalogue.length===24);
 for(const p of api.current_provider_catalogue){const a=actual.get(p.module);ck("actual prior pass source/object "+p.module,a&&eq(p.source,a.source)&&eq(p.object,a.object));}
 ck("one pending exact9c73 parent",api.current_pending_prerequisites.length===1&&api.current_pending_prerequisites[0].source.git_blob==="9c73cd42aae39fa604e876faa3264f3c09804069");
 const driver=api.public_type_audit.source_text;
 ck("full driver identity",eq(H.textPin(driver),api.public_type_audit.source));
 ck("eleven explicit public types",api.public_type_audit.public_type_count===11&&api.public_type_audit.examples.length===11&&[...driver.matchAll(/^example\b/gm)].length===11);
 ck("child namespace exact",driver.includes("namespace "+api.subject.module+"\n"));
 ck("driver imports subject only",eq([...driver.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[api.subject.module]));
 ck("driver source audits exact",eq(driver.split("\n").filter(x=>x.startsWith("#print axioms ")),api.ordered_audits.map(x=>"#print axioms "+x.qualified_name)));
 for(let i=0;i<api.public_type_audit.examples.length;i++){const e=api.public_type_audit.examples[i],d=api.own_declarations[i];ck("driver exact source header "+d.name,e.source_header===d.full_header&&e.qualified_name===d.qualified_name);ck("driver exact explicit type "+d.name,e.driver_header===d.full_header.replace(/^(def|theorem) [A-Za-z0-9_]+/,"example")&&driver.includes(e.driver_header+" :="));ck("driver exact application "+d.name,driver.includes("  "+e.application+"\n"));}
 ck("new source addition inverse",inverse.before.absent===true&&eq(inverse.after.source,api.subject.source)&&inverse.after.source_text===raw);
 const topo=api.graph.topological_order,pos=new Map(topo.map((m,i)=>[m,i])),edges=[];
 for(const p of pool.values())for(const imp of p.imports)if(pool.has(imp))edges.push([p.module,imp]);
 ck("graph exactly26 distinct modules",topo.length===26&&pos.size===26&&[...pool.keys()].every(m=>pos.has(m)));
 ck("graph all imports accounted",eq(edges.map(x=>x.join("|")).sort(),api.graph.project_edges.map(x=>x.join("|")).sort()));
 ck("graph dependency order",edges.every(([m,i])=>pos.get(i)<pos.get(m)));
 ck("graph missing cycles empty",api.graph.missing.length===0&&api.graph.cycles.length===0);
 ck("outside fixed Guard9 and no compilation claim",api.subject.status==="SOURCE_ONLY_UNCOMPILED_OUTSIDE_FIXED_GUARD9"&&api.scope.source_execution===0&&api.scope.new_nonexistence_claim===false);
 return out;
}