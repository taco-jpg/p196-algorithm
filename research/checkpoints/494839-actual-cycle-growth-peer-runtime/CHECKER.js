function actualGrowthPeer(D,H){
 const C=[],canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v),eq=(n,a,b)=>C.push({name:n,pass:canon(a)===canon(b)}),ok=(n,b)=>C.push({name:n,pass:!!b});
 const a=D.api.data,s=D.source.raw,t=D.driver.raw,cl=D.closure.data,g=D.graph.data,p=D.providers.data,targets=D.targets.data.targets;
 for(const[n,v]of Object.entries(D))if(v.raw&&v.pin)eq("input "+n,H.textPin(v.raw),v.pin);
 eq("subject source",a.subject.source,D.source.pin);eq("subject driver",a.subject.driver,D.driver.pin);eq("whole source",a.whole_source_utf8,s);
 eq("whole declarations",a.own_declarations,D.declarations.data.rows);eq("whole types",a.public_types,D.types.data.rows);
 eq("whole contracts",a.direct_defining_contracts.contracts,D.contracts.data.contracts);
 const {reference,...clBody}=a.complete_source_closure;eq("whole closure",clBody,cl);
 eq("source declarations",[...s.matchAll(/^theorem (\S+)/gm)].map(x=>x[1]),a.own_declarations.map(x=>x.name));
 eq("source audits",[...s.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),a.own_declarations.map(x=>x.name));
 eq("driver audits",[...t.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),a.own_declarations.map(x=>x.qualified_name));
 eq("three examples",[...t.matchAll(/^example\b/gm)].length,3);

 for(let j=0;j<3;j++){const d=a.own_declarations[j],v=a.public_types[j],n="type"+j+" ";
  eq(n+"declaration",s.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);eq(n+"header slice",s.slice(d.source_header_start_utf16,d.source_header_end_utf16),d.full_header);
  eq(n+"declaration hash",H.textPin(d.full_declaration),d.declaration_identity);eq(n+"header hash",H.textPin(d.full_header),d.header_identity);
  eq(n+"source",d.source,D.source.pin);eq(n+"driver",v.driver,D.driver.pin);eq(n+"header",v.full_header,d.full_header);eq(n+"type",v.full_type,d.full_type);
  eq(n+"type hash",H.textPin(v.full_type),v.type_identity);eq(n+"example slice",t.slice(v.driver_start_utf16,v.driver_end_utf16),v.full_imported_example);
  eq(n+"example hash",H.textPin(v.full_imported_example),v.example_identity);
  ok(n+"applied theorem",v.full_imported_example.endsWith("@"+v.qualified_name+" "+v.explicit_arguments.join(" ")));
  eq(n+"full header transported",v.full_imported_example.split(" :=\n")[0].replace(/\s+/g," ").trim(),d.full_header.replace("theorem "+d.name,"example").replace(/\s+/g," ").trim());
 }
 for(const c of a.direct_defining_contracts.contracts){const r=D[c.source.git_blob];eq(c.name+" supplier pin",r.pin,c.source);eq(c.name+" defining slice",r.raw.slice(c.source_start_utf16,c.source_end_utf16),c.full_declaration);eq(c.name+" declaration hash",H.textPin(c.full_declaration),c.declaration_identity);eq(c.name+" header hash",H.textPin(c.full_header),c.header_identity);ok(c.name+" header prefix",c.full_declaration.startsWith(c.full_header));}
 const closed=new Set(["Std"]),needed=new Set();
 for(const row of cl.modules){for(const imp of row.imports)ok(row.module+" ordered "+imp,closed.has(imp));closed.add(row.module);needed.add(row.module);
  if(row.object){const other=p.providers.find(z=>z.module===row.module);ok(row.module+" qualified exists",!!other);for(const n of ["source","object","imports"])eq(row.module+" "+n,row[n],other?.[n]);}
  else if(row.module!==a.subject.module){const other=targets.find(z=>z.module===row.module);ok(row.module+" pending exists",!!other);eq(row.module+" current pending source",row.source,other?.source);eq(row.module+" pending imports",row.imports,other?.imports);eq(row.module+" native pending",row.status,other?.native_status);}
 }
 eq("topological order",cl.topological_order,cl.modules.map(z=>z.module));eq("65 unique modules",needed.size,65);eq("53 actual object providers",cl.modules.filter(z=>z.object).length,53);eq("11 pending parents",cl.modules.filter(z=>!z.object&&z.module!==a.subject.module).length,11);
 eq("current actual32",cl.actual32,D.adoption.pin);eq("current953",cl.current953,D.context.pin);eq("same graph",cl.current_graph,D.graph.pin);
 return {schema:"P196_ACTUAL_CYCLE_GROWTH_DISTINCT_STATIC_CHECKS_V1",comparisons:C.length,findings:C.filter(z=>!z.pass),checks:C,native_or_source_execution:0,original_endpoint_access:0};
}
