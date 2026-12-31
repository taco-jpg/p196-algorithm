function reviewA9Stock(I,H,parse){
 const checks=[],eq=(n,a,b)=>checks.push({name:n,pass:H.equal(a,b)}),ok=(n,v)=>eq(n,!!v,true);
 const pin=(n,s,p)=>{const q=H.textPin(s);for(const k of ["git_blob","bytes","sha256"])eq(n+"."+k,q[k],p[k]);};
 const imports=s=>[...s.matchAll(/^import\s+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 const a=I.api,c=I.closure,module=a.subject.module,source=I.source,driver=I.driver;
 pin("source",source,I.index.source);pin("driver",driver,I.index.driver);pin("api",I.apiRaw,I.index.api);pin("inverse",I.inverseRaw,I.index.inverse);
 eq("api.source_dictionary",a.subject.source,I.index.source);eq("api.driver_dictionary",a.imported_type_driver.source,I.index.driver);
 eq("api.source_literal",a.subject.source_text,source);eq("api.driver_literal",a.imported_type_driver.source_text,driver);
 eq("source.imports",imports(source),a.subject.imports);eq("driver.imports",imports(driver),[module]);
 ok("driver.namespace",driver.includes("namespace "+module+".TypeAudit"));ok("driver.noncomputable",driver.includes("noncomputable section"));
 ok("driver.qualified_Word",!/(?<![A-Za-z0-9_.])Word\b/.test(strip(driver)));
 for(const [n,s]of [["source",source],["driver",driver]])ok(n+".no_unchecked_commands",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(strip(s)));
 for(const s of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ok("option."+s,source.includes("set_option "+s));
 const own=parse(source,module,H),pub=own.filter(x=>x.visibility==="public");
 eq("own.count",own.length,23);eq("own.private",own.length-pub.length,4);eq("public.count",pub.length,19);eq("api.own_count",a.own_declarations.length,23);
 for(let i=0;i<own.length;i++){
  const x=own[i],y=a.own_declarations[i],k="own."+x.name;
  for(const [field,l,r]of [["name",x.name,y.name],["kind",x.kind,y.kind],["qualified_name",x.qualified_name,y.qualified_name],["private",x.visibility==="private",y.private],["header",x.full_header,y.header],["type",x.full_type,y.full_type],["body",x.full_declaration,y.whole_declaration],["start",x.source_start_utf16,y.start_utf16],["end",x.source_end_utf16,y.end_utf16],["header_id",x.header_identity,y.header_identity],["body_id",x.declaration_identity,y.declaration_identity]])eq(k+"."+field,l,r);
  for(const [l,r]of [["(",")"],["[","]"],["{","}"],["⟨","⟩"]]){let depth=0,bad=false;for(const q of x.full_header){if(q===l)depth++;if(q===r)depth--;if(depth<0)bad=true;}ok(k+".balanced"+l+r,!bad&&depth===0);}
 }
 const examples=[...driver.matchAll(/^example\b([\s\S]*?) := by\n  exact ([^\n]+)/gm)];
 eq("driver.examples",examples.length,19);eq("api.public",a.public_contracts.length,19);
 for(let i=0;i<pub.length;i++){
  const x=pub[i],y=a.public_contracts[i],e=examples[i],k="type."+x.name;
  eq(k+".header",y.header,x.full_header);eq(k+".type",y.full_type,x.full_type);
  eq(k+".driver_signature",e[1].trim(),x.full_header.replace(/^(?:def|theorem)\s+\S+\s*/,"").trim());
  eq(k+".driver_target",e[2].trim(),x.qualified_name+(x.explicit_arguments.length?" "+x.explicit_arguments.join(" "):""));
 }
 const lit=[...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),qualified=lit.map(x=>module+"."+x);
 eq("audits.count",lit.length,14);eq("audits.literal",lit,a.literal_ordered_audits);eq("audits.api",qualified,a.ordered_audits);
 eq("audits.driver",[...driver.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),qualified);
 eq("audits.driver_metadata",a.imported_type_driver.ordered_audits,qualified);
 eq("driver.metadata_count",a.imported_type_driver.public_types,19);
 for(const [k,left,right]of [["own",I.contracts.own_declarations,a.own_declarations],["public",I.contracts.public_types,a.public_contracts],["direct",I.contracts.direct_defining_contracts,a.direct_defining_contracts],["audits",I.contracts.ordered_audits,qualified]])eq("full_contracts."+k,left,right);
 eq("inverse.files",I.inverse.files.length,2);
 for(let i=0;i<2;i++){const f=I.inverse.files[i],s=i===0?source:driver;eq("inverse."+i+".before",f.before,null);eq("inverse."+i+".after",f.after.text,s);pin("inverse."+i,s,f.after.pin);}
 for(const k of ["source_executions","driver_executions","provider_executions"])eq("inverse."+k,I.inverse[k],0);
 const nodes=new Map(c.nodes.map(n=>[n.module,n])),edges=[],sdk=new Set,order=c.order;
 eq("closure.count",nodes.size,17);eq("closure.order_count",order.length,17);eq("closure.order_unique",new Set(order).size,17);eq("closure.missing",c.missing,[]);
 eq("closure.own",nodes.get(module).source_text,source);
 for(const n of c.nodes){pin("closure."+n.module,n.source_text,n.source);eq("closure."+n.module+".imports",imports(n.source_text),n.imports);
  for(const d of n.imports)if(d.startsWith("P196.")){edges.push([n.module,d]);ok("edge."+n.module+"."+d,nodes.has(d));ok("topology."+n.module+"."+d,order.indexOf(d)<order.indexOf(n.module));}else sdk.add(d);
 }
 eq("closure.edges",edges.map(JSON.stringify).sort(),c.edges.map(JSON.stringify).sort());eq("closure.edge_count",edges.length,19);
 eq("closure.sdk",[...sdk].sort(),["Std"]);eq("api.order",a.complete_source_closure.topological_order,order);eq("api.edges",a.complete_source_closure.project_edges,c.edges.length);
 const actual=new Map(I.cache.restored_rows.map(r=>[r.module,r])),providers=new Map(I.authority.providers.map(r=>[r.module,r]));
 eq("providers.count",providers.size,16);eq("providers.own_absent",providers.has(module),false);
 for(const [name,p]of providers){const r=actual.get(name),n=nodes.get(name);ok("provider."+name+".row",!!r);
  for(const k of ["git_blob","bytes","sha256"]){eq("provider."+name+".source."+k,p.source[k],r.source[k]);eq("provider."+name+".object."+k,p.object[k],r.object[k]);eq("provider."+name+".closure."+k,n.source[k],p.source[k]);}
  if(p.status==="ACTUAL_ORIGINAL_GUARD10_SOURCE_AND_IMPORTED_TYPES_PASS"){eq("provider."+name+".qualified_receipt",p.original_qualified_receipt,r.qualified_receipt);eq("provider."+name+".type_receipt",p.original_type_receipt,r.imported_type_receipt);eq("provider."+name+".source_run",p.original_source_run,r.original_source_run);}else eq("provider."+name+".status",p.status,"PASS_COPIED_NO_REENTRY");
 }
 const locations=[];eq("direct.count",a.direct_defining_contracts.length,30);
 for(const d of a.direct_defining_contracts){const n=nodes.get(d.module),p=providers.get(d.module),k="direct."+d.qualified_name,start=n.source_text.indexOf(d.full_declaration);
  ok(k+".unique_literal",start>=0&&n.source_text.indexOf(d.full_declaration,start+1)<0);
  if(Number.isInteger(d.source_start_utf16)&&Number.isInteger(d.source_end_utf16))eq(k+".span",n.source_text.slice(d.source_start_utf16,d.source_end_utf16),d.full_declaration);
  locations.push({name:d.qualified_name,module:d.module,start_utf16:start,end_utf16:start+d.full_declaration.length});
  pin(k+".header",d.full_header,d.header_identity);pin(k+".declaration",d.full_declaration,d.declaration_identity);ok(k+".header_prefix",d.full_declaration.startsWith(d.full_header));
  for(const f of ["git_blob","bytes","sha256"]){eq(k+".source."+f,d.source[f],n.source[f]);eq(k+".object."+f,d.provider_object[f],p.object[f]);}
  if(/^(?:private )?(?:def|theorem)\b/.test(d.full_declaration))eq(k+".complete_header",parse(d.full_declaration+"\n#print axioms __review_boundary",d.module,H)[0].full_header,d.full_header);
 }
 for(const e of [...I.map.entries,...I.append.entries]){const s=I.rawByGit[e.sha];ok("readback."+e.path,typeof s==="string");if(typeof s==="string")pin("publication."+e.path,s,{git_blob:e.sha,bytes:e.bytes,sha256:e.sha256});}
 eq("publication.paths",new Set([...I.map.entries,...I.append.entries].map(x=>x.path)).size,15);eq("publication.no_activation",I.map.includes_activation,false);
 for(const name of ["canonical_tenth_positive","canonical_tenth_zero"])eq("composition."+name+".ten_steps",(own.find(x=>x.name===name).return_type.match(/\bstepWord\b/g)||[]).length,10);
 ok("reserve.successor",own.find(x=>x.name==="three_edge_positive").full_type.includes("seventhWord (n + 1)"));
 ok("reserve.no_truncated_subtraction",!/\bn\s*-\s*1\b/.test(strip(source)));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"P196_NINE_STOCK_UPDATE_DISTINCT_STATIC_CHECKS_V1",status:failures.length?"FINDINGS":"PASS_TEXT_ONLY",comparison_count:checks.length,finding_count:failures.length,checks,failures,direct_locations:locations,execution:{lean:0,source:0,driver:0,provider:0,trajectory:0,original_endpoints:0}};
}