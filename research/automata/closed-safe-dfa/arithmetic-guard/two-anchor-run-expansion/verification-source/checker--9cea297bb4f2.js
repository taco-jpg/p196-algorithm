function reviewGuard25RunPairingMetadata(input,H) {
  const checks=[];
  const ck=(label,ok,detail)=>checks.push({label,pass:!!ok,...(ok?{}:{detail:detail??null})});
  const eq=(label,a,b)=>ck(label,H.equal(a,b),{actual:a,expected:b});
  const parse=k=>JSON.parse(input[k].raw);
  const a=parse("api"),o=parse("old_api"),ai=parse("api_inverse"),t=parse("types"),ot=parse("old_types"),ti=parse("types_inverse"),c=parse("closure"),oc=parse("old_closure"),ix=parse("index"),target=parse("target"),auth=parse("authority");
  const s=input.source.raw,d=input.driver.raw;
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const lineAt=(text,pos)=>text.slice(0,pos).split("\n").length;
  const omit=(obj,keys)=>Object.fromEntries(Object.entries(obj).filter(([k])=>!keys.includes(k)));
  const at=(obj,path)=>path.reduce((x,k)=>x[k],obj);
  const changed=(x,y)=>[...new Set([...Object.keys(x),...Object.keys(y)])].filter(k=>!H.equal(x[k],y[k]));
  for(const [k,v] of Object.entries(input))if(v&&typeof v.raw==="string"&&v.pin)eq("input identity "+k,H.textPin(v.raw),v.pin);
  eq("API inverse before text",ai.before.text,input.old_api.raw);
  eq("API inverse after text",ai.after.text,input.api.raw);
  eq("API inverse before pin",pin(ai.before),input.old_api.pin);
  eq("API inverse after pin",pin(ai.after),input.api.pin);
  eq("API changed top-level field set",changed(o,a),ai.changed_top_level_fields);
  for(const k of Object.keys(o).filter(k=>!ai.changed_top_level_fields.includes(k)))eq("literal inherited API field "+k,a[k],o[k]);
  eq("complete source",a.full_source_utf8,s);
  eq("complete driver",a.full_driver_utf8,d);
  eq("API subject source",a.subject.source,input.source.pin);
  eq("API subject driver",a.subject.driver,input.driver.pin);
  eq("target reference",a.target_dictionary,input.target.pin);
  eq("target subject source",target.source,input.source.pin);
  eq("target exact public types",target.types,a.public_types);
  eq("target driver",target.driver,input.driver.pin);
  eq("API closure reference",a.current_closure,input.closure.pin);
  eq("API authority reference",a.current_native_authority,input.authority.pin);
  eq("API source inverse",a.inverses.source,input.source_inverse.pin);
  eq("all declaration count",a.complete_declarations.length,24);
  eq("all public type count",a.public_types.length,10);
  let otherBodies=0;
  for(let i=0;i<a.complete_declarations.length;i++){
    const r=a.complete_declarations[i],old=o.complete_declarations[i];
    eq("declaration name "+i,r.name,old.name);
    eq("declaration source slice "+r.name,s.slice(r.start_utf16,r.end_utf16),r.exact_text);
    eq("declaration hash "+r.name,H.textPin(r.exact_text),r.identity);
    eq("header source slice "+r.name,s.slice(r.start_utf16,r.start_utf16+r.header.length),r.header);
    eq("header hash "+r.name,H.textPin(r.header),r.header_identity);
    eq("header unchanged "+r.name,r.header,old.header);
    eq("line start "+r.name,lineAt(s,r.start_utf16),r.line_start);
    eq("line end "+r.name,lineAt(s,r.end_utf16),r.line_end);
    eq("prior declaration identity "+r.name,r.prior_identity,old.identity);
    eq("unchanged declaration flag "+r.name,r.unchanged,r.exact_text===old.exact_text);
    if(r.name!=="pairedScan_runs"){eq("complete other body "+r.name,r.exact_text,old.exact_text);otherBodies++;}
  }
  eq("unchanged other body count",otherBodies,23);
  for(let i=0;i<a.public_types.length;i++){
    const r=a.public_types[i],old=o.public_types[i];
    const decl=a.complete_declarations.find(z=>a.subject.namespace+"."+z.name===r.name);
    ck("public declaration exists "+i,!!decl);
    if(!decl)continue;
    eq("public type semantics unchanged "+i,omit(r,["declaration_identity","source_lines","source_header_utf16"]),omit(old,["declaration_identity","source_lines","source_header_utf16"]));
    eq("public full header "+i,r.header,decl.header);
    eq("public declaration hash "+i,r.declaration_identity,decl.identity);
    eq("public line interval "+i,r.source_lines,{start:decl.line_start,end:decl.line_end});
    eq("public header interval "+i,s.slice(r.source_header_utf16.start,r.source_header_utf16.end),r.header);
  }
  eq("provider rows literal",c.providers,oc.providers);
  eq("provider count",c.providers.length,15);
  eq("provider topological order literal",c.topological_order,oc.topological_order);
  eq("provider import edges literal",c.edges,oc.edges);
  eq("provider verification scopes literal",c.prior_descriptor,oc.prior_descriptor);
  eq("provider original authority literal",c.guard23_adoption,oc.guard23_adoption);
  eq("provider byte/count totals literal",c.counts,oc.counts);
  eq("fresh closure subject",c.subject.source,input.source.pin);
  eq("fresh closure driver",c.subject.driver,input.driver.pin);
  ck("fresh closure remains uncompiled",c.subject.status.includes("UNCOMPILED"));
  eq("original24 receipt literal",auth.original24_receipt,parse("receipt"));
  eq("original24 rejected",auth.original24_source_status,"REJECTED");
  eq("original24 no object credit",auth.adoptable_object,false);
  eq("current authority source",auth.current_source,input.source.pin);
  eq("current authority driver",auth.current_driver,input.driver.pin);
  eq("current authority status",auth.current_status,"FRESH_UNCOMPILED_SOURCE_SAME_UNINVOKED_DRIVER");
  eq("unchanged source audit commands",a.subject.source_ordered_audits,o.subject.source_ordered_audits);
  const driverAudits=d.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice(14));
  eq("unchanged driver ordered audits",driverAudits,a.subject.expected_ordered_audits);
  eq("type module count",t.modules.length,7);
  eq("type row count",t.rows.length,88);
  eq("total public type count",t.counts.public_types,88);
  eq("total ordered audit count",t.counts.ordered_audits,37);
  eq("source byte delta",t.counts.source_bytes-ot.counts.source_bytes,input.source.pin.bytes-input.old_source.pin.bytes);
  eq("driver byte total literal",t.counts.driver_bytes,ot.counts.driver_bytes);
  for(let i=1;i<t.modules.length;i++)eq("other module literal "+i,t.modules[i],ot.modules[i]);
  eq("first module source",t.modules[0].source,input.source.pin);
  eq("first module driver",t.modules[0].driver,input.driver.pin);
  eq("first module API",t.modules[0].api,input.api.pin);
  eq("first module type API",t.modules[0].type_api,input.api.pin);
  eq("first module metadata except rebind literal",omit(t.modules[0],["source","api","type_api"]),omit(ot.modules[0],["source","api","type_api"]));
  let currentRows=0,otherRows=0;
  for(let i=0;i<t.rows.length;i++){
    const r=t.rows[i],old=ot.rows[i];
    if(r.source_index!==0){eq("dependent type row literal "+i,r,old);otherRows++;continue;}
    currentRows++;
    eq("current row source "+i,r.source,input.source.pin);
    eq("current row driver "+i,r.driver,input.driver.pin);
    eq("current row API "+i,r.api,input.api.pin);
    eq("current row type API "+i,r.type_api,input.api.pin);
    const dec=at(a,r.source_declaration_path),pub=at(a,r.type_contract_path);
    eq("current row declaration "+i,r.complete_source_declaration,dec[r.source_declaration_text_key]);
    eq("current row declaration name "+i,r.source_declaration_name,dec[r.source_declaration_name_key]);
    eq("current row header "+i,r.complete_source_header,pub[r.type_header_key]);
    eq("current row full type "+i,r.complete_source_type,pub.full_type);
    eq("current row qualified name "+i,r.qualified_name,pub.name);
    eq("current row header span "+i,s.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
    eq("current row header identity "+i,H.textPin(r.complete_source_header),r.source_header_identity);
    eq("current row imported driver slice "+i,d.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
    eq("current row example identity "+i,H.textPin(r.complete_imported_example),r.imported_example_identity);
    eq("current row public type retained "+i,r.complete_source_type,old.complete_source_type);
    eq("current row driver example retained "+i,r.complete_imported_example,old.complete_imported_example);
  }
  eq("current type rows",currentRows,10);
  eq("other literal type rows",otherRows,78);
  function apply(value,operations,forward){
    let obj=JSON.parse(JSON.stringify(value));
    const ops=forward?operations:operations.slice().reverse();
    for(let i=0;i<ops.length;i++){
      const op=ops[i],parent=at(obj,op.path.slice(0,-1)),key=op.path.at(-1);
      const from=forward?op.before:op.after,to=forward?op.after:op.before;
      eq("type inverse "+(forward?"forward":"reverse")+" path "+JSON.stringify(op.path),parent[key],from);
      parent[key]=JSON.parse(JSON.stringify(to));
    }
    return obj;
  }
  eq("type inverse before pin",ti.before,input.old_types.pin);
  eq("type inverse after pin",ti.after,input.types.pin);
  eq("whole forward types bytes",JSON.stringify(apply(ot,ti.operations,true),null,2)+"\n",input.types.raw);
  eq("whole reverse types bytes",JSON.stringify(apply(t,ti.operations,false),null,2)+"\n",input.old_types.raw);
  for(const [k,ref] of [["source","source"],["driver","driver"],["api","api"],["api_inverse","api_inverse"],["types","types"],["types_inverse","types_inverse"],["closure","closure"],["target","target"],["current_authority","authority"],["historical_api","old_api"],["historical_types","old_types"]])eq("metadata index "+k,ix[k],input[ref].pin);
  const map=parse("map");
  eq("author delivery file count",map.files.length,input.delivery.length);
  for(const row of map.files){
    const seen=input.delivery.find(z=>z.path===row.path);
    ck("delivery path present "+row.path,!!seen);
    if(seen)eq("delivery exact identity "+row.path,pin(row),seen.pin);
  }
  const failures=checks.filter(x=>!x.pass);
  return {schema:"P196_GUARD25_RUNPAIRING_METADATA_DISTINCT_CHECKS_V1",scope:"Static metadata, full-type, inverse and delivery checks; source body review reused without execution.",comparisons:checks.length,findings:failures.length,checks,failures};
}