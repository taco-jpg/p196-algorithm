function checkIsolation(input){
  const H=new Function(input.engine)();
  const {U}=new Function(input.parser+"return {U};")();
  const all=[...input.parent.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
  const ds=Object.fromEntries(all.map(n=>[n,U.decl(input.parent,n)]));
  const needed=new Set([input.endpoint]); let changed=true;
  while(changed){changed=false;for(const n of [...needed])for(const d of all)if(!needed.has(d)&&new RegExp("\\b"+d+"\\b").test(ds[n])){needed.add(d);changed=true;}}
  const order=all.filter(n=>needed.has(n)), records=[];
  for(const n of order){const p=ds[n].trim(),q=U.decl(input.source,n).trim();if(p!==q)throw Error("declaration changed: "+n);records.push({name:n,trimmed_declaration:H.textPin(q),copied_exact:true});}
  const omitted=all.filter(n=>!needed.has(n));
  for(const n of omitted)if(new RegExp("\\b"+n+"\\b").test(input.source))throw Error("omitted declaration still referenced: "+n);
  const p=U.signature(input.parent,input.endpoint),q=U.signature(input.source,input.endpoint);
  if(p.header!==q.header||JSON.stringify(q.names)!==JSON.stringify(["f","L","hf","hL","hp","hFBack6"]))throw Error("full6 header changed");
  const call="@"+input.module+"."+input.endpoint+" "+q.names.join(" ");
  if(!input.audit.includes(call))throw Error("complete audit application missing");
  const imports=[...input.source.matchAll(/^import ([^\n]+)/gm)].map(m=>m[1]);
  if(JSON.stringify(imports)!==JSON.stringify(["P196.Direct196Nongrowth.GroupThreeUNineFuture","P196.Direct196Nongrowth.GroupThreeShortCarryBridge"]))throw Error("import scope");
  const got=[...input.source.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z0-9_']+)/gm)].map(m=>m[1]);
  if(JSON.stringify(got)!==JSON.stringify(order))throw Error("unexpected declaration inventory");
  return {schema:"p196-literal-full6-isolation-review-v1",status:"SOURCE_ONLY_UNCOMPILED",parent:H.textPin(input.parent),source:H.textPin(input.source),audit:H.textPin(input.audit),endpoint:input.module+"."+input.endpoint,arguments:q.names,retained_declarations:records,omitted_declarations:omitted,full_header_unchanged:true,complete_imported_application:true,recursive_local_dependency_closure_complete:true,imports,claim_changes:0,native_commands:0,provider_requests:0};
}