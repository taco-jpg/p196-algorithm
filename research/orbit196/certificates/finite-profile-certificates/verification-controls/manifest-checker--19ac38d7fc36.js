function reviewCompactFinite196Manifest(x,H){
  const checks=[];const c=(name,ok,detail)=>checks.push({name,pass:!!ok,...(ok?{}:{detail})});
  const eq=(name,a,b)=>c(name,H.equal(a,b),{actual:a,expected:b});
  const pin=(name,doc,p)=>eq(name,H.textPin(doc.raw),p);
  const at=(o,path)=>path.reduce((v,k)=>v?.[k],o);
  const imports=s=>[...s.matchAll(/^import[ \t]+([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const audits=s=>[...s.matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z0-9_.']+)[ \t]*$/gm)].map(m=>m[1]);
  const m=x.manifest.data,p=x.pool.data.providers,old=x.context.data,rows=m.build_order;
  pin("manifest immutable bytes",x.manifest,x.manifest.pin);
  pin("ACTUAL77 immutable bytes",x.pool,m.baseline.actual77);
  pin("original37 adoption immutable bytes",x.adoption,m.baseline.adoption);
  pin("current980 immutable bytes",x.context,m.baseline.current980);
  pin("original37 full-byte readback immutable bytes",x.readback,m.baseline.binary_readback);
  pin("original38 terminal metadata immutable bytes",x.run38,m.current_consumption.original38_run);
  pin("original38 manifest immutable bytes",x.manifest38,m.current_consumption.original38_manifest);
  eq("exact prior provider count",p.length,77);
  eq("exact prior total object bytes",p.reduce((n,r)=>n+r.object.bytes,0),47937200);
  c("unique prior modules",new Set(p.map(r=>r.module)).size===p.length);
  c("readback has no omissions",x.readback.data.omissions.length===0);
  eq("original37 accepted source count",x.adoption.data.source_and_type_admissions.length,18);
  eq("original37 complete observer comparisons",x.adoption.data.comparisons,4294);
  eq("original38 exact terminal identity",[x.run38.data.id,x.run38.data.head_sha,x.run38.data.status,x.run38.data.conclusion],[53116047297,m.current_consumption.original38_activation,"completed","success"]);
  const entered38=x.manifest38.data.build_order.map(r=>r.source.git_blob);
  eq("ten38 exclusion identities from executed manifest",m.current_consumption.original38_source_ids,entered38);
  eq("immutable980 baseline count",old.excluded_source_ids.length,980);
  const union=[...new Set([...old.excluded_source_ids,...entered38])].sort();
  eq("990 exact exclusion set, deterministic sorted manifest",m.current_consumption.excluded_source_ids,union);
  eq("990 exclusion count",union.length,990);
  c("six fresh source identities are unique",new Set(rows.map(r=>r.source.git_blob)).size===6);
  const byModule=new Map(p.map(r=>[r.module,r]));
  const targets=new Map(rows.map(r=>[r.module,r]));
  const readPins=new Map(x.readback.data.checks.map(r=>[r.pin.git_blob,r]));
  for(const [i,r] of p.entries()){
    c("prior full source pin "+i,!!r.source?.git_blob&&Number.isInteger(r.source.bytes)&&!!r.source.sha256);
    c("prior full object pin "+i,!!r.object?.git_blob&&Number.isInteger(r.object.bytes)&&!!r.object.sha256);
    const carrier=r.retained_carrier?.payload;
    const saved=readPins.get(r.object.git_blob)||readPins.get(carrier?.git_blob);
    c("prior object or exact qualified carrier whole-byte authority "+i,!!saved&&saved.whole_bytes_read===true);
    if(saved)eq("prior object or carrier identity "+i,saved.pin,saved.pin.git_blob===r.object.git_blob?r.object:carrier);
    if(saved&&saved.pin.git_blob!==r.object.git_blob)c("single bounded carrier qualification "+i,i===3&&r.retained_carrier.route==="BOUNDED_ZLIB_GIT"&&H.equal(r.retained_carrier.object,r.object));
    for(const dep of r.imports||[])c("prior import closure "+i+" "+dep,!dep.startsWith("P196.")||byModule.has(dep));
  }
  const maxObject=Math.max(...p.map(r=>r.object.bytes));
  eq("largest copied object bytes",maxObject,13922984);
  c("64MiB bounds base64 envelope for largest object",4*Math.ceil(maxObject/3)+1024*1024<64*1024*1024);
  const seen=new Set(byModule.keys());
  let sourceBytes=0,driverBytes=0,typeCount=0,auditCount=0;
  for(const [i,t] of rows.entries()){
    const a=x.apis[i].data,r=x.peers[i].data,cl=x.closures[i].data;
    pin("API immutable bytes "+i,x.apis[i],t.api);
    pin("peer immutable bytes "+i,x.peers[i],t.peer);
    const cp=a.complete_source_closure.document||a.complete_source_closure.reference;
    pin("closure immutable bytes "+i,x.closures[i],cp);
    eq("sequential target index "+i,t.index,i);
    eq("API source binding "+i,a.subject.source,t.source);
    eq("API driver binding "+i,a.subject.driver,t.public_type_audit.source);
    eq("API module "+i,a.subject.module,t.module);
    eq("peer source binding "+i,r.subject.source,t.source);
    eq("peer driver binding "+i,r.subject.driver,t.public_type_audit.source);
    eq("peer full API binding "+i,r.subject.API,t.api);
    eq("closed peer disposition "+i,r.status,t.peer_status);
    const src=a.whole_source_utf8,drv=at(a,t.api_driver_text_path);
    c("whole source text exists "+i,typeof src==="string");
    c("whole driver text exists "+i,typeof drv==="string");
    if(typeof src!=="string"||typeof drv!=="string")continue;
    eq("full source pin "+i,H.textPin(src),t.source);
    eq("full driver pin "+i,H.textPin(drv),t.public_type_audit.source);
    eq("source import list "+i,imports(src),t.imports);
    for(const dep of t.imports)c("fresh dependency order "+i+" "+dep,!dep.startsWith("P196.")||seen.has(dep));
    eq("driver imports only own source "+i,imports(drv),[t.module]);
    c("source exact enclosing namespace "+i,src.includes("\nnamespace "+t.namespace+"\n")&&src.trimEnd().endsWith("end "+t.namespace));
    eq("source exact ordered audit names "+i,audits(src).map(name=>name.includes(".")?name:t.namespace+"."+name),t.audits);
    eq("driver exact ordered audit names "+i,audits(drv),t.audits);
    eq("API exact ordered audit names "+i,a.ordered_audits,t.audits);
    eq("target/driver exact audit names "+i,t.public_type_audit.audits,t.audits);
    eq("manifest duplicate driver descriptor "+i,m.public_type_audits_by_module[t.module],t.public_type_audit);
    eq("module source path "+i,t.relative_source,t.module.replaceAll(".","/")+".lean");
    eq("module driver path "+i,t.public_type_audit.relative_source,t.public_type_audit.module.replaceAll(".","/")+".lean");
    c("fresh source absent from consumed set "+i,!union.includes(t.source.git_blob));
    c("fresh source not already an admitted provider "+i,!byModule.has(t.module));
    const decls=a.own_declarations;
    c("exact visibility enum "+i,decls.every(d=>["public","private"].includes(d.visibility)));
    eq("full public declaration/type order "+i,decls.filter(d=>d.visibility==="public").map(d=>d.qualified_name),a.public_types.map(d=>d.qualified_name));
    eq("exact public type count "+i,a.public_types.length,t.public_type_audit.public_type_count);
    eq("driver example count "+i,[...drv.matchAll(/^example\b/gm)].length,a.public_types.length);
    for(const [j,y] of a.public_types.entries()){
      eq("type source identity "+i+"/"+j,y.source,t.source);
      eq("type driver identity "+i+"/"+j,y.driver,t.public_type_audit.source);
      const example=y.complete_imported_example||y.imported_example||y.full_imported_example||y.full_example;
      const begin=y.driver_start_utf16??y.driver_example_start_utf16,end=y.driver_end_utf16??y.driver_example_end_utf16;
      eq("complete example span "+i+"/"+j,drv.slice(begin,end),example);
      eq("complete example identity "+i+"/"+j,H.textPin(example),y.imported_example_identity||y.example_identity);
      const header=y.complete_source_header||y.full_header||y.complete_header;
      const start=y.source_header_start_utf16??y.source_start_utf16;
      eq("complete source header "+i+"/"+j,src.slice(start,start+header.length),header);
      if(y.header_identity)eq("complete header identity "+i+"/"+j,H.textPin(header),y.header_identity);
      c("complete expected public type "+i+"/"+j,typeof (y.complete_source_type||y.full_type||y.complete_type)==="string");
    }
    const cr=cl.modules||cl.rows,order=cl.topological_order||cl.module_order;
    eq("closure row order "+i,cr.map(r=>r.module),order);
    c("closure includes own module "+i,cr.some(r=>r.module===t.module));
    const local=new Set();
    for(const [j,z] of cr.entries()){
      const qualified=byModule.get(z.module),fresh=targets.get(z.module);
      c("closure row is qualified or selected "+i+"/"+j,!!qualified||!!fresh);
      if(qualified){eq("qualified closure source "+i+"/"+j,z.source,qualified.source);eq("qualified closure object "+i+"/"+j,z.object,qualified.object);}
      if(!qualified&&fresh){eq("fresh closure source "+i+"/"+j,z.source,fresh.source);c("fresh closure has no object "+i+"/"+j,!z.object);}
      for(const dep of z.imports||[])c("closure topological order "+i+"/"+j+" "+dep,!dep.startsWith("P196.")||local.has(dep));
      local.add(z.module);
    }
    seen.add(t.module);sourceBytes+=t.source.bytes;driverBytes+=t.public_type_audit.source.bytes;typeCount+=a.public_types.length;auditCount+=t.audits.length;
  }
  eq("six selected sources",rows.length,6);
  eq("exact complete manifest counts",m.counts,{copied_providers:77,copied_object_bytes:47937200,new_sources:6,source_bytes:sourceBytes,drivers:6,driver_bytes:driverBytes,public_types:typeCount,ordered_audits:auditCount});
  eq("source bytes",sourceBytes,50053);eq("driver bytes",driverBytes,20503);eq("full types",typeCount,17);eq("ordered audits",auditCount,16);
  eq("same official runtime version",m.runtime.version,"Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
  eq("same official runtime executable",m.runtime.executable.sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
  eq("fresh-only preservation",m.preservation,{fresh_evidence_only:true,prior_sources_and_objects_copied_not_reexecuted:true,full_native_member_bytes_immutable_git_publication:true,actions_artifact_backup:true,git_ref_mutations_by_runner:0,old_endpoint_requests:0,archive_downloads_except_official_runtime:0,automatic_native_reexecution:false});
  return {schema:"P196_FINITE196_NATIVE1_RUNTIME_MANIFEST_PEER_CHECKS_V1",comparisons:checks.length,failures:checks.filter(x=>!x.pass),checks,scope:"Read-only exact manifest/API/peer/dependency/qualification joins; no native or endpoint execution."};
}
