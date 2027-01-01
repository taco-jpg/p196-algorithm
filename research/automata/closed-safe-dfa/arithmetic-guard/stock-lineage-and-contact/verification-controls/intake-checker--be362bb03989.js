function checkGuard30Intake(d,H){
 const checks=[];const ck=(label,ok)=>checks.push({label,ok:!!ok}),eq=(label,a,b)=>ck(label,H.equal(a,b));
 const p3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const at=(o,path)=>path.reduce((x,k)=>x[k],o);
 const m=d.manifest,s=d.selection,a=d.authority,b=d.bundle,t=d.types,g=d.graph,o=d.owner;
 for(const k of Object.keys(m))if(Object.hasOwn(s,k)&&k!=="schema")eq("manifest/selection "+k,m[k],s[k]);
 for(const k of Object.keys(a))if(Object.hasOwn(m,k)&&k!=="schema")eq("authority/manifest "+k,a[k],m[k]);
 eq("manifest selection pin",m.selection,d.pins.selection);eq("authority manifest pin",a.manifest,d.pins.manifest);
 for(const [key,pinName]of [["source_bundle","bundle"],["public_types","types"],["current_dependency_bindings","graph"],["current_owner_qualification","owner"],["current_consumption_context","context"]])eq("exact current "+key,m[key],d.pins[pinName]);
 eq("selected count",m.build_order.length,14);eq("bundle count",b.rows.length,14);eq("public count",t.rows.length,82);
 eq("fourteen module binding count",t.modules.length,14);
 eq("source byte total",b.rows.reduce((n,r)=>n+H.textPin(r.full_source).bytes,0),200404);
 eq("driver byte total",b.rows.reduce((n,r)=>n+H.textPin(r.full_driver).bytes,0),72788);
 eq("public type count total",m.build_order.reduce((n,r)=>n+r.public_type_count,0),82);
 eq("source audit count total",m.build_order.reduce((n,r)=>n+r.audits.length,0),65);
 eq("thirteen unchanged whole source/driver bundle rows",b.rows.slice(1),d.parentBundle.rows.slice(1));
 eq("thirteen unchanged whole selection rows",m.build_order.slice(1),d.parentManifest.build_order.slice(1));
 eq("thirteen unchanged type module rows",t.modules.slice(1),d.parentTypes.modules.slice(1));
 eq("seventy-three unchanged complete type rows",t.rows.filter(r=>r.source_index!==0),d.parentTypes.rows.filter(r=>r.source_index!==0));
 eq("unchanged prior47 graph rows",g.providers,d.parentGraph.providers);
 eq("unchanged prior47 owner rows",o.current_owners.slice(0,47),d.parentOwner.current_owners.slice(0,47));
 eq("unchanged official runtime",m.runtime,d.parentManifest.runtime);eq("unchanged limits",m.limits,d.parentManifest.limits);
 for(const k of ["prior_descriptor","saved_carrier_catalog","restoration_helper","guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention","guard26_consumption_snapshot","adopted_guard26_helper","adopted_guard26_descriptor","adopted_guard26_retention","guard27_consumption_snapshot","adopted_guard27_helper","adopted_guard27_descriptor","adopted_guard27_retention","guard28_consumption_snapshot","adopted_guard28_helper","adopted_guard28_descriptor","adopted_guard28_retention","saved_affine_helper","saved_affine_descriptor","saved_affine_retention","saved_affine_snapshot"])eq("literal inherited copy/scope field "+k,m[k],d.parentManifest[k]);
 eq("latest actual29 snapshot",m.guard29_consumption_snapshot,d.actual29Snapshot);
 eq("941 unique exclusions",new Set(d.context.excluded_source_ids).size,941);
 ck("all14 fresh identities excluded from historical entry set",m.build_order.every(x=>!d.context.excluded_source_ids.includes(x.source.git_blob)));
 const seen=new Set(["Init","Init.Data.Nat.Basic","Init.Data.Int.Basic"]);
 for(const row of g.providers){ck("unique copied module "+row.module,!seen.has(row.module));seen.add(row.module);}
 const imports=raw=>[...raw.matchAll(/^import[ \t]+([^\r\n]+)/gm)].flatMap(x=>x[1].trim().split(/[ \t]+/));
 const audits=raw=>raw.split("\n").filter(x=>x.startsWith("#print axioms ")).map(x=>x.slice("#print axioms ".length));
 for(let i=0;i<14;i++){
  const target=m.build_order[i],bundle=b.rows[i],mod=t.modules[i];
  eq("order "+i,[target.index,target.new_subject_index,bundle.index,mod.source_index],[i,i,i,i]);
  eq("module "+i,[target.module,bundle.module,mod.module],[target.module,target.module,target.module]);
  eq("whole source hash "+i,H.textPin(bundle.full_source),p3(target.source));
  eq("whole driver hash "+i,H.textPin(bundle.full_driver),p3(target.public_type_audit.source));
  eq("bundle source pin "+i,bundle.source,target.source);eq("bundle complete driver record "+i,bundle.driver,target.public_type_audit);
  eq("type module source "+i,mod.source,target.source);eq("type module driver "+i,mod.driver,target.public_type_audit.source);
  eq("current source imports "+i,imports(bundle.full_source),target.imports);
  eq("current source audit labels "+i,audits(bundle.full_source),target.literal_ordered_audits);
  eq("current driver audit labels "+i,audits(bundle.full_driver),target.public_type_audit.literal_ordered_audits);
  eq("qualified audit list "+i,mod.ordered_qualified_audits,target.audits);
  ck("source label namespace binding "+i,audits(bundle.full_source).every((x,j)=>x===target.audits[j]||x===target.audits[j].replace(target.audit_namespace+".","")));
  ck("driver label namespace binding "+i,audits(bundle.full_driver).every((x,j)=>x===target.audits[j]||x===target.audits[j].replace(target.audit_namespace+".","")));
  ck("topological selected imports "+i,target.imports.every(x=>seen.has(x)||x==="Init"));seen.add(target.module);
  eq("graph exact current selected row "+i,g.selected[i],{index:i,module:target.module,source:target.source,imports:target.imports});
  const own=o.current_owners[47+i];eq("owner selected identity "+i,[own.module,own.source,own.imports],[target.module,target.source,target.imports]);eq("owner still pending "+i,[own.status,own.object,own.new_native_credit],["SELECTED_SOURCE_ONLY_UNCOMPILED",null,0]);
  const rows=t.rows.filter(r=>r.source_index===i);eq("module public row count "+i,rows.length,target.public_type_count);
  for(const r of rows){const label=i+":"+r.type_index;
   eq("type current source "+label,r.source,target.source);eq("type current driver "+label,r.driver,target.public_type_audit.source);
   eq("whole exact source header span "+label,bundle.full_source.slice(r.source_header_start_utf16,r.source_header_end_utf16),r.complete_source_header);
   eq("whole exact imported example span "+label,bundle.full_driver.slice(r.driver_example_start_utf16,r.driver_example_end_utf16),r.complete_imported_example);
   eq("source header identity "+label,H.textPin(r.complete_source_header),r.source_header_identity);
   eq("imported example identity "+label,H.textPin(r.complete_imported_example),r.imported_example_identity);
  }
 }
 const current=m.build_order[0],api=d.repairApi,peer=d.repairPeer;
 eq("current source repair API",current.author_api,d.pins.repairApi);eq("current source repair peer",current.independent_peer,d.pins.repairPeer);
 eq("API bound source",at(api,current.source_authority_binding.api_source_path),current.source);
 eq("peer bound source",at(peer,current.source_authority_binding.peer_source_path),current.source);
 eq("peer status",peer.status,current.source_authority_binding.peer_status);
 eq("source0 complete source bytes",api.full_source_utf8,b.rows[0].full_source);
 eq("source0 complete driver bytes",api.full_driver_utf8,b.rows[0].full_driver);
 const publicRows=t.rows.filter(r=>r.source_index===0);eq("source0 complete type count",publicRows.length,9);
 for(let j=0;j<publicRows.length;j++){
  const r=publicRows[j],ar=api.public_types[j],decl=at(api,r.source_declaration_path);
  for(const k of ["qualified_name","source","driver","complete_source_declaration","complete_source_header","complete_source_type","source_header_identity","source_header_start_utf16","source_header_end_utf16","complete_imported_example","imported_example_identity","driver_example_start_utf16","driver_example_end_utf16"])eq("new API exact public field "+j+":"+k,r[k],ar[k]);
  eq("current complete declaration "+j,decl[r.source_declaration_text_key],r.complete_source_declaration);
  eq("current declaration name "+j,decl[r.source_declaration_name_key],r.source_declaration_name);
  eq("current declaration header "+j,decl.full_header,r.complete_source_header);
  eq("current complete type modulo whitespace "+j,decl.full_type.replace(/\s+/g," ").trim(),r.complete_source_type.replace(/\s+/g," ").trim());
  eq("current source0 API identity "+j,r.api,d.pins.repairApi);
 }
 eq("same47 copy scope",m.counts.restored_qualified_objects,47);
 eq("zero archive acquisitions",m.counts.new_external_archive_acquisitions,0);
 eq("zero old source/type replay",m.counts.old_source_or_type_replays,0);
 eq("zero new external full-type credit",m.counts.external_new_full_public_type_credit,0);
 eq("same47 object bytes",m.counts.restored_object_bytes,34252224);
 eq("same47 payload bytes",m.counts.saved_git_payload_bytes,24952601);
 return {schema:"P196_GUARD30_INDEPENDENT_INTAKE_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.ok),execution:{source:0,driver:0,provider:0,python:0,endpoint:0}};
}
