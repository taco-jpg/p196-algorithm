function checkGuard23(x,H){
 const checks=[],eq=(name,a,b)=>checks.push({name,pass:H.equal(a,b)}),ok=(name,p)=>checks.push({name,pass:!!p});
 const pin3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const at=(o,p)=>p.reduce((v,k)=>v[k],o);
 const fn=(s,n)=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)];const i=a.findIndex(v=>v[1]===n);if(i<0)throw Error(n);return s.slice(a[i].index,a[i+1]?.index??s.length)};
 const inv=(name,q)=>{let s=q.operations[0]?.start_utf16===0&&q.operations.length===1?q.operations[0].before:q.complete_old_text;
  const old=s;for(const e of q.operations){eq(name+" forward "+e.start_utf16,s.slice(e.start_utf16,e.start_utf16+e.before.length),e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length)}
  eq(name+" final pin",H.textPin(s),q.after);for(const e of [...q.operations].reverse()){eq(name+" reverse "+e.start_utf16,s.slice(e.start_utf16,e.start_utf16+e.after.length),e.after);s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length)}eq(name+" exact original",s,old);eq(name+" before pin",H.textPin(s),q.before)};
 inv("controller",x.controllerInverse);inv("workflow",x.workflowInverse);inv("copy1",x.copy1Inverse);inv("saved37",x.restoreInverse);
 for(const n of ["require","sha","blobsha","check","save","strings","SafeRedirect","transport_event","request","download","imports_of","install_runtime","audits","emit_cloud_files","api_json","get_blob","content_at","select_path","invoke_original_guard","import_type_audit","install_fresh_object"])
   eq("literal parent function "+n,fn(x.oldController,n),fn(x.controller,n));
 const segment=s=>s.slice(s.indexOf("    results=[];uninvoked=[];type_results=[]\n"),s.indexOf("    dependency_calls="));
 eq("source/type loop only current origin",segment(x.oldMain).replaceAll("ORIGINAL_GUARD22_SOURCE_BUILD","ORIGINAL_GUARD23_SOURCE_BUILD"),segment(x.main));
 eq("failure tail literal",x.oldMain.slice(x.oldMain.indexOf('if __name__=="__main__":')),x.main.slice(x.main.indexOf('if __name__=="__main__":')));
 for(const n of x.copyPreserved)eq("copy unchanged function "+n,fn(x.oldCopy,n),fn(x.copy1,n));
 eq("old V1 compile metadata reader literal",fn(x.originalNormalizeController,"original_compile_payload"),fn(x.copy1,"original_compile_payload"));
 eq("donor transport literal",fn(x.oldCopy,"download_exact_donor"),fn(x.copy1,"download_exact_donor"));
 const m=x.manifest,a=x.authority,s=x.selection,t=m.build_order;
 eq("manifest selection whole",Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
 ok("disabled authority",a.execution_authorized===false&&a.status==="DISABLED_AWAITING_ROOT_FREEZE");
 ok("disabled controller",x.controller.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"'));
 eq("source ids exact",t.map(z=>z.source.git_blob),a.source_ids);
 eq("source bytes",t.reduce((n,r)=>n+r.source.bytes,0),97193);eq("types",t.map(z=>z.public_type_count),[10,8,24,18,9,6,13]);eq("audits",t.map(z=>z.audits.length),[6,3,4,4,4,5,11]);
 eq("driver bytes",t.reduce((n,r)=>n+r.public_type_audit.source.bytes,0),32596);
 const seen=new Set(["Std","Lean"]);
 for(const r of x.catalog.rows){const p=x.prior.saved_git_providers.find(y=>y.module===r.module);ok("unique prior "+r.module,!seen.has(r.module)&&r.imports.every(n=>seen.has(n)));seen.add(r.module);
  for(const k of ["source","object","imports"])eq("prior "+r.module+" "+k,p[k],r[k]);
  const src=x.priorSources.find(y=>y.module===r.module);eq("prior source hash "+r.module,H.textPin(src.raw),r.source);eq("prior whole imports "+r.module,[...src.raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(v=>v[1]),r.imports);
  const q=at(p.qualification.authority==="guard22_cache"?x.cache:x.adoption,p.qualification.path);eq("original source locator "+r.module,pin3(q.source),r.source);eq("original object locator "+r.module,pin3(q.object),r.object);
  eq("original kind "+r.module,q.kind??"ORIGINAL_GUARD22_SOURCE_AND_TYPES_PASS",r.kind);eq("payload "+r.module,r.payload,p.carrier.payload);
  ok("bounded raw route "+r.module,r.route==="BOUNDED_ZLIB_GIT"?r.module==="P196.Foundations.LychrelDigitSums":H.equal(r.payload,r.object));
 }
 const norm=x.copyDescriptor.provider;ok("Normalize exact prior import",norm.imports.every(n=>seen.has(n)));seen.add(norm.module);
 eq("saved count",x.catalog.rows.length,37);eq("saved payload bytes",x.catalog.rows.reduce((n,r)=>n+r.payload.bytes,0),19888945);eq("total object bytes",x.catalog.rows.reduce((n,r)=>n+r.object.bytes,0)+norm.object.bytes,29677440);
 eq("external scopes",x.catalog.rows.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length+1,25);
 eq("one artifact allowlist",x.copyDescriptor.allowed_artifacts,[18327163488]);eq("exact five member names",x.copyDescriptor.expected_member_paths,x.format.derived_member_paths);
 eq("official runtime",x.copyDescriptor.official_runtime,m.runtime);
 for(let i=0;i<t.length;i++){const z=t[i],b=x.bundle.rows[i],api=x.apis[i],sp=x.sourcePeers[i],tp=x.typeApis[i],dp=x.driverPeers[i];
  eq("whole source "+i,H.textPin(b.full_source),z.source);eq("whole driver "+i,H.textPin(b.full_driver),z.public_type_audit.source);
  eq("source API "+i,pin3(at(api,z.source_authority_binding.api_source_path)),z.source);eq("source peer "+i,pin3(at(sp,z.source_authority_binding.peer_source_path)),z.source);eq("source peer status "+i,sp.status,z.source_authority_binding.peer_status);
  eq("driver API "+i,pin3(at(tp,z.driver_authority.api_driver_path)),z.public_type_audit.source);eq("driver peer "+i,pin3(at(dp,z.driver_authority.peer_driver_path)),z.public_type_audit.source);eq("driver peer status "+i,dp.status,z.driver_authority.peer_status);
  eq("whole source imports "+i,[...b.full_source.matchAll(/^import\s+(\S+)\s*$/gm)].map(v=>v[1]),z.imports);
  ok("source topological "+i,!seen.has(z.module)&&z.imports.every(n=>seen.has(n)));seen.add(z.module);
  eq("source audit labels "+i,[...b.full_source.matchAll(/^#print axioms (.+)$/gm)].map(v=>v[1]),z.literal_ordered_audits);
  eq("driver audit labels "+i,[...b.full_driver.matchAll(/^#print axioms (.+)$/gm)].map(v=>v[1]),z.public_type_audit.literal_ordered_audits);
  ok("no source bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(b.full_source+b.full_driver));
  const ds=at(api,z.type_authority.declarations_path).filter(d=>z.type_authority.public_predicate==="NOT_PRIVATE"?!d.private:d.visibility==="public"),cs=x.types.rows.filter(r=>r.source_index===i);
  eq("complete public count "+i,ds.length,z.public_type_count);eq("complete driver count "+i,cs.length,z.public_type_count);
  for(let j=0;j<cs.length;j++){const c=cs[j],d=ds[j],q=at(tp,c.type_contract_path);
   eq("complete declaration "+i+"/"+j,at(api,c.source_declaration_path),d);eq("whole declaration bytes "+i+"/"+j,d[c.source_declaration_text_key],c.complete_source_declaration);
   eq("full header "+i+"/"+j,q[c.type_header_key],c.complete_source_header);eq("full type "+i+"/"+j,q.full_type,c.complete_source_type);eq("qualified type name "+i+"/"+j,q.qualified_name??q.name,c.qualified_name);
   eq("source span "+i+"/"+j,b.full_source.slice(c.source_header_start_utf16,c.source_header_end_utf16),c.complete_source_header);eq("driver span "+i+"/"+j,b.full_driver.slice(c.driver_example_start_utf16,c.driver_example_end_utf16),c.complete_imported_example);
   eq("header digest "+i+"/"+j,H.textPin(c.complete_source_header),c.source_header_identity);eq("example digest "+i+"/"+j,H.textPin(c.complete_imported_example),c.imported_example_identity);
  }
 }
 eq("project cone count",seen.size-2,45);
 eq("nonreentry old count",x.previous.count,925);eq("nonreentry new count",x.consumed.count,930);
 eq("nonreentry exact append",x.consumed.excluded_source_ids,[...x.previous.excluded_source_ids,...x.adoption.consumed.map(r=>r.source.git_blob)]);
 ok("no new source repeats",t.every(r=>!x.consumed.excluded_source_ids.includes(r.source.git_blob)));
 eq("old original22 rows",x.batch.restored_original_cache,x.cache.restored_rows);
 for(let i=0;i<5;i++){const q=x.batch.results[i],r=x.consumed.entered_guard22[i];eq("actual22 source "+i,q.source,r.source);eq("actual22 status "+i,q.status,"PASS");eq("actual22 consumed "+i,x.markers[2*i].target.source,r.source);eq("actual22 started "+i,x.markers[2*i+1].source,r.source);ok("actual22 original type PASS "+i,q.usable_fresh_object&&q.original.status==="PASS"&&q.imported_type_audit.status==="PASS");}
 ok("source entry follows successful COPY1",x.main.indexOf("restore_run_normalize(")<x.main.indexOf("install_runtime(")&&x.main.indexOf("install_runtime(")<x.main.indexOf("invoke_original_guard("));
 ok("copy1 result emitted before source",x.controller.includes('emit_cloud_files(OUT/component["evidence_directory"])'));
 ok("Normalize object and two archives fully emitted",x.finalizer.includes('len(first_copy["retained_archives"])==2')&&x.finalizer.includes('new_normalize_object_or_archive_payloads_omitted":0'));
 ok("prior-only omission",x.restore.includes('require(len(PRIOR_CARRIER_ALLOWLIST)==37'));
 eq("inert stage",x.template.stage_commit,null);
 return {schema:"P196_GUARD23_AUTHOR_STATIC_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS_STATIC_ONLY_NOT_EXECUTED":"FINDINGS",counts:{comparisons:checks.length,findings:checks.filter(c=>!c.pass).length},checks,scope:"Text, identity, receipt/schema and complete type bindings only. No controller/helper/Lean/archive execution.",python_ast_check:"Unavailable: no execution environment selected; no syntax-only Python process was dispatched."};
}