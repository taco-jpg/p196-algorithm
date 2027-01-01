function runGuard27AuthorChecks(x,H){
 const checks=[];const eq=H.equal;
 const test=(label,ok)=>checks.push({label,pass:!!ok});
 const same=(label,a,b)=>test(label,eq(a,b));
 const get=(v,p)=>p.reduce((a,k)=>a[k],v);
 const pin3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const parse=s=>JSON.parse(s);
 const raw=pin=>{const s=x.docs[pin.git_blob];if(typeof s!=="string")throw Error("Missing exact text "+pin.git_blob);same("text identity "+pin.git_blob,H.textPin(s),pin3(pin));return s;};
 const doc=pin=>parse(raw(pin));
 const m=x.manifest,a=x.authority,s=x.selection,g=x.graph,b=x.bundle,types=x.types,d=x.descriptor,c=x.context,ad=x.adoption,batch=x.batch,inv=x.inventory;
 same("selection projects complete manifest",Object.fromEntries(Object.entries(s).filter(([k])=>!["schema","status"].includes(k))),Object.fromEntries(Object.entries(m).filter(([k])=>!["schema","selection"].includes(k))));
 test("disabled authority",a.status==="DISABLED_AWAITING_ROOT_FREEZE"&&a.execution_authorized===false);
 same("authority manifest",a.manifest,H.textPin(x.manifestRaw));same("manifest selection",m.selection,H.textPin(x.selectionRaw));
 for(const k of Object.keys(m).filter(k=>!["schema","result_scope","build_order","public_type_audits_by_module","automatic_retry_allowed","separate_official_object_checker"].includes(k)))same("Root-shared input "+k,a[k],m[k]);
 same("selected source identities",a.source_ids,m.build_order.map(t=>t.source.git_blob));same("selected fresh identities",a.new_guard_source_ids,a.source_ids);
 same("exact seven source/type totals",{sources:m.build_order.length,source_bytes:m.build_order.reduce((z,t)=>z+t.source.bytes,0),driver_bytes:m.build_order.reduce((z,t)=>z+t.public_type_audit.source.bytes,0),types:m.build_order.reduce((z,t)=>z+t.public_type_count,0),audits:m.build_order.reduce((z,t)=>z+t.audits.length,0)},{sources:7,source_bytes:108207,driver_bytes:39235,types:91,audits:44});
 same("exact 40 provider counts",g.counts,{providers:40,native:15,external:25,saved_git_providers:40,first_carrier_providers:0,selected:7,modules:47,missing:0,cycles:0,unnecessary:0});
 test("40 exact object bytes",g.providers.reduce((z,p)=>z+p.object.bytes,0)===31143904);
 same("saved39 graph rows literal",g.providers.slice(0,39),x.parentGraph.providers);
 same("saved38 helper literal",m.restoration_helper,x.parentManifest.restoration_helper);same("saved38 descriptor literal",m.prior_descriptor,x.parentManifest.prior_descriptor);same("saved38 catalogue literal",m.saved_carrier_catalog,x.parentManifest.saved_carrier_catalog);
 for(const k of ["guard23_snapshot","guard24_consumption_snapshot","guard25_consumption_snapshot","adopted_guard25_helper","adopted_guard25_descriptor","adopted_guard25_retention"])same("historical input literal "+k,m[k],x.parentManifest[k]);
 same("original26 authority snapshot",m.guard26_consumption_snapshot,d.authorities);
 same("new descriptor retained object",m.adopted_guard26_retention,{path:d.provider.retained_path,pin:d.provider.object});
 same("new provider source/object",Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,g.providers[39][k]])),Object.fromEntries(["module","source","object","imports","kind"].map(k=>[k,d.provider[k]])));
 same("current936 context prior pin",c.prior_context,x.parentManifest.current_consumption_context);
 test("current936 counts",c.prior_count===934&&c.count===936&&c.excluded_source_ids.length===936&&new Set(c.excluded_source_ids).size===936);
 same("only actual26 additions",c.excluded_source_ids,x.previousContext.excluded_source_ids.concat(c.entered_guard26.map(r=>r.source.git_blob)));
 same("actual26 entered rows",c.entered_guard26,ad.consumed);same("actual26 uninvoked rows",c.guard26_uninvoked,ad.uninvoked);
 same("actual26 status partition",batch.results.map(r=>[r.index,r.status]),[[0,"PASS"],[1,"REJECTED"]]);
 same("actual26 uninvoked indices",batch.uninvoked.map(r=>r.index),[2,3,4,5]);
 for(const row of c.guard26_uninvoked)same("eligible prior uninvoked "+row.index,m.build_order[row.index-1].source,row.source);
 test("all seven fresh source IDs outside936",m.build_order.every(t=>!c.excluded_source_ids.includes(t.source.git_blob)));
 test("only no-replay authority",["restored_provider_compiler_invocations","prior_imported_type_audit_reexecutions","old_archive_downloads","old_original_endpoint_requests","historical_registry_or_ledger_writes","new_external_archive_acquisitions"].every(k=>a[k]===0));
 const invRows=Object.fromEntries(inv.files.map(r=>[r.path,r.pin]));
 same("actual26 batch inventory",invRows["control_evidence/BATCH_RECEIPT.json"],d.authorities.batch);same("actual26 cache inventory",invRows["control_evidence/FRESH_CACHE_MANIFEST.json"],d.authorities.cache);
 const seen=new Set(["Std","Lean"]),all=new Map();
 for(const p of g.providers){test("prior topological imports "+p.module,!seen.has(p.module)&&p.imports.every(n=>seen.has(n)));seen.add(p.module);all.set(p.module,p);}
 same("graph selected literal",g.selected,m.build_order.map(t=>Object.fromEntries(["index","module","source","imports"].map(k=>[k,t[k]]))));
 same("graph owner pin",g.current_owner_qualification,m.current_owner_qualification);
 same("current owner provider identities",x.owner.current_owners.slice(0,40).map(r=>Object.fromEntries(["module","source","object","imports","kind","transport_kind"].map(k=>[k,r[k]]))),g.providers);
 test("copied owners no new credit",x.owner.current_owners.slice(0,40).every(r=>r.status==="QUALIFIED_ORIGINAL_SCOPE_COPIED_ONLY"&&r.new_full_type_credit===0));
 test("selected owners pending",x.owner.current_owners.slice(40).every(r=>r.status==="SELECTED_SOURCE_ONLY_UNCOMPILED"&&r.object===null&&r.new_native_credit===0));
 const imports=text=>text.split("\n").filter(z=>z.startsWith("import ")).flatMap(z=>z.slice(7).trim().split(/\s+/));
 for(let i=0;i<m.build_order.length;i++){
  const t=m.build_order[i],row=b.rows[i],driver=t.public_type_audit,source=row.full_source,dt=row.full_driver;
  same("source whole identity "+i,H.textPin(source),t.source);same("driver whole identity "+i,H.textPin(dt),driver.source);
  same("bundle source "+i,row.source,t.source);same("bundle driver descriptor "+i,row.driver,driver);
  test("source indices "+i,t.index===i&&t.new_subject_index===i&&row.index===i);
  same("source imports "+i,imports(source),t.imports);test("source import availability "+i,!seen.has(t.module)&&t.imports.every(n=>seen.has(n)));
  same("source options "+i,source.split("\n").filter(z=>z.startsWith("set_option ")),t.options);
  same("source literal audit names "+i,source.split("\n").filter(z=>z.startsWith("#print axioms ")).map(z=>z.slice(14)),t.literal_ordered_audits);
  same("driver literal audit names "+i,dt.split("\n").filter(z=>z.startsWith("#print axioms ")).map(z=>z.slice(14)),driver.literal_ordered_audits);
  for(const [q,labels] of [["source",t.literal_ordered_audits],["driver",driver.literal_ordered_audits]])test("qualified ordered "+q+" names "+i,labels.length===t.audits.length&&labels.every((v,j)=>v===t.audits[j]||v===t.audits[j].replace(t.audit_namespace+".","")));
  same("driver imported module "+i,imports(dt),[t.module]);test("driver example count "+i,[...dt.matchAll(/^example\b/gm)].length===t.public_type_count);
  test("source and driver no bypass "+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(source)&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(dt));
  const api=doc(t.author_api),peer=doc(t.independent_peer),binding=t.source_authority_binding,db=t.driver_authority,da=doc(db.api),dp=doc(db.independent_peer);
  same("source author pin "+i,pin3(get(api,binding.api_source_path)),t.source);same("source peer pin "+i,pin3(get(peer,binding.peer_source_path)),t.source);same("source peer status "+i,peer.status,binding.peer_status);
  same("driver author pin "+i,pin3(get(da,db.api_driver_path)),driver.source);same("driver peer pin "+i,pin3(get(dp,db.peer_driver_path)),driver.source);same("driver peer status "+i,dp.status,db.peer_status);
  if(db.api_driver_text_path!==null)same("driver whole API text "+i,get(da,db.api_driver_text_path),dt);
  same("source review row "+i,m.source_reviews.subjects[i],Object.fromEntries(["module","source","author_api","independent_peer","source_authority_binding","driver_authority"].map(k=>[k,t[k]])));
  const decls=get(api,t.type_authority.declarations_path).filter(z=>t.type_authority.public_predicate==="NOT_PRIVATE"?!z.private:z.visibility==="public");
  const cs=types.rows.filter(z=>z.source_index===i),tm=types.modules[i];
  test("complete public declaration coverage "+i,decls.length===cs.length&&cs.length===t.public_type_count&&tm.public_type_count===cs.length);
  same("type module source "+i,tm.source,t.source);same("type module driver "+i,tm.driver,driver.source);same("type module audits "+i,tm.ordered_qualified_audits,t.audits);
  for(let j=0;j<cs.length;j++){
   const c=cs[j],de=decls[j],typed=get(da,c.type_contract_path),head=c.complete_source_header,example=c.complete_imported_example;
   same("declaration position "+i+"/"+j,get(api,c.source_declaration_path),de);
   same("whole declaration "+i+"/"+j,de[c.source_declaration_text_key],c.complete_source_declaration);
   same("declaration name "+i+"/"+j,de[c.source_declaration_name_key],c.source_declaration_name);
   test("whole source declaration present "+i+"/"+j,c.complete_source_declaration.startsWith(head)&&source.includes(c.complete_source_declaration));
   same("source header authority "+i+"/"+j,typed[c.type_header_key],head);
   same("full type authority "+i+"/"+j,typed.full_type??typed.complete_type,c.complete_source_type);
   same("complete qualified type name "+i+"/"+j,typed.qualified_name??typed.name,c.qualified_name);
   same("whole source header span "+i+"/"+j,source.slice(c.source_header_start_utf16,c.source_header_end_utf16),head);
   same("whole driver span "+i+"/"+j,dt.slice(c.driver_example_start_utf16,c.driver_example_end_utf16),example);
   same("header hash "+i+"/"+j,H.textPin(head),c.source_header_identity);same("example hash "+i+"/"+j,H.textPin(example),c.imported_example_identity);
   const authoritative=typed.imported_example??typed.complete_imported_example??typed.full_example??("example :\n  ("+(typed.full_type??typed.complete_type).replace(/\n/g,"\n   ")+") :=\n  @"+c.qualified_name);
   same("complete exact example authority "+i+"/"+j,example,authoritative);
   test("type row current binding "+i+"/"+j,c.type_index===j&&c.module===t.module&&eq(c.source,t.source)&&eq(c.driver,driver.source)&&eq(c.api,t.author_api)&&eq(c.type_api,db.api));
  }
  seen.add(t.module);all.set(t.module,t);
 }
 const reached=new Set();function visit(n){if(n==="Std"||n==="Lean"||reached.has(n))return;if(!all.has(n))throw Error("Missing cone "+n);reached.add(n);for(const q of all.get(n).imports)visit(q);}
 for(const t of m.build_order)visit(t.module);
 test("47 whole modules necessary",reached.size===47&&all.size===47&&[...all.keys()].every(n=>reached.has(n)));
 same("module order",g.module_order,[...g.providers.map(p=>p.module),...m.build_order.map(t=>t.module)]);
 for(const [label,before,after,inv]of x.textInverses){
  same("inverse parent pin "+label,H.textPin(before),inv.before);same("inverse successor pin "+label,H.textPin(after),inv.after);
  let current=before;
  for(const op of inv.operations){test("forward span "+label+"/"+op.step,current.slice(op.before_start_utf16,op.before_start_utf16+op.old_text.length)===op.old_text);current=current.slice(0,op.before_start_utf16)+op.new_text+current.slice(op.before_start_utf16+op.old_text.length);}
  same("whole forward "+label,current,after);
  for(const op of [...inv.operations].reverse()){test("reverse span "+label+"/"+op.step,current.slice(op.before_start_utf16,op.before_start_utf16+op.new_text.length)===op.new_text);current=current.slice(0,op.before_start_utf16)+op.old_text+current.slice(op.before_start_utf16+op.new_text.length);}
  same("whole reverse "+label,current,before);
 }
 const defs=s=>{const starts=[...s.matchAll(/^(?:def|class)\s+(\w+)/gm)];return Object.fromEntries(starts.map((z,i)=>[z[1],s.slice(z.index,i+1<starts.length?starts[i+1].index:s.indexOf('\nif __name__',z.index)>0?s.indexOf('\nif __name__',z.index):s.length).trimEnd()]));};
 const parentDefs=defs(x.parentController),currentDefs=defs(x.controller);
 for(const name of x.immutableFunctions)same("literal inherited function "+name,currentDefs[name],parentDefs[name]);
 const loop=s=>s.slice(s.indexOf('    for index,target in enumerate'),s.indexOf('    dependency_calls=')).replaceAll("ORIGINAL_GUARD27_SOURCE_BUILD","ORIGINAL_GUARD26_SOURCE_BUILD");
 same("whole source type disposition loop",loop(x.main),loop(x.parentMain));same("whole exception finally tail",x.main.slice(x.main.indexOf('if __name__')),x.parentMain.slice(x.parentMain.indexOf('if __name__')));
 test("new restored40 order",x.main.includes("adopted25=restore_adopted_guard25(m,imports,ready,restored)\n    adopted26=restore_adopted_guard26(m,imports,ready,restored)"));
 test("original38 omission scope literal",x.finalizer.includes('"scope":"PRIOR38_PROVIDER_PAYLOADS_ONLY"'));
 test("both additions retained independently",x.finalizer.includes('"adopted_guard25_saved_object":adopted')&&x.finalizer.includes('"adopted_guard26_saved_object":adopted26')&&x.finalizer.includes('adopted26 is not None and adopted26["complete"]'));
 test("current full-example type branch",x.validation.includes('elif "full_example" in typed:\n                require(example==typed["full_example"],"Exact reviewed complete example")'));
 test("whole controller disabled",x.controller.includes('PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"')&&x.controller.includes("MANIFEST_PIN="+JSON.stringify(H.textPin(x.manifestRaw)))&&x.controller.includes("AUTHORITY_PIN="+JSON.stringify(H.textPin(x.authorityRaw))));
 test("workflow exact disabled controller",x.workflow.includes("CONTROLLER_PIN="+JSON.stringify(H.textPin(x.controller)))&&x.workflow.includes("research/checkpoints/494839-original-guard27/ACTIVATE.json"));
 test("workflow first-attempt and artifact retention",x.workflow.includes("if: github.run_attempt == 1")&&x.workflow.includes("if: always()")&&x.workflow.includes("actions/upload-artifact@v4"));
 test("inert template",x.template.stage_commit===null&&eq(x.template.controller,H.textPin(x.controller))&&eq(x.template.workflow,H.textPin(x.workflow)));
 return {schema:"P196_GUARD27_AUTHOR_STATIC_CHECKS_V1",checks,comparisons:checks.length,failures:checks.filter(c=>!c.pass),source_provider_type_controller_or_helper_execution:0,original_endpoint_requests:0,archive_acquisitions:0};
}