function checkGuard19(I,H){
 const checks=[],ck=(id,pass)=>checks.push({id,pass:!!pass}),eq=H.equal,at=(x,p)=>p.reduce((v,k)=>v[k],x),p3=p=>Object.fromEntries(["git_blob","bytes","sha256"].map(k=>[k,p[k]]));
 const D={};
 for(const [k,r]of Object.entries(I.documents)){ck("pin:"+k,eq(H.textPin(r.text),r.pin));D[k]=(k.includes("controller")||k.includes("workflow")||k==="helper")&&!k.includes("inverse")?r.text:JSON.parse(r.text)}
 const pin=k=>I.documents[k].pin,m=D.manifest,s=D.selection,a=D.authority,d=D.snapshot;
 const omit=(x,ks)=>Object.fromEntries(Object.entries(x).filter(([k])=>!ks.includes(k)));
 ck("selection_literal",eq(omit(s,["schema","status"]),omit(m,["schema","selection"])));
 for(const k of ["selection","counts","limits","guard18_snapshot","restoration_helper","current_consumption_context","source_bundle","public_types","current_dependency_bindings","source_reviews","workflow_path","activation_path"])ck("authority:"+k,eq(m[k],a[k]));
 ck("disabled",a.status==="DISABLED_PREPARATION"&&a.execution_authorized===false&&D.controller.includes('PLAN_STATUS="DISABLED_PREPARATION"')&&D.template.stage_commit===null&&D.template.status==="DISABLED_TEMPLATE_NOT_AN_ACTIVATION");
 ck("limits",eq(m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1}));
 ck("sourceorder",eq(m.build_order.map(t=>t.module.split(".").at(-1)),["OriginalScalarInterior","AllLabelStockPump","HomogeneousIntervalReplacement","EvenHeadOneContinuation","GrowingCollarNineActualTransfer"]));
 ck("sourcebytes",m.build_order.reduce((n,t)=>n+t.source.bytes,0)===68704);
 ck("typecounts",eq(m.build_order.map(t=>t.public_type_count),[11,4,15,24,20]));
 ck("auditcounts",eq(m.build_order.map(t=>t.audits.length),[7,3,13,18,11]));
 ck("driverbytes",m.new_source_public_type_audits.reduce((n,t)=>n+t.source.bytes,0)===32212);
 ck("no_prior_entry",a.dependency_cache_rebuild_authorized===false&&a.dependency_cache_source_ids.length===0&&a.source_invocations_per_identity_in_this_run===1&&a.restored_provider_compiler_invocations===0&&a.prior_imported_type_audit_reexecutions===0&&a.old_archive_downloads===0&&a.old_original_endpoint_requests===0&&a.root361_new_full_public_type_credit===0);
 const seen=new Set(["Std","Lean"]);
 for(const r of d.rows){
  ck("providerindex:"+r.index,d.rows[r.index]===r);
  ck("providertopology:"+r.index,!seen.has(r.module)&&r.imports.every(n=>seen.has(n)));seen.add(r.module);
  const lookup=l=>at(l.document.git_blob===pin("cache").git_blob?D.cache:D.adoption,l.path);
  const sr=lookup(r.snapshot_locator),q=lookup(r.qualification_locator),tr=r.transport;
  ck("locatorauthority:"+r.index,[r.snapshot_locator,r.qualification_locator].every(l=>[pin("cache").git_blob,pin("adoption").git_blob].includes(l.document.git_blob)));
  if(r.kind==="ORIGINAL_GUARD18_SOURCE_AND_TYPES_PASS"){
   const b=D.batch.results.find(x=>x.module===r.module);
   ck("newparent:"+r.index,q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&eq(p3(q.source),p3(r.source))&&eq(q.object,r.object)&&sr.module===r.module&&eq(sr.fresh.source,r.source)&&eq(sr.fresh.object,r.object)&&q.public_types.status==="PASS");
   ck("newparentreceipt:"+r.index,b.status==="PASS"&&b.usable_fresh_object&&b.original.status==="PASS"&&b.original.exit_code===0&&b.original.adoptable_object&&b.imported_type_audit.status==="PASS"&&b.imported_type_audit.exit_code===0&&eq(b.original.candidate_object,r.object));
  }else{
   ck("copiedidentity:"+r.index,eq(sr,q)&&sr.module===r.module&&eq(p3(sr.source),p3(r.source))&&eq(sr.object,r.object));
   ck("copiedscope:"+r.index,r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS"?(sr.origin.no_compile===true&&sr.origin.no_replay===true&&sr.origin.full_public_type_audits_granted===0&&eq(sr.imports,r.imports)):r.kind==="PRIOR_NATIVE_QUALIFICATION_COPIED_IN_GUARD18");
  }
  ck("carrieridentity:"+r.index,eq(tr.object,r.object)&&r.new_source_or_type_credit===0&&r.retain_complete_original_qualification_row===true);
  ck("carrierbound:"+r.index,tr.payload.bytes<=8*1024**2);
  ck("carrierroute:"+r.index,tr.kind==="EXACT_ZLIB_ORIGINAL_OBJECT"?(r.module==="P196.Foundations.LychrelDigitSums"&&eq(tr.payload,D.foundation.compressed)&&eq(r.object,D.foundation.object)&&tr.algorithm==="zlib"&&tr.retained_path==="prior_object_carriers/"+r.module+".olean.zlib"):(tr.kind==="EXACT_RAW_GIT_OBJECT"&&eq(tr.payload,r.object)&&tr.retained_path==="prior_object_carriers/"+r.module+".olean"));
  if(tr.guard18_member){const item=D.inventory.files.find(x=>x.path===tr.guard18_member.path);ck("actualcarrier:"+r.index,!!item&&eq(item.pin,tr.guard18_member.pin)&&eq(item.pin,tr.payload))}
 }
 ck("58providers",d.rows.length===58&&seen.size===60&&d.rows.reduce((n,r)=>n+r.object.bytes,0)===44989448);
 ck("37native21external",d.rows.filter(r=>r.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length===21&&d.rows.filter(r=>r.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length===37);
 ck("oneFoundation",d.rows.filter(r=>r.transport.kind==="EXACT_ZLIB_ORIGINAL_OBJECT").length===1);
 ck("prior86preserved",D.adoption.counts.combined_qualified_objects===86&&D.adoption.counts.native_qualified_pool_objects===65&&m.global_qualification_policy.registry_replacement===false&&m.global_qualification_policy.omitted_qualified_objects===28);
 ck("Guard18dispositions",eq(D.batch.results.map(x=>x.status),["REJECTED","PASS","PASS","REJECTED","PASS"])&&D.batch.uninvoked.length===0&&D.cache.verified_new_guard_objects.length===3&&D.adoption.accepted.length===3);
 ck("Root186",D.root_review.comparisons===186&&D.root_review.findings.length===0&&D.root_review.checks.every(x=>x.pass===true));
 ck("inventory1054",D.inventory.file_count===1054&&D.inventory.files.length===1054&&new Set(D.inventory.files.map(x=>x.path)).size===1054&&D.inventory.original_run_reexecutions===0);
 const entered=new Set(D.consumed.original_batches.flatMap(x=>x.entered.map(r=>r.source.git_blob))),excluded=new Set([...D.base_consumed.consumed_source_ids,...entered,...D.consumed.external_source_ids]);
 ck("803plus87plus21",D.base_consumed.count===803&&entered.size===87&&D.consumed.external_source_ids.length===21&&excluded.size===911);
 ck("all911",D.consumed.count===911&&eq([...excluded].sort(),[...D.consumed.excluded_source_ids].sort()));
 ck("oldhistorypins",eq(D.consumed.original_batches.slice(0,-1).map(x=>x.pin),D.prior_inputs.prior_batches)&&eq(D.consumed.original_batches.at(-1).pin,pin("batch")));
 const apis=[D.api_scalar,D.api_scalar,D.api_replacement,D.api_even,D.api_transfer],peers=[D.peer_scalar,D.peer_scalar,D.peer_replacement,D.peer_repairs,D.peer_repairs];
 for(const [i,t]of m.build_order.entries()){
  const r=D.bundle.rows[i],driver=t.public_type_audit,api=apis[i],peer=peers[i],b=t.source_authority_binding,db=t.driver_authority,ta=t.type_authority,tm=D.types.new_modules[i];
  ck("target:"+i,t.index===i&&t.new_subject_index===i&&t.role==="new_guard_source"&&!excluded.has(t.source.git_blob));
  ck("sourcepin:"+i,eq(H.textPin(r.full_source),t.source));ck("driverpin:"+i,eq(H.textPin(r.full_driver),driver.source));
  ck("targettopology:"+i,!seen.has(t.module)&&t.imports.every(n=>seen.has(n)));seen.add(t.module);
  const imports=x=>x.split("\n").filter(l=>l.startsWith("import ")).flatMap(l=>l.slice(7).trim().split(/\s+/));
  ck("imports:"+i,eq(imports(r.full_source),t.imports)&&eq(imports(r.full_driver),[t.module]));
  ck("options:"+i,eq(r.full_source.split("\n").filter(l=>l.startsWith("set_option ")),t.options));
  ck("labels:"+i,eq(r.full_source.split("\n").filter(l=>l.startsWith("#print axioms ")),t.literal_ordered_audits)&&eq(r.full_driver.split("\n").filter(l=>l.startsWith("#print axioms ")),driver.literal_ordered_audits)&&eq(t.audits,driver.audits));
  ck("proofscope:"+i,!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(r.full_source)&&!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|#eval)\b/m.test(r.full_driver));
  ck("sourcepeer:"+i,eq(at(api,b.api_source_path),t.source)&&eq(at(peer,b.peer_source_path),t.source)&&peer.status===b.peer_status);
  ck("driverpeer:"+i,eq(at(api,db.api_driver_path),driver.source)&&at(api,db.api_driver_text_path)===r.full_driver&&eq(at(peer,db.peer_driver_path),driver.source)&&peer.status===db.peer_status);
  ck("paths:"+i,t.relative_source===t.module.replaceAll(".","/")+".lean"&&driver.relative_source===driver.module.replaceAll(".","/")+".lean");
  let decls=at(api,ta.api_public_path);if(ta.filter_private)decls=decls.filter(x=>!x.private);
  ck("publictypes:"+i,tm.rows.length===t.public_type_count&&decls.length===tm.rows.length&&[...r.full_driver.matchAll(/^example\b/gm)].length===tm.rows.length);
  for(const [j,p]of tm.rows.entries())ck("fulltype:"+i+":"+j,eq(p.author_declaration,decls[j])&&p.name===decls[j][ta.name_key]&&p.complete_type_header===decls[j][ta.header_key]&&r.full_source.includes(p.complete_type_header)&&r.full_driver.includes(p.example)&&p.example.includes(p.name));
 }
 const all=new Map([...d.rows,...m.build_order].map(x=>[x.module,x])),reached=new Set();
 const visit=n=>{if(["Std","Lean"].includes(n)||reached.has(n))return;const r=all.get(n);if(!r){ck("missing:"+n,false);return}reached.add(n);r.imports.forEach(visit)};
 m.build_order.forEach(t=>visit(t.module));ck("necessary63",seen.size===65&&reached.size===63&&[...all.keys()].every(n=>reached.has(n)));
 const old=D.parent_controller,points=[...old.matchAll(/^(def|class) ([A-Za-z_0-9]+)/gm)];
 const fn=n=>{const i=points.findIndex(x=>x[2]===n),start=points[i].index,end=i+1<points.length?points[i+1].index:old.indexOf('if __name__=="__main__":',start);let x=old.slice(start,end),op=x.indexOf("\nOPENER=");if(op>=0)x=x.slice(0,op);return x.trimEnd()+"\n"};
 for(const n of ["require","sha","blobsha","check","save","strings","SafeRedirect","transport_event","request","download","imports_of","install_runtime","audits","emit_cloud_files","api_json","get_blob","content_at","invoke_original_guard","import_type_audit","install_fresh_object"])ck("literal:"+n,D.controller.includes(fn(n))&&D.controller.split(fn(n)).length===2);
 ck("activationpathonly",D.controller.includes(fn("activation_guard").replace("original-guard18-ACTIVATE.json","original-guard19-ACTIVATE.json")));
 ck("failurefooter",D.controller.endsWith(old.slice(old.indexOf('if __name__=="__main__":'))));
 ck("restorerliteral",D.controller.includes(D.helper)&&D.controller.split(D.helper).length===2);
 ck("onecopyfunction",[...D.controller.matchAll(/^def restore_\w+/gm)].map(x=>x[0]).join()==="def restore_guard18_subset");
 ck("3processsites",[...D.controller.matchAll(/subprocess\.Popen\(/g)].length===3);
 ck("nopythonexec",!/^\s*(?:eval|exec|compile)\(/m.test(D.controller));
 ck("markerbeforeentry",fn("invoke_original_guard").indexOf("SOURCE_CONSUMED.json")<fn("invoke_original_guard").indexOf("subprocess.Popen"));
 ck("typefailureunready",D.controller.includes('final["status"]="IMPORT_TYPE_AUDIT_REJECTED";dest.unlink()'));
 ck("zlibbound",D.helper.includes('decoder.decompress(payload, row["object"]["bytes"] + 1)')&&D.helper.includes('not decoder.unused_data')&&D.helper.includes('not decoder.unconsumed_tail'));
 ck("carriersretained",D.helper.includes('emit_cloud_files(carriers)')&&D.helper.includes('"retained_carrier":transport'));
 const wf=D.parent_workflow.replaceAll("guard18","guard19").replace("with83 copied providers and five sources","with58 copied providers and five sources").replace("Copy83 qualified providers, compile five sources and audit65 new types","Copy58 qualified providers, compile five sources and audit74 new types").replace(/CONTROLLER_PIN=\{[^\n]*\}/,"CONTROLLER_PIN="+JSON.stringify(pin("controller")));
 ck("wholeworkflowdelta",D.workflow===wf);
 ck("workflowreadonly",D.workflow.includes("  contents: read\n  actions: read")&&!D.workflow.includes("workflow_dispatch")&&!D.workflow.includes("schedule:"));
 ck("artifactroot",D.workflow.includes("path: ${{ runner.temp }}/p196-original-guard19-${{ github.run_id }}/"));
 for(const name of ["controller_inverse","workflow_inverse","restorer_inverse"])for(const [i,ch]of D[name].changes.entries()){
  ck("inversebefore:"+name+i,eq(H.textPin(ch.before.text),ch.before.pin));ck("inverseafter:"+name+i,eq(H.textPin(ch.after.text),ch.after.pin));
  let out=ch.before.text;for(const r of ch.regions){ck("forwardslice:"+name+i,out.slice(r.start,r.start+r.delete.length)===r.delete);out=out.slice(0,r.start)+r.insert+out.slice(r.start+r.delete.length)}
  ck("forward:"+name+i,out===ch.after.text);
  for(const r of [...ch.regions].reverse()){ck("reverseslice:"+name+i,out.slice(r.start,r.start+r.insert.length)===r.insert);out=out.slice(0,r.start)+r.delete+out.slice(r.start+r.insert.length)}
  ck("reverse:"+name+i,out===ch.before.text);
 }
 for(const [key,label]of Object.entries({controller:"controller",workflow:"workflow",authority:"authority",activation_template:"template",manifest:"manifest",selection:"selection",restoration_helper:"helper",guard18_snapshot:"snapshot",source_bundle:"bundle",public_types:"types",dependency_graph:"graph",nonreentry_context:"consumed",controller_inverse:"controller_inverse",workflow_inverse:"workflow_inverse",restorer_addition_inverse:"restorer_inverse"}))ck("interface:"+key,eq(D.interface[key],pin(label)));
 return {schema:"P196_GUARD19_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,checks,findings:checks.filter(x=>!x.pass),execution:{python_or_controller:false,workflow:false,source:false,provider:false,imported_type_audit:false,binary_or_archive_acquisition:false,original_endpoint:false}};
}
