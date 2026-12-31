function reviewCopyComponent(b,H){
 const checks=[]; const test=(label,condition)=>checks.push({label,pass:!!condition});
 const eq=(label,a,c)=>test(label,H.equal(a,c));
 const pin=(label,raw,expected)=>eq(label,H.textPin(raw),expected);
 const block=(s,kind,name)=>{
   const re=new RegExp("^"+kind+" "+name+"(?:\\(|:)","m"),hit=re.exec(s);
   if(!hit) throw Error("Missing block "+name);
   const rest=s.slice(hit.index),lines=rest.split("\n");let end=lines.length;
   for(let i=1;i<lines.length;i++) if(lines[i]&&!/^\s/.test(lines[i])){end=i;break;}
   return lines.slice(0,end).join("\n").trimEnd()+"\n";
 };
 const get=p=>{const r=b.text[p.git_blob];if(!r)throw Error("Missing immutable text "+p.git_blob);pin("raw "+p.git_blob,r.raw,p);return r.raw;};
 const doc=p=>JSON.parse(get(p));
 const inv=b.inverse,desc=b.descriptor,api=b.api,iface=b.interface;
 pin("current helper",b.helper,api.helper);pin("historical helper",b.oldHelper,inv.historical_pre_entry_helper);
 pin("descriptor whole",JSON.stringify(desc,null,2)+"\n",api.descriptor);
 pin("interface whole",JSON.stringify(iface,null,2)+"\n",api.interface);
 pin("inverse whole",JSON.stringify(inv,null,2)+"\n",api.whole_inverse);
 eq("API literal helper",api.helper_source,b.helper);eq("API descriptor",api.descriptor_record,desc);eq("API interface",api.interface_record,iface);
 eq("index helper",b.index.helper,api.helper);eq("index API",b.index.full_api,H.textPin(JSON.stringify(api,null,2)+"\n"));
 eq("index counts",b.index.counts,desc.counts);eq("API counts",api.counts,desc.counts);
 eq("only successor import",b.helper,b.oldHelper.replace("import re\n","import re\nimport shutil\n"));
 eq("original controller whole",get(inv.original_controller),inv.original_controller_source);
 pin("extracted baseline",inv.baseline_source,inv.baseline);pin("inverse successor",inv.successor_source,inv.successor);
 eq("inverse actual helper",inv.successor_source,b.helper);
 test("stage-local coordinates explicit",inv.coordinate_convention==="Sequential stage-local UTF-16 offsets");
 test("eight exact operations",inv.operations.length===8);
 let forward=inv.baseline_source;
 for(const [i,o] of inv.operations.entries()){
   test("forward span "+i,forward.slice(o.before_start_utf16,o.before_start_utf16+o.before.length)===o.before);
   forward=forward.slice(0,o.before_start_utf16)+o.after+forward.slice(o.before_start_utf16+o.before.length);
 }
 eq("whole forward reconstruction",forward,b.helper);
 let reverse=b.helper;
 for(const [i,o]of [...inv.operations].reverse().entries()){
   test("reverse span "+i,reverse.slice(o.after_start_utf16,o.after_start_utf16+o.after.length)===o.after);
   reverse=reverse.slice(0,o.after_start_utf16)+o.before+reverse.slice(o.after_start_utf16+o.after.length);
 }
 eq("whole reverse reconstruction",reverse,inv.baseline_source);
 eq("last operation solely import",inv.operations[7],{before_start_utf16:302,after_start_utf16:302,before:"import re\n",after:"import re\nimport shutil\n"});
 eq("16 original function names",inv.literal_original_functions,["ident","checked","write_json","module_path","audit_output","observe_http_failure","pinned_json","file_identity","check_file","install_provider","assert_provider_integrity","download_exact_donor","unique_zip_member","identity_fields_match","validate_old_audit","original_compile_payload"]);
 for(const n of inv.literal_original_functions)eq("whole original function "+n,block(b.helper,"def",n),block(inv.original_controller_source,"def",n));
 eq("NoRedirect literal",block(b.helper,"class","NoRedirect"),block(inv.original_controller_source,"class","NoRedirect"));
 let receiptOld=block(inv.original_controller_source,"def","validate_owned_receipt");
 for(const i of [2,3])receiptOld=receiptOld.replace(inv.operations[i].before,inv.operations[i].after);
 eq("receipt validator only two rows and count",block(b.helper,"def","validate_owned_receipt"),receiptOld);
 eq("exact top-level definitions",[...b.helper.matchAll(/^(?:def|class) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),["ident","checked","write_json","blob","module_path","audit_output","download_public","observe_http_failure","pinned_json","file_identity","check_file","install_provider","assert_provider_integrity","download_exact_donor","unique_zip_member","identity_fields_match","validate_old_audit","validate_owned_receipt","original_compile_payload","NoRedirect","api","validate_copy_descriptor","restore_root361_cofinal_copy"]);
 test("no process or operational main",!/\b(?:subprocess|Popen|exec|eval|setup_runtime|run_cohort|check_target)\s*\(|os\.system|if __name__/.test(b.helper));
 test("shutil import present",/^import shutil$/m.test(b.helper));
 const callbackSource=get(iface.inherited_callback_controller);
 for(const [name,row]of Object.entries(iface.inherited_callbacks)){
  pin("callback identity "+name,row.source,row.identity);
  eq("callback exact original "+name,block(callbackSource,"def",name),row.source);
 }
 const redirect=block(callbackSource,"class","SafeRedirect");
 test("callback strips auth after redirect",redirect.includes('nxt.remove_header("Authorization")')&&redirect.includes('newurl.startswith("https://")'));
 const requiredStrings=[
  "if _STARTED:","_STARTED = True",'pin["bytes"] <= 8 * 1024**2',
  "_DOWNLOAD(url, destination, expected, auth=False)","maximum=1024 * 1024",
  "urllib.request.build_opener(NoRedirect).open(request, timeout=120)",
  'not location.startswith("https://")','Path(imports).resolve()',
  'ROOT.mkdir(parents=True, exist_ok=False)','EVIDENCE.mkdir(exist_ok=False)',
  'descriptor["copy_modules"]','module_path(module, ".lean").chmod(0o444)',
  'module_path(module, ".olean").chmod(0o444)','"new_full_public_type_audits": 0',
  '"source_compiler_invocations": 0','"provider_compiler_invocations": 0',
  '"checker_invocations": 0','"imported_audit_invocations": 0','"source_entry_claims": 0',
  '"git_writes": 0','"original_archive_retries": 0'
 ];
 for(const s of requiredStrings)test("required boundary "+s,b.helper.includes(s));
 test("preflight before transport",b.helper.indexOf('receipts[provider["module"]] = validate_owned_receipt(provider)')<b.helper.lastIndexOf("outer_path = download_exact_donor(donor)"));
 test("ready result only after integrity",b.helper.indexOf("updated = dict(ready)")>b.helper.lastIndexOf("assert_provider_integrity()"));
 test("token never serialized",!/(?:write_json|write_bytes|json\.dumps)\([^;\n]*TOKEN/.test(b.helper));
 eq("transport exact counts",desc.transport,{metadata_requests:19,archive_redirect_requests:19,bounded_public_downloads:19,one_attempt_per_request:true,no_signed_url_persistence:true,no_authorization_on_redirect_download:true,git_binary_requests:0,author_original_endpoint_requests:0});
 test("descriptor no process claims",Object.values(desc.execution).every(v=>v===0));
 test("67 unique complete bounded inputs",desc.text_pins.length===67&&new Set(desc.text_pins.map(p=>p.git_blob)).size===67&&desc.text_pins.every(p=>/^[a-f0-9]{40}$/.test(p.git_blob)&&/^[a-f0-9]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes)&&p.bytes>=0&&p.bytes<=8*1024**2));
 for(const p of desc.text_pins)get(p);
 eq("author input list exact",b.authorInputs.original_texts,desc.text_pins);
 const plan=doc(desc.plan),cat=doc(desc.provider_catalogue),selected=doc(desc.selected_source_catalogue),routes=doc(desc.selected_copy_routes),adoption=doc(desc.original_adoption),manifest=doc(desc.original_manifest),authority=doc(desc.accepted_authority),archiveIndex=doc(desc.provider_archive_index);
 const extra=routes.providers.filter(p=>desc.selected_route_modules.includes(p.module));
 eq("only two selected routes",extra.map(p=>p.module),["P196.CarrySwitchCofinalRuns","P196.CarrySwitchMaximalRuns"]);
 const compiled=[...cat.compiled_proof_providers,...extra],rows=[...cat.accepted_pairs,...compiled,...cat.native_inline_providers],by=new Map(rows.map(p=>[p.module,p]));
 test("exact 22-module whole cone",rows.length===22&&by.size===22&&plan.providers.length===22);
 eq("Root plan count",plan.counts,{needed:22,current_exact_overlap:1,new_qualified_objects:21,new_object_bytes:8934672});
 eq("Root plan overlap",plan.exact_overlap,desc.overlap);
 for(const p of plan.providers){
  const q=by.get(p.module),r={...p.original_provider_record};delete r.origin_group;
  eq("whole provider "+p.module,r,q);
  for(const k of ["source","object","imports"])eq("projection "+p.module+" "+k,p[k],q[k]);
  test("reuse only Foundation "+p.module,p.reuse_current_object===(p.module===desc.overlap.module));
 }
 const available=new Set();
 for(const m of desc.topological_modules){
  test("topological actual dependency "+m,!!by.get(m)&&by.get(m).imports.filter(d=>d.startsWith("P196.")).every(d=>available.has(d)));
  available.add(m);
 }
 test("topological exact set",desc.topological_modules.length===22&&available.size===22&&rows.every(r=>available.has(r.module)));
 eq("copy exact order",desc.copy_modules,desc.topological_modules.filter(m=>m!==desc.overlap.module));
 test("copy bytes/count",desc.copy_modules.length===21&&desc.copy_modules.reduce((s,m)=>s+by.get(m).object.bytes,0)===8934672);
 const foundation=by.get(desc.overlap.module);
 test("Foundation native scope retained",foundation.verification_scope==="ORIGINAL_NATIVE_COMPILATION_AND_126_INLINE_AXIOMS_ONLY"&&foundation.separate_official_checker===false&&foundation.independent_imported_audit===false&&foundation.canonical_registry_acceptance_claim===false);
 eq("Foundation exact source",foundation.source.git_blob,desc.overlap.source);eq("Foundation exact object",foundation.object.git_blob,desc.overlap.object);
 const donors=[...cat.donors,...extra.map(p=>p.compile_artifact)],dm=new Map(donors.map(d=>[d.donor_id,d]));
 eq("API exact donors",api.donors,donors);
 test("19 distinct donors",donors.length===19&&dm.size===19&&new Set(donors.map(d=>d.artifact_id)).size===19);
 test("outer bytes",donors.reduce((s,d)=>s+d.outer_archive.bytes,0)===135609467);
 test("one provider ZIP and18 compile TARs",donors.filter(d=>d.kind==="ACTIONS_OUTER_ZIP_CONTAINING_INNER_PROVIDER_ZIP").length===1&&donors.filter(d=>d.kind==="ACTIONS_OUTER_ZIP_CONTAINING_ORIGINAL_COMPILE_TAR_GZ").length===18);
 for(const d of donors){
  test("safe exact donor identifiers "+d.donor_id,/^[A-Za-z0-9_-]+$/.test(d.donor_id)&&Number.isInteger(d.artifact_id)&&d.artifact_id>0);
  test("safe inner suffix "+d.donor_id,!d.inner_archive_member_suffix.startsWith("/")&&!d.inner_archive_member_suffix.split("/").includes(".."));
  test("outer complete identity "+d.donor_id,d.outer_archive.bytes>0&&/^[a-f0-9]{64}$/.test(d.outer_archive.sha256));
  test("inner complete identity "+d.donor_id,d.inner_archive.bytes>0&&/^[a-f0-9]{64}$/.test(d.inner_archive.sha256)&&/^[a-f0-9]{40}$/.test(d.inner_archive.git_blob));
 }
 for(const p of cat.accepted_pairs){
  const ar=authority.pairs.filter(x=>x.module===p.module),ir=archiveIndex.pairs.filter(x=>x.module===p.module);
  test("accepted/index row unique "+p.module,ar.length===1&&ir.length===1);
  eq("accepted imports "+p.module,ar[0].imports,p.imports);
  for(const kind of ["source","object"]){
   eq("accepted SHA "+p.module+" "+kind,ar[0][kind+"_sha256"],p[kind].sha256);
   eq("archive indexed pin "+p.module+" "+kind,{git_blob:ir[0][kind].git_blob,bytes:ir[0][kind].bytes,sha256:ir[0][kind].sha256},p[kind]);
   eq("archive indexed member "+p.module+" "+kind,ir[0][kind].member,p[kind+"_member_suffix"]);
  }
  eq("accepted authority "+p.module,p.accepted_authority,desc.accepted_authority);
  eq("accepted donor archive "+p.module,archiveIndex.inner_archive,dm.get(p.donor_id).inner_archive);
 }
 const allow=[...block(b.helper,"def","validate_owned_receipt").matchAll(/^\s+"([a-f0-9]{40})": \("([^"]+)", "([a-f0-9]{40})", ([0-9]+)\),$/gm)].map(m=>({source:m[1],module:m[2],receipt:m[3],artifact:Number(m[4])}));
 eq("18 exact receipt allowlist",allow,compiled.map(p=>({source:p.source.git_blob,module:p.module,receipt:p.receipt.git_blob,artifact:p.compile_artifact.artifact_id})));
 const requiredPins=new Set([desc.plan,desc.provider_catalogue,desc.selected_source_catalogue,desc.selected_copy_routes,desc.original_adoption,desc.original_manifest,desc.accepted_authority,desc.provider_archive_index].map(p=>p.git_blob));
 const parseReports=raw=>[...raw.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(m=>({name:m[1],axioms:m[2]?m[2].split(",").map(x=>x.trim()).filter(Boolean):[]}));
 const canonicalCounts=[];
 for(const p of compiled){
  const r=doc(p.receipt),rt=doc(p.runtime_receipt),label=p.module+" ";
  requiredPins.add(p.receipt.git_blob);requiredPins.add(p.runtime_receipt.git_blob);
  test(label+"single complete original three-stage result",r.schema==="FFBA_ROOT361_ORIGINAL_TARGET_V1"&&r.module===p.module&&r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&r.verification_status===r.status&&r.invocations===1&&r.source_entry_claim_created===true&&r.compile_preserved_before_checker===true&&r.provider_source_objects_unchanged===true&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
  for(const [k,v]of [["source",p.source],["source_after",p.source],["object",p.object],["input_manifest",p.original_manifest]])for(const field of ["git_blob","bytes","sha256"])eq(label+k+" "+field,r[k][field],v[field]);
  eq(label+"literal imports",r.imports,p.imports);
  test(label+"literal original entry",String(r.original_entry.run_id)===String(p.original_run_id)&&r.original_entry.attempt===1&&r.original_entry.head===p.original_head&&r.source_commit===p.original_head&&r.original_entry.claim_tag==="evidence/ffba-original-entry-"+p.source.git_blob);
  eq(label+"runtime catalogue",rt.standard_object_catalog,manifest.standard_object_catalog);
  test(label+"runtime identity",rt.lean.sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&rt.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f"&&rt.standard_objects===1471);
  for(const key of ["runtime_integrity_before","runtime_integrity_after"]){
   const q=r[key];test(label+key+" exact",q.status==="EXACT"&&q.standard_object_count===1471&&q.lean_sha256===rt.lean.sha256);
   eq(label+key+" checker",q.checker_identity,rt.checker);eq(label+key+" catalogue",q.standard_catalog,manifest.standard_object_catalog);
  }
  test(label+"compiled version first",r.object_versions.length>0&&r.object_versions[0].stage==="compile");
  for(const [i,v]of r.object_versions.entries())eq(label+"same object version "+i,v.identity,p.object);
  eq(label+"three stages",Object.keys(r.stages).sort(),["compile","imported_axiom_audit","official_checker"]);
  const streams={};
  for(const [key,stage]of Object.entries(r.stages)){
   test(label+key+" original successful process",stage.exit_code===0&&stage.wall_timeout===false&&stage.status==="COLLECTED"&&stage.process_created===true);
   streams[key]={};for(const which of ["stdout","stderr"]){const q=stage[which+"_identity"];streams[key][which]=get(q);requiredPins.add(q.git_blob);}
  }
  test(label+"same checker module",streams.official_checker.stdout.includes("replaying "+p.module));
  const canonical=p.verification_scope==="EXISTING_CANONICAL_SOURCE_VALIDATION";
  for(const [stage,key,names,reports]of [["compile","inline_axiom_audit",p.exact_ordered_audit_names,p.recorded_audit_reports],["imported_axiom_audit","imported_axiom_audit",canonical?p.exact_ordered_imported_audit_names:p.exact_ordered_audit_names,canonical?p.recorded_imported_audit_reports:p.recorded_audit_reports]]){
   const literal=parseReports(streams[stage].stdout+"\n"+streams[stage].stderr);
   eq(label+stage+" literal reports",literal,reports);eq(label+stage+" literal names",literal.map(a=>a.name),names);
   eq(label+stage+" receipt reports",r[key].reports,literal);eq(label+stage+" receipt names",r[key].expected,names);
   test(label+stage+" allowed original axioms",r[key].passed===true&&literal.every(a=>a.axioms.every(x=>manifest.allowed_axioms.includes(x))));
  }
  if(canonical){
   let raw=r.exact_source_utf8;if(raw===undefined){raw=get(p.source);requiredPins.add(p.source.git_blob);}
   pin(label+"canonical literal source",raw,p.source);
   const names=p.imported_type_check_names;canonicalCounts.push(names.length);
   const exact="import "+p.module+"\n\n"+names.map(n=>"#check @"+n+"\n#print axioms "+n).join("\n\n")+"\n";
   eq(label+"only original named type commands",p.imported_audit_source_utf8,exact);
   eq(label+"receipt exact named commands",r.imported_audit_source_utf8,exact);
   pin(label+"named driver identity",exact,p.imported_audit_source_identity);
   test(label+"zero inline/no new mathematics",p.exact_ordered_audit_names.length===0&&p.recorded_audit_reports.length===0&&p.canonical_new_mathematics_credit===0&&r.canonical_new_mathematics_credit===0);
   eq(label+"named type scope",r.expected_existing_api_type_checks,names);
  }else test(label+"ordinary named scope",p.exact_ordered_audit_names.length>0&&(!p.imported_type_check_names||p.imported_type_check_names.length===0));
  const direct=r.original_entry.direct_project_providers;
  eq(label+"exact direct module set",Object.keys(direct).sort(),p.imports.filter(m=>m.startsWith("P196.")).sort());
  for(const [name,q]of Object.entries(direct)){
   test(label+"dependency in cone "+name,by.has(name));
   for(const kind of ["source","object"])for(const field of ["git_blob","bytes","sha256"])eq(label+name+" "+kind+" "+field,q[kind][field],by.get(name)[kind][field]);
   eq(label+name+" dependency imports",q.imports,by.get(name).imports);
  }
  eq(label+"whole compile donor",p.compile_artifact,dm.get(p.donor_id));
  const c=r.compile_carrier,d=p.compile_artifact;
  test(label+"original carrier/run/head",c.artifact_id===d.artifact_id&&c.artifact_name===d.artifact_name&&String(c.run)===String(d.run)&&c.head===d.head);
  eq(label+"outer carrier",c.outer_archive,d.outer_archive);eq(label+"inner carrier",c.package,d.inner_archive);eq(label+"member carrier",c.package_member,d.inner_archive_member_suffix);
 }
 eq("canonical named counts",canonicalCounts,[9,1,7]);
 eq("descriptor exactly reachable text inputs",[...requiredPins].sort(),desc.text_pins.map(p=>p.git_blob).sort());
 for(const p of extra){
  const selectedRows=selected.sources.filter(r=>r.module===p.module),acceptedRows=adoption.results.filter(r=>r.module===p.module);
  test("unique selected/adopted new provider "+p.module,selectedRows.length===1&&acceptedRows.length===1);
  const s=selectedRows[0],a=acceptedRows[0];
  pin("selected literal source "+p.module,s.full_source_utf8,p.source);eq("selected source pin "+p.module,s.source_identity,p.source);
  eq("selected imports "+p.module,s.imports,p.imports);eq("selected audit names "+p.module,s.exact_ordered_audit_names,p.exact_ordered_audit_names);
  for(const k of ["source","object","receipt"])eq("adopted new "+p.module+" "+k,a[k],p[k]);
  eq("adopted named reports "+p.module,a.exact_ordered_audits,p.recorded_audit_reports);
  test("selected narrow original status "+p.module,a.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS"&&a.source_invocations===1&&p.verification_scope==="PUBLIC_THEOREM_AUDITS"&&p.imported_type_check_names.length===0&&p.existing_imported_api_audit_count===0);
 }
 const apiBy=new Map(api.rows.map(r=>[r.module,r]));
 for(const p of plan.providers){
  const r=apiBy.get(p.module);test("API row present "+p.module,!!r);
  for(const k of ["source","object","imports","reuse_current_object"])eq("API projection "+p.module+" "+k,r[k],p[k]);
  eq("API scope "+p.module,r.qualification_scope,p.qualification_scope);
 }
 eq("scope peer index retained",api.acceptance_scope_peer,b.scopePeerIndex);
 test("current pool has62 exact unique rows",b.priorRows.length===62&&new Set(b.priorRows.map(r=>r.module)).size===62);
 eq("current pool exact object bytes",b.priorRows.reduce((sum,r)=>sum+r.object.bytes,0),iface.current_guard18_context.prior_object_bytes);
 const overlaps=rows.filter(r=>b.priorRows.some(o=>o.module===r.module));
 eq("only current overlap Foundation",overlaps.map(r=>r.module),[desc.overlap.module]);
 const previousFoundation=b.priorRows.find(r=>r.module===desc.overlap.module);
 eq("current Foundation source",previousFoundation.source,foundation.source);
 eq("current Foundation object",previousFoundation.object,foundation.object);

 test("interface counts unchanged",iface.outputs.object_count===21&&iface.outputs.object_bytes===8934672&&iface.outputs.foundation_additional_copies===0&&iface.outputs.new_full_public_type_audits===0&&iface.outputs.new_source_or_checker_invocations===0);
 test("interface prior/current total",iface.current_guard18_context.prior_object_count===62&&iface.current_guard18_context.combined_object_count===83&&iface.current_guard18_context.combined_object_bytes===iface.current_guard18_context.prior_object_bytes+8934672&&iface.current_guard18_context.prior_full_public_types===557&&iface.current_guard18_context.prior_inline_source_audits===565);
 eq("exact map subjects",b.map.entries.find(e=>e.path.endsWith("/RESTORE_COPY21.py")).sha,api.helper.git_blob);
 test("16 author whole readbacks",b.authorReadbacks.length===16&&b.map.entries.every(e=>b.authorReadbacks.some(r=>r.path===e.path&&r.pin.git_blob===e.sha&&r.pin.bytes===e.bytes&&r.pin.sha256===e.sha256)));
 return {schema:"P196_SEMANTIC_REVIEW_ROOT361_COPY_COMPONENT_CHECKS_V1",comparisons:checks.length,open_findings:checks.filter(r=>!r.pass).length,checks,resolved_findings:[{id:"MISSING_SHUTIL_IMPORT",old_helper:inv.historical_pre_entry_helper.git_blob,current_helper:api.helper.git_blob,status:"EXACT_IMPORT_ONLY_CORRECTION_VERIFIED"}],execution:{python_helper:0,archives:0,binaries:0,lean:0,official_checker:0,original_actions_endpoints:0,source_entries:0,ref_mutations:0}};
}