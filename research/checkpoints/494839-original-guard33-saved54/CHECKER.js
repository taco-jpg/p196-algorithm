function checkSaved54(T,H){
 const rows=[],failed=[];const canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
 const eq=(label,a,b)=>{const pass=canon(a)===canon(b);rows.push({label,pass});if(!pass)failed.push({label,actual:a,expected:b});};
 const ok=(label,v)=>eq(label,!!v,true),J=n=>JSON.parse(T[n]),pin=n=>H.textPin(T[n]);
 const D=J("descriptor"),I=J("interface"),V=J("inverse"),A=J("adoption"),C=J("custody"),N=J("inventory"),B=J("batch"),K=J("cache"),M=J("original_manifest"),P=J("prior_interface"),R=J("runtime"),W=J("physical_readback"),X=J("context953");
 eq("Full helper current identity",pin("helper"),V.after);eq("Full helper previous identity",H.textPin(V.before_utf8),V.before);
 eq("Whole current helper text",T.helper,V.after_utf8);eq("Previous helper text",T.prior_helper,V.before_utf8);eq("Exactly62 explicit regions",V.regions.length,62);
 let f=V.before_utf8;for(const[i,r]of V.regions.entries()){eq("Forward region "+i,f.slice(r.start_utf16,r.start_utf16+r.before.length),r.before);f=f.slice(0,r.start_utf16)+r.after+f.slice(r.start_utf16+r.before.length);}eq("Complete forward reconstruction",f,T.helper);
 let b=T.helper;for(const[i,r]of [...V.regions].reverse().entries()){eq("Reverse region "+i,b.slice(r.start_utf16,r.start_utf16+r.after.length),r.after);b=b.slice(0,r.start_utf16)+r.before+b.slice(r.start_utf16+r.after.length);}eq("Complete reverse reconstruction",b,T.prior_helper);
 eq("Descriptor schema",D.schema,"P196_GUARD33_ADOPTED_GUARD32_OBJECT_DESCRIPTOR_V1");eq("Descriptor disabled",D.status,"DISABLED_EXACT_COPY_ONLY_ALREADY_ADMITTED_OBJECTS");
 eq("Interface helper",I.helper,pin("helper"));eq("Interface descriptor",I.descriptor,pin("descriptor"));eq("Inherited saved50 helper",V.before,P.helper);
 eq("Inherited saved50 manifest",D.parent_saved50.manifest,pin("original_manifest"));
 for(const[k,v]of Object.entries(D.parent_saved50.manifest_bindings))eq("Previous helper/data binding "+k,v,M[k]);
 eq("Exactly17 inherited helper/data bindings",Object.keys(D.parent_saved50.manifest_bindings).length,17);
 for(const k of ["adoption","custody","inventory","batch","cache","observation","observer_peer","runtime"])eq("Exact authority "+k,D.authorities[k],pin(k));
 eq("Current953 count",X.count,953);eq("Current953 adoption",X.guard32_adoption,D.authorities.adoption);eq("Current953 batch",X.guard32_batch,D.authorities.batch);
 eq("Current953 six entered",X.entered_guard32_count,6);eq("Current953 exact exclusion count",new Set(X.excluded_source_ids).size,953);
 eq("Adoption schema",A.schema,"P196_GUARD32_ROOT_ORIGINAL_PARTITION_ADOPTION_V1");eq("Adoption status",A.status,"VERIFIED_ORIGINAL_PARTITION_FOUR_SOURCE_AND_TYPE_ADMISSIONS");
 eq("Adoption2106 checks",A.comparisons,2106);eq("Adoption findings",A.findings,[]);
 for(const k of ["custody","inventory","observer_result","observer_peer"])eq("Adoption authority "+k,A[k],D.authorities[({observer_result:"observation"})[k]||k]);
 eq("Prior50 qualified",A.original_provider_count,50);eq("Current54 qualified",A.provider_count_after_admission,54);
 eq("Admitted indices",A.source_and_type_admissions.map(x=>x.index),[0,1,2,15]);eq("Rejected indices",A.rejected_sources.map(x=>x.index),[3,4]);
 eq("Consumed6",A.consumed.length,6);eq("Uninvoked11",A.uninvoked.length,11);eq("Whole consumed rows retained",D.original_partition.consumed,A.consumed);eq("Whole uninvoked identities retained",D.original_partition.uninvoked_sources,A.uninvoked.map(x=>x.source));
 eq("Original manifest identity",D.original_manifest,pin("original_manifest"));eq("Custody manifest",C.manifest,D.original_manifest);
 for(const k of ["inventory","batch","cache"])eq("Custody authority "+k,C[k],D.authorities[k]);
 eq("Custody authenticated",C.root_authenticated_original_custody,true);eq("Custody complete",C.complete_output_inventory,true);eq("Original attempt1",C.attempt,1);
 eq("Original inventory counters",N.counts,{files:315,chunks:698,raw_bytes:16239878,binary_files:20});eq("Original315 files",N.files.length,315);eq("Original279 unique blobs",N.published_unique_blobs.length,279);
 eq("Original actual source indices",B.results.map(x=>x.index),[0,1,2,3,4,15]);eq("Original actual source outcomes",B.results.map(x=>x.status),["PASS","PASS","PASS","REJECTED","REJECTED","PASS"]);
 eq("Original actual uninvoked indices",B.uninvoked.map(x=>x.index),[5,6,7,8,9,10,11,12,13,14,16]);eq("Original four type results",B.imported_type_audit_results.length,4);
 eq("Prior50 records preserved",B.restored_original_cache,K.restored_rows);eq("Prior50 count",B.restored_original_cache.length,50);eq("Prior50 bytes",B.restored_original_cache.reduce((s,x)=>s+x.object.bytes,0),35332896);
 eq("No retrospective cache rows",K.rows,[]);eq("Four actual new objects",K.verified_new_guard_objects.length,4);
 for(const k of ["new_external_archive_acquisitions","old_archive_downloads","old_original_endpoint_requests","prior_passed_type_audit_reexecutions","root361_new_full_public_type_audits","historical_registry_or_ledger_writes"]){eq("Batch zero "+k,B[k],0);eq("Cache zero "+k,K[k],0);}
 for(const k of Object.keys(M).filter(k=>/snapshot$/.test(k))){eq("Original batch snapshot "+k,B[k],M[k]);eq("Original cache snapshot "+k,K[k],M[k]);}
 eq("Runtime archive",R.archive,M.runtime.archive);eq("Runtime executable",R.executable,M.runtime.executable);eq("Runtime hydration",R.hydration_receipt,M.runtime.hydration_pin);eq("Runtime version",R.version_from_original,M.runtime.version);eq("No version probe",R.version_probe_invocations,0);
 eq("Root physical publication status",W.status,"ALL_PATHS_AND_EIGHT_NEW_BINARY_PAYLOADS_MATCH");eq("Root physical checkpoint",W.checkpoint,"e60f7a284fda8b83c4826c79bf9609162ed748bf");eq("All380 paths matched",W.path_verification.paths,380);eq("Physical mismatches zero",W.path_verification.mismatches,0);eq("Eight binaries",W.new_binary_payloads.length,8);eq("Eight binary bytes",W.new_binary_bytes,2202496);eq("Interface physical authority",I.physical_publication.readback,pin("physical_readback"));
 const members=new Map(N.files.map(x=>[x.path,x.pin]));eq("Unique inventory paths",members.size,315);
 const modules=["P196.CarrySwitchStockLineage","P196.CarrySwitchOriginalStockMass","P196.CarrySwitchStockCycleReturns","P196.CarrySwitchOriginalActualProfilePositiveRank"];
 eq("Exact four module allowlist",D.providers.map(p=>p.module),modules);eq("Four original target records",D.original_targets.length,4);
 const imports=s=>[...s.matchAll(/^import[ \t]+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
 const auditRows=s=>[...s.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(x=>({declaration:x[1],axioms:(x[2]||"").split(",").map(x=>x.trim()).filter(Boolean)}));
 const ready=new Set(B.restored_original_cache.map(x=>x.module));
 for(const[j,p]of D.providers.entries()){
  const tag=p.module+": ",oi=[0,1,2,15][j],q=A.source_and_type_admissions[j],e=Object.fromEntries(Object.keys(p.evidence).map(k=>[k,T["p"+j+"_"+k]]));
  const a=JSON.parse(e.source_receipt),z=JSON.parse(e.qualified_receipt),t=JSON.parse(e.type_receipt),cm=JSON.parse(e.consumed),st=JSON.parse(e.started),en=JSON.parse(e.type_entry),target=D.original_targets[j],rec=I.result.expected.copies[j];
  eq(tag+"copied index",p.index,50+j);eq(tag+"original index",p.original_index,oi);eq(tag+"adoption original index",q.index,oi);
  eq(tag+"same original target",target,M.build_order[oi]);eq(tag+"qualification document",p.qualification.document,D.authorities.adoption);eq(tag+"qualification path",p.qualification.path,["source_and_type_admissions",j]);
  eq(tag+"complete qualification digest",p.qualification.whole_row_digest,H.textPin(canon(q)+"\n"));
  for(const k of ["module","source","object","driver"])eq(tag+"adoption "+k,p[k],q[k]);
  eq(tag+"status",q.status,"ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS");eq(tag+"original type count",p.public_type_count,[15,6,7,1][j]);eq(tag+"same type count",q.public_types,p.public_type_count);
  eq(tag+"audit count",p.ordered_audits.length,[11,5,4,1][j]);eq(tag+"source audit order",q.ordered_source_audits,p.ordered_audits);eq(tag+"type audit order",q.ordered_type_audits,p.ordered_audits);
  eq(tag+"no new credit",p.qualification.new_public_type_credit,0);eq(tag+"no archive",p.archive_acquisitions,0);eq(tag+"evidence exact",p.evidence,q.evidence);
  for(const[k,v]of Object.entries(p.evidence))eq(tag+"raw evidence "+k,H.textPin(e[k]),v);
  for(const x of p.original_members)eq(tag+"original member "+x.path,members.get(x.path),x.pin);
  eq(tag+"source text",pin("p"+j+"_source"),p.source);eq(tag+"driver text",pin("p"+j+"_driver"),p.driver);
  eq(tag+"source imports",imports(T["p"+j+"_source"]),p.imports);eq(tag+"driver import",imports(T["p"+j+"_driver"]),[p.module]);ok(tag+"dependencies already present",p.imports.every(x=>ready.has(x)||x==="Init"||x.startsWith("Lean")||x.startsWith("Std")));ok(tag+"not previously restored",!ready.has(p.module));ready.add(p.module);
  eq(tag+"consumed target",cm.target,target);eq(tag+"consumed before process",cm.status,"CONSUMED_BEFORE_PROCESS_ENTRY");eq(tag+"no source reentry",cm.reentry_allowed,false);
  eq(tag+"started source",st.source,p.source);eq(tag+"started module",st.module,p.module);eq(tag+"exact qualified result selected by original index",z,B.results.find(x=>x.index===oi));eq(tag+"qualified PASS",z.status,"PASS");eq(tag+"qualified original receipt",z.original,a);eq(tag+"qualified type receipt",z.imported_type_audit,t);
  eq(tag+"source PASS",a.status,"PASS");eq(tag+"source exit0",a.exit_code,0);eq(tag+"source identity",a.source,p.source);eq(tag+"exact object",a.candidate_object,p.object);eq(tag+"adoptable",a.adoptable_object,true);
  eq(tag+"source original once",a.original_invocations,1);eq(tag+"no prior provider compilation",a.dependency_cache_compiler_invocations,0);eq(tag+"source limits",a.limits,M.limits);
  eq(tag+"type ordered actual process",t,B.imported_type_audit_results[j]);eq(tag+"type PASS",t.status,"PASS");eq(tag+"type exit0",t.exit_code,0);eq(tag+"type driver",t.source,p.driver);eq(tag+"type count",t.public_type_count,p.public_type_count);eq(tag+"type limits",t.limits,M.limits);eq(tag+"type no provider replay",t.accepted_provider_source_invocations,0);eq(tag+"type no source replay",t.original_subject_proof_recompilations,0);
  eq(tag+"type entry driver",en.source,p.driver);eq(tag+"type entry command",en.command,t.command);eq(tag+"no retry",en.automatic_retry_allowed,false);
  for(const[label,receipt]of [["source",a],["type",t]]){
   for(const suffix of ["stdout","stderr"]){const pp=H.textPin(e[label+"_"+suffix]);eq(tag+label+" "+suffix+" bytes",pp.bytes,receipt[suffix].bytes);eq(tag+label+" "+suffix+" sha",pp.sha256,receipt[suffix].sha256);}
   const printed=auditRows(e[label+"_stdout"]+e[label+"_stderr"]);eq(tag+label+" complete audit report",printed,receipt.printed_axioms);eq(tag+label+" ordered audit labels",printed.map(x=>x.declaration),p.ordered_audits);ok(tag+label+" standard axioms only",printed.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
  }
  eq(tag+"retained object path",p.retained_path,"saved_guard32/"+p.module.split(".").pop()+".olean");eq(tag+"retained full payload",p.cloud_bytes,"FULLY_EMIT_EXACT_SAVED_OBJECT_NO_OMISSION");
  const bw=W.new_binary_payloads.find(x=>x.path==="research/checkpoints/494839-original-guard32/original/"+p.original_object_member.path);
  ok(tag+"physical source object present",!!bw);if(bw){eq(tag+"physical object exact",bw.pin,p.object);eq(tag+"physical object readback",bw.status,"EXACT_FULL_BINARY_PATH_READBACK");}
  for(const k of ["index","module","source","object","imports","kind"])eq(tag+"copy result "+k,rec[k],p[k]);
  eq(tag+"copy original driver",rec.original_driver,p.driver);eq(tag+"copy audits",rec.original_ordered_audits,p.ordered_audits);eq(tag+"copy qualification",rec.original_qualification_digest,p.qualification.whole_row_digest);
  eq(tag+"copy retained",rec.retained_and_fully_emitted,{path:p.retained_path,pin:p.object});
  for(const k of ["new_full_public_type_credit","source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","new_external_archive_acquisitions","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"])eq(tag+"copy zero "+k,rec[k],0);
 }
 eq("Exactly54 dependency-ready module identities",ready.size,54);
 const cnt=D.counts;eq("Count50+4",cnt.total_qualified_objects,cnt.prior_qualified_objects+cnt.added_original_objects);eq("Added exact bytes",cnt.added_object_bytes,D.providers.reduce((s,p)=>s+p.object.bytes,0));eq("Total54 object bytes",cnt.total_object_bytes,35332896+cnt.added_object_bytes);eq("Payload bytes",cnt.total_payload_bytes,26033273+cnt.added_object_bytes);eq("Total native/external bytes",cnt.total_object_bytes,cnt.native_and_affine_object_bytes+cnt.root361_object_bytes);eq("Retained16 bytes",cnt.fully_emitted_additional_object_bytes,5655456+cnt.added_object_bytes);eq("Old38 omission unchanged",cnt.old38_omission_payload_bytes,20377817);eq("Native29/external25",[cnt.native_and_affine_objects,cnt.root361_objects],[29,25]);eq("Retained original29 types",cnt.original_full_public_types_retained,29);eq("Retained original21 audits",cnt.original_ordered_source_audits_retained,21);eq("Copy new type credit zero",cnt.new_full_public_type_credit,0);
 eq("Manifest exact consumption authority",I.manifest_bindings.guard32_consumption_snapshot,D.authorities);eq("Manifest helper",I.manifest_bindings.adopted_guard32_helper,pin("helper"));eq("Manifest descriptor",I.manifest_bindings.adopted_guard32_descriptor,pin("descriptor"));
 eq("Manifest retention exact",I.manifest_bindings.adopted_guard32_retention,D.providers.map(p=>({path:p.retained_path,pin:p.object})));
 eq("Exact copied result path",I.result.path,"RESTORED_ADOPTED_GUARD32.json");eq("Exact copied result schema",I.result.schema,"P196_GUARD33_ADOPTED_GUARD32_COPY_RESULT_V1");eq("Copied counts",I.result.expected.counts,D.counts);eq("Preserved globals",I.globals_reused,P.globals_reused);
 for(const term of ["def restore_adopted_guard32(m, imports, ready, restored):",'oi=p["original_index"]','qualified==next(row for row in b["results"] if row["index"]==oi)','audit==b["imported_type_audit_results"][j]','evidence_root/("source_"+str(oi))','len(ready)==len(restored)==54','with path.open("xb") as stream:','os.fsync(stream.fileno())','path.chmod(0o444);check(path.read_bytes(),p["object"]','p["retained_path"] not in PRIOR_CARRIER_ALLOWLIST','p["retained_path"] not in OMITTED_PRIOR_CLOUD_FILES','save(OUT/"RESTORED_ADOPTED_GUARD32.json",result)'])ok("Required exact helper guard "+term,T.helper.includes(term));
 ok("No process execution introduced",!/\bsubprocess\b|\bPopen\b|\bos\.system\b/.test(T.helper));ok("No archive transport introduced",!/\burlopen\b|\bdownload\b|\bZipFile\b/.test(T.helper));
 return{schema:"P196_GUARD33_SAVED54_STATIC_CHECKS_V1",status:failed.length?"FINDINGS":"PASS",comparisons:rows.length,findings:failed.length,checks:rows,failed,execution:{helper_calls:0,source_provider_type_native:0,original_endpoint_archive:0,ref:0}};
}
