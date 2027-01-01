return function(H,indexRaw,rawByRole){
"use strict";
const checks=[];
const stable=x=>JSON.stringify((function norm(v){if(Array.isArray(v))return v.map(norm);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]));return v;})(x));
function test(name,value){checks.push({name,pass:value===true});if(value!==true)throw Error("REFUSAL: "+name);}
function same(name,a,b){test(name,stable(a)===stable(b));}
function pin(name,p){test(name+" typed pin",!!p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&typeof p.git_blob==="string"&&/^[0-9a-f]{40}$/.test(p.git_blob)&&typeof p.sha256==="string"&&/^[0-9a-f]{64}$/.test(p.sha256));}
const expectedIndex={"bytes":12325,"sha256":"257dcb310e5ca00dd3f65542944fa939bf3e780d40e34f4edd22ee2eb6260e91","git_blob":"e1a4edd1495d2f772d2412e02483ccc36d0bb730"};
same("Exact selected thirteen-record index",H.pin(indexRaw),expectedIndex);
const idx=JSON.parse(indexRaw);
test("Exact endpoint-selected record domain",idx.record_count===13&&idx.records.length===13&&idx.original_bytes===2765319);
same("Exact fixed interval",idx.interval,{before:"946293d13b206b68d0f9e3d6433261df5ef61d57",after:"ce08eb9466dc1d27410cab103b4538002ee421b9"});
same("Only selected record bodies supplied",Object.keys(rawByRole).sort(),idx.records.map(x=>x.role).sort());
const docs={},recordByRole={},wholeExpected={"guard30/MANIFEST.json":{"bytes":146797,"sha256":"e137f46bfeb25839293222d5d2c159d1a352db59ab0b541bdb58b863a191def8","git_blob":"60e7f0389a044b2d81d589cd5fcb8bbc9fa88aa0"},"guard30/SELECTION.json":{"bytes":146681,"sha256":"6d648b4282dff026671924029d489cdd3563f74010a780bb8a48458e0d3cb3c1","git_blob":"925cab7a30efb85eda37234ba588b01185720437"},"guard30/FRESH_CACHE_MANIFEST.json":{"bytes":410867,"sha256":"0884dac9ce9f95cb08becfab9e94401769d1f8cb6a452b33296e8c47c6ae6515","git_blob":"38fea54e37cf77a77254b45df49447c5b7ed2ab2"},"guard31/MANIFEST.json":{"bytes":183833,"sha256":"cd993458f11c6a6669776750b3a43ad7366c9d86b41c04b841b74ae3a97076e7","git_blob":"3cdda462c755b5269a64177c23b18645f9685702"},"guard31/SELECTION.json":{"bytes":183717,"sha256":"be6a38d8b35dd475a84222e172ab4de01d163c756be29fda6f5dfac68bdb4939","git_blob":"f29ac479aecf34d5487337a8933efcb870595f50"},"guard31/FRESH_CACHE_MANIFEST.json":{"bytes":438144,"sha256":"60d5549da9a92be118ce4bedb73864d380054e83d8097d625a6b8cb07116f387","git_blob":"c254aee1cff68c01ca5f804adbeec3181ed8986a"},"guard32/MANIFEST.json":{"bytes":205541,"sha256":"25049e95ebe2797dfd1bce0417b0a73dca1945df6aceab0f33d61807464a82af","git_blob":"0e1741c32a770d82578ee8306daa698c18bb3b05"},"guard32/SELECTION.json":{"bytes":205426,"sha256":"16aac4ec29e42c0ea5e2493c1a54206813333bab869c3b1b4b6547ecb684a7aa","git_blob":"ffb6f4c218599a1a261cbb40a3eae13953fc1b63"},"guard32/FRESH_CACHE_MANIFEST.json":{"bytes":457641,"sha256":"1e1033862cc69ad11a4052ef40d40ebaa963c68f24e94b9d52b475051547922e","git_blob":"90d1819ba0557825a22879c1ff8801f979b912bd"},"guard30/original/ROOT_ADOPTION.json":{"bytes":23866,"sha256":"41c8fa2be339a3584fbf8e487045995c3098080ab7af73308dd40c4d236d4c8b","git_blob":"9e88f3b45ee895799b7a754704903a4db3cda52e"},"guard30/original/ROOT_OBSERVATION.json":{"bytes":251204,"sha256":"16bdc657eff7e61ded6d08208b01f20a1e41352837ce55c2ad043b064e7463e0","git_blob":"3e5919426c6b17ac1af068b72abbda81c82e9c14"},"guard30/original/ROOT_OBSERVER_INPUT.json":{"bytes":98400,"sha256":"568e9320c4ec8f59d166b259f3eba1b6a076e9381566b380c9f49372ad07dbb4","git_blob":"aeab216acd0bc963032754e077c02081be606f0c"},"guard30/original/ROOT_CUSTODY.json":{"bytes":13202,"sha256":"36b8ca3ce2c12fc553488dbe42e6b5b3098d369509b02e09a15a289079e7e69a","git_blob":"4cdf79954f7d8998a5d06c80d9fc4e2269ff8a43"}};
for(const r of idx.records){
 same("Selected Git tuple keys "+r.role,Object.keys(r.identity).sort(),["bytes","git_blob"]);
 test("Selected Git tuple types "+r.role,Number.isSafeInteger(r.identity.bytes)&&r.identity.bytes>=0&&typeof r.identity.git_blob==="string"&&/^[0-9a-f]{40}$/.test(r.identity.git_blob));
 const whole=wholeExpected[r.role];pin("Whole input "+r.role,whole);
 same("Index to whole input Git/size "+r.role,r.identity,{git_blob:whole.git_blob,bytes:whole.bytes});
 same("Whole original record "+r.role,H.pin(rawByRole[r.role]),whole);
 test("Original endpoint occurrences "+r.role,Array.isArray(r.endpoint_occurrences)&&r.endpoint_occurrences.length>0);
 docs[r.role]=JSON.parse(rawByRole[r.role]);recordByRole[r.role]={...r,identity:whole};
}
test("Whole selected original bytes",idx.records.reduce((n,r)=>n+r.identity.bytes,0)===2765319);
const manifest={},selection={},cache={},summaries=[],sourceRows=[],providerRows=[];
const zeroCounters=["dependency_compiler_invocations","restored_provider_compiler_invocations","prior_passed_type_audit_reexecutions","old_original_endpoint_requests","old_archive_downloads","new_external_archive_acquisitions","historical_registry_or_ledger_writes","affine_new_mathematical_or_full_type_credit","root361_new_full_public_type_audits"];
const providerZero=["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","old_archive_downloads","new_external_archive_acquisitions","historical_registry_or_ledger_writes","new_full_public_type_credit"];
for(const [n,count,providers,freshIndices] of [[30,14,47,[0,1]],[31,14,49,[0]],[32,17,50,[0,1,2,15]]]){
 const m=docs["guard"+n+"/MANIFEST.json"],s=docs["guard"+n+"/SELECTION.json"],c=docs["guard"+n+"/FRESH_CACHE_MANIFEST.json"];
 manifest[n]=m;selection[n]=s;cache[n]=c;
 test("Guard"+n+" manifest schema",m.schema==="P196_ORIGINAL_GUARD"+n+"_NATIVE_MANIFEST_V1");
 test("Guard"+n+" selection schema",s.schema==="P196_ORIGINAL_GUARD"+n+"_EXACT_SELECTION_V1");
 test("Guard"+n+" cache schema",c.schema==="P196_ORIGINAL_GUARD"+n+"_FRESH_CACHE_V1");
 test("Guard"+n+" prepared status retained",s.status===(n===32?"FIXED_SEVENTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY":"FIXED_FOURTEEN_SOURCES_DISABLED_UNTIL_ROOT_AUTHORITY"));
 same("Guard"+n+" whole selection pin",m.selection,recordByRole["guard"+n+"/SELECTION.json"].identity);
 const mm={...m},ss={...s};delete mm.schema;delete mm.selection;delete ss.schema;delete ss.status;
 same("Guard"+n+" exact manifest-selection payload",mm,ss);
 same("Guard"+n+" exact process resource contract",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});
 test("Guard"+n+" no separate official object checker",m.separate_official_object_checker===false);
 test("Guard"+n+" no automatic retry",m.automatic_retry_allowed===false);
 same("Guard"+n+" historical official toolchain",m.runtime,manifest[30].runtime);
 test("Guard"+n+" exact source count",m.build_order.length===count&&m.counts.new_guard_sources===count&&m.counts.source_processes_max===count&&m.counts.imported_type_audits_max===count);
 test("Guard"+n+" exact planned source bytes",m.build_order.reduce((a,r)=>a+r.source.bytes,0)===m.counts.source_bytes);
 test("Guard"+n+" exact planned driver bytes",m.build_order.reduce((a,r)=>a+r.public_type_audit.source.bytes,0)===m.counts.driver_bytes);
 test("Guard"+n+" exact planned public types",m.build_order.reduce((a,r)=>a+r.public_type_count,0)===m.counts.new_public_types);
 test("Guard"+n+" exact planned ordered source audits",m.build_order.reduce((a,r)=>a+r.audits.length,0)===m.counts.total_source_ordered_axioms);
 test("Guard"+n+" copied-provider count",m.counts.restored_qualified_objects===providers&&c.copied_dependency_count===providers&&c.prior_ready_object_count===providers&&c.restored_rows.length===providers&&c.saved_git_restored_rows.length===providers);
 test("Guard"+n+" required cone not global pool",typeof m.global_qualification_policy==="string"&&m.global_qualification_policy.includes("neither revokes")&&m.global_qualification_policy.includes("global"));
 test("Guard"+n+" empty generic cache rows",Array.isArray(c.rows)&&c.rows.length===0);
 same("Guard"+n+" exact fresh-object index domain",c.verified_new_guard_objects.map(r=>r.fresh.index),freshIndices);
 for(const k of zeroCounters)test("Guard"+n+" historical zero "+k,c[k]===0);
 test("Guard"+n+" preserved prior scopes",c.global_prior_qualification_scope_unchanged===true&&c.separately_restored_affine_objects===5);
 for(const r of c.restored_rows){
  test("Guard"+n+" prior status "+r.module,r.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"&&r.original_qualification_scope_unchanged===true);
  for(const k of providerZero)test("Guard"+n+" prior "+r.module+" zero "+k,r[k]===0);
  pin("Guard"+n+" prior source "+r.module,r.source);pin("Guard"+n+" prior object "+r.module,r.object);
  providerRows.push({guard:n,module:r.module,kind:r.kind,status:r.status,source:r.source,object:r.object,original_qualification_locator:r.original_qualification_locator,original_qualification_digest:r.original_qualification_digest,original_qualification_scope_unchanged:r.original_qualification_scope_unchanged,new_source_provider_type_or_official_replay_credit:0});
 }
 for(const [i,r] of m.build_order.entries()){
  test("Guard"+n+" ordered source index "+i,r.index===i&&r.new_subject_index===i&&r.role==="new_guard_source"&&r.status==="FRESH_NEW_SOURCE_UNCOMPILED");
  pin("Guard"+n+" source "+i,r.source);pin("Guard"+n+" imported type driver "+i,r.public_type_audit.source);
  test("Guard"+n+" planned type count "+i,Number.isSafeInteger(r.public_type_count)&&r.public_type_count>=0&&r.public_type_count===r.public_type_audit.public_type_count);
  same("Guard"+n+" ordered type/source audit names "+i,r.public_type_audit.audits,r.audits);
  test("Guard"+n+" one exact literal audit-name form "+i,r.literal_ordered_audits.every(a=>typeof a==="string"&&!a.includes("."))||r.literal_ordered_audits.every(a=>typeof a==="string"&&a.startsWith(r.audit_namespace+".")));
  same("Guard"+n+" literal namespaced audit names "+i,r.literal_ordered_audits.map(a=>a.includes(".")?a:r.audit_namespace+"."+a),r.audits);
  const f=c.verified_new_guard_objects.find(f=>f.fresh.index===i)||null;
  if(f){same("Guard"+n+" fresh source identity "+i,f.fresh.source,r.source);test("Guard"+n+" fresh module/origin "+i,f.module===r.module&&f.fresh.origin==="ORIGINAL_GUARD"+n+"_SOURCE_BUILD");pin("Guard"+n+" fresh object "+i,f.fresh.object);}
  sourceRows.push({guard:n,index:i,module:r.module,relative_source:r.relative_source,source:r.source,imports:r.imports,source_options:r.options,prepared_status:r.status,prepared_selection_status:s.status,prepared_peer_status:r.source_authority_binding.peer_status,prepared_source_authority:{author_api:r.author_api,independent_peer:r.independent_peer,binding:r.source_authority_binding},driver:{module:r.public_type_audit.module,relative_source:r.public_type_audit.relative_source,identity:r.public_type_audit.source,authority:r.driver_authority},planned_public_types:r.public_type_count,planned_literal_source_audits:r.literal_ordered_audits,planned_ordered_source_audits:r.audits,planned_ordered_type_audits:r.public_type_audit.audits,fresh_cache_entry:f,original_disposition:null,original_source_process_pass:null,original_imported_type_process_pass:null,original_full_public_types_verified:null,original_ordered_audits_verified:null,separate_official_object_checker:false,current_native_or_canonical_admission:false,evidence_basis:[]});
 }
 summaries.push({guard:n,selection_status:s.status,planned_counts:m.counts,limits:m.limits,toolchain:m.runtime,owner_freeze:m.owner_freeze,global_qualification_policy:m.global_qualification_policy,cache_fresh_indices:freshIndices,copied_provider_count:providers,copied_native_count:c.native_objects_copied,copied_external_named_audits_count:c.root361_objects_copied,separately_restored_affine_objects:c.separately_restored_affine_objects,copy_scope_unchanged:true,new_copied_provider_credit:0});
}
const a=docs["guard30/original/ROOT_ADOPTION.json"],o=docs["guard30/original/ROOT_OBSERVATION.json"],oi=docs["guard30/original/ROOT_OBSERVER_INPUT.json"],cu=docs["guard30/original/ROOT_CUSTODY.json"];
test("Guard30 exact original adoption status",a.status==="VERIFIED_ORIGINAL_PARTITION_TWO_SOURCE_AND_TYPE_ADMISSIONS");
test("Guard30 observer actual candidate status",o.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES");
test("Guard30 whole original custody status",cu.status==="COMPLETE_ORIGINAL_CAPTURE_NO_REACQUISITION");
same("Guard30 adopted original observer input",a.observer_input,recordByRole["guard30/original/ROOT_OBSERVER_INPUT.json"].identity);
same("Guard30 adopted original observer result",a.observer_result,recordByRole["guard30/original/ROOT_OBSERVATION.json"].identity);
same("Guard30 adopted original custody",a.custody,recordByRole["guard30/original/ROOT_CUSTODY.json"].identity);
same("Guard30 original cache identity",cu.cache,recordByRole["guard30/FRESH_CACHE_MANIFEST.json"].identity);
same("Guard30 origin observer/adoption",o.origin,a.origin);same("Guard30 original observer input origin",oi.origin,a.origin);
test("Guard30 original run/job/head fixed",a.origin.run_id===53075524330&&a.origin.job_id===164352865837&&a.origin.activation_commit==="5d1347138ddbf4a0eabe3f4e522377e8c97d5d99"&&a.origin.attempt===1);
test("Guard30 root custody claims complete original",a.origin.root_authenticated_original_custody===true&&a.origin.complete_output_inventory===true&&a.origin.original_endpoint_reacquisitions===0&&a.origin.original_run_reexecutions===0);
test("Guard30 no observer execution",Object.values(o.observer_actions).every(x=>x===0));
test("Guard30 original observer no findings",o.findings.length===0&&a.findings.length===0&&o.checks.every(x=>x.pass===true));
same("Guard30 exact original partition",o.individual_dispositions.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED",...Array(10).fill("EXPLICIT_UNINVOKED")]);
test("Guard30 final aggregate admissions",a.source_and_type_admissions.length===2&&a.rejected_sources.length===2&&a.uninvoked.length===10&&a.consumed.length===4&&a.original_provider_count===47&&a.provider_count_after_admission===49);
same("Guard30 qualified candidate/adoption rows",o.source_and_type_verified_candidates,a.source_and_type_admissions);
const memberMap=new Map(oi.members.map(x=>[x.path,x.pin]));
for(const d of o.individual_dispositions){
 const r=sourceRows.find(x=>x.guard===30&&x.index===d.index),p=manifest[30].build_order[d.index];
 same("Guard30 disposition source "+d.index,d.source,p.source);test("Guard30 disposition module "+d.index,d.module===p.module);
 for(const [role,identity] of Object.entries(d.evidence)){
  pin("Guard30 disposition evidence "+d.index+"/"+role,identity);
  test("Guard30 original input inventory membership "+d.index+"/"+role,oi.members.some(x=>stable(x.pin)===stable(identity)));
 }
 r.original_disposition=d.status;r.original_evidence=d.evidence;r.evidence_basis.push({record:recordByRole["guard30/original/ROOT_ADOPTION.json"].identity,path:d.status==="PASS"?["source_and_type_admissions",d.index]:d.status==="REJECTED"?["rejected_sources",d.index-2]:["uninvoked",d.index-4]},{record:recordByRole["guard30/original/ROOT_OBSERVATION.json"].identity,path:["individual_dispositions",d.index]});
 if(d.status==="PASS"){
  const q=a.source_and_type_admissions.find(x=>x.index===d.index);
  same("Guard30 admitted object cache "+d.index,q.object,r.fresh_cache_entry.fresh.object);
  same("Guard30 admitted driver "+d.index,q.driver,r.driver.identity);
  same("Guard30 admitted ordered source audits "+d.index,q.ordered_source_audits,p.audits);
  same("Guard30 admitted ordered type audits "+d.index,q.ordered_type_audits,p.public_type_audit.audits);
  test("Guard30 admitted full type count "+d.index,q.public_types===p.public_type_count);
  for(const kind of ["source","type"])test("Guard30 reported allowed-axiom checks "+d.index+"/"+kind,o.checks.some(x=>x.name===kind+" "+p.module+" allowed axioms"&&x.pass===true));
  r.original_source_process_pass=true;r.original_imported_type_process_pass=true;r.original_full_public_types_verified=q.public_types;r.original_ordered_audits_verified={source:q.ordered_source_audits,type:q.ordered_type_audits,allowed_axiom_check_reported_pass:true,exact_axiom_sets_not_separately_recovered:true};r.original_scope=q.scope;
 }else if(d.status==="REJECTED"){
  test("Guard30 observed source failure "+d.index,o.checks.some(x=>x.name==="Source failure never ready "+p.module&&x.pass===true));
  test("Guard30 rejection no type receipt "+d.index,!Object.hasOwn(d.evidence,"type_receipt"));
  r.original_source_process_pass=false;r.original_imported_type_process_pass=null;r.original_full_public_types_verified=0;r.original_ordered_audits_verified=null;r.original_scope="Original source entry rejected; no accepted theorem or full-type credit. Exact diagnostic text is outside the selected thirteen bodies.";
 }else{
  r.original_source_process_pass=null;r.original_imported_type_process_pass=null;r.original_full_public_types_verified=0;r.original_ordered_audits_verified=null;r.original_scope="Explicit original uninvoked marker; no failed attempt or source/type credit inferred.";
 }
 const consumed=a.consumed.find(x=>x.index===d.index)||null;
 if(consumed){same("Guard30 consumed source "+d.index,consumed.source,p.source);test("Guard30 no reentry "+d.index,consumed.reentry_allowed===false);}
 r.original_consumption=consumed;
}
test("Guard30 original accepted total15 types9 source audits",a.source_and_type_admissions.reduce((n,r)=>n+r.public_types,0)===15&&a.source_and_type_admissions.reduce((n,r)=>n+r.ordered_source_audits.length,0)===9);
test("Historical P196 open remains exact",a.global_status==="P196_OPEN");
const restored30=cache[31].adopted_guard30_restore_result;
same("Guard31 retained actual Guard30 adoption",restored30.original_adoption,recordByRole["guard30/original/ROOT_ADOPTION.json"].identity);
test("Guard31 exact original30 copied scope",restored30.status==="COMPLETE_EXACT_COPY_ONLY"&&restored30.new_source_provider_or_type_invocations===0&&restored30.copies.length===2&&restored30.counts.original_full_public_types_retained===15&&restored30.counts.original_ordered_source_audits_retained===9);
const restore31=cache[32].adopted_guard31_restore_result,copy31=restore31.copies[0],row31=sourceRows.find(r=>r.guard===31&&r.index===0);
test("Guard32 exact one copied Guard31 provider",restore31.status==="COMPLETE_EXACT_COPY_ONLY"&&restore31.new_source_provider_or_type_invocations===0&&restore31.copies.length===1&&copy31.kind==="ORIGINAL_GUARD31_SOURCE_AND_TYPES_PASS"&&copy31.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT"&&copy31.original_qualification_scope_unchanged===true);
same("Guard31 fresh source to later copy",copy31.source,row31.source);same("Guard31 fresh object to later copy",copy31.object,row31.fresh_cache_entry.fresh.object);
same("Guard31 copied driver",copy31.original_driver,row31.driver.identity);same("Guard31 copied ordered audits",copy31.original_ordered_audits,row31.planned_ordered_source_audits);
test("Guard31 copied13types11audits",copy31.original_public_types===13&&copy31.original_ordered_audits.length===11);
row31.original_disposition="ORIGINAL_SOURCE_AND_TYPES_PASS_RETAINED_BY_LATER_COPY_RECORD";
row31.original_source_process_pass=null;row31.original_imported_type_process_pass=null;
row31.retained_original_qualification={status:copy31.kind,public_types:copy31.original_public_types,ordered_audits:copy31.original_ordered_audits,driver:copy31.original_driver,original_qualification_locator:copy31.original_qualification_locator,original_qualified_receipt:copy31.original_qualified_receipt,qualification_scope_unchanged:true,original_adoption_body_read_in_this_slice:false};
row31.original_scope="Fresh object identified in Guard31 cache; later Guard32 copy explicitly retains original13 public types/11 ordered audits. Direct Guard31 original disposition/adoption bodies are not selected; copy performs zero new source/provider/type invocations.";
row31.evidence_basis.push({record:recordByRole["guard31/FRESH_CACHE_MANIFEST.json"].identity,path:["verified_new_guard_objects",0]},{record:recordByRole["guard32/FRESH_CACHE_MANIFEST.json"].identity,path:["adopted_guard31_restore_result","copies",0]});
for(const r of sourceRows.filter(r=>r.guard===31&&r.index>0)){
 r.original_disposition="NOT_CLOSED_BY_SELECTED_ORIGINAL_DISPOSITION_RECORD";
 r.original_scope="Selection and cache do not determine this source's complete terminal source/type disposition; absence from fresh-object cache is not a rejection or uninvoked proof.";
 const future=manifest[32].build_order.find(x=>x.module===r.module&&stable(x.source)===stable(r.source));
 if(future){r.later_preparation_only_claim={record:recordByRole["guard32/MANIFEST.json"].identity,path:["owner_freeze","source_status"],claim:"One of twelve exact reused identities described as actual31 explicitly uninvoked",matching_source_index:future.index,direct_original_disposition_read:false};}
 else r.later_preparation_only_claim={record:recordByRole["guard32/MANIFEST.json"].identity,path:["owner_freeze","source_status"],claim:"Fresh measured Lineage repair selected later; no terminal status reconstructed from that description",direct_original_disposition_read:false};
}
for(const r of sourceRows.filter(r=>r.guard===32)){
 r.original_disposition=r.fresh_cache_entry?"FRESH_OBJECT_CACHE_RECORD_ONLY":"NOT_CLOSED_BY_SELECTED_ORIGINAL_DISPOSITION_RECORD";
 r.original_scope=r.fresh_cache_entry?"Exact fresh source/object entry exists in original Guard32 cache. Full original source/type/axiom disposition and current admission are not established by this record alone.":"No fresh object entry in selected cache; no failed/uninvoked/type outcome inferred from absence.";
 r.evidence_basis.push({record:recordByRole["guard32/FRESH_CACHE_MANIFEST.json"].identity,path:["verified_new_guard_objects"],cache_entry_present:!!r.fresh_cache_entry});
}
const versionChains=[];
for(const module of [...new Set(sourceRows.map(r=>r.module))]){
 const rows=sourceRows.filter(r=>r.module===module);
 versionChains.push({module,entries:rows.map(r=>({guard:r.guard,index:r.index,source:r.source,driver:r.driver.identity,prepared_status:r.prepared_status,qualified_disposition:r.original_disposition})),changed_source_versions:[...new Set(rows.map(r=>r.source.git_blob))].length,driver_identity_count:[...new Set(rows.map(r=>r.driver.identity.git_blob))].length});
}
test("Complete forty-five selected source/version rows",sourceRows.length===45);
test("No current or separate-official credit anywhere",sourceRows.every(r=>r.current_native_or_canonical_admission===false&&r.separate_official_object_checker===false));
same("Guard30 rejected Growth is different from Guard31 successor",manifest[30].build_order[2].module,manifest[31].build_order[0].module);
test("Distinct Growth source versions with unchanged driver",manifest[30].build_order[2].source.git_blob!==manifest[31].build_order[0].source.git_blob&&stable(manifest[30].build_order[2].public_type_audit.source)===stable(manifest[31].build_order[0].public_type_audit.source));
test("Three distinct Lineage sources with same driver",new Set([manifest[30].build_order[3].source.git_blob,manifest[31].build_order[1].source.git_blob,manifest[32].build_order[0].source.git_blob]).size===3&&[manifest[31].build_order[1],manifest[32].build_order[0]].every(r=>stable(r.public_type_audit.source)===stable(manifest[30].build_order[3].public_type_audit.source)));
return {schema:"P196_FIXED176_GUARD30_32_BOUNDED_HISTORICAL_CLASSIFICATION_V1",status:"CLOSED_WITH_EXPLICIT_ORIGINAL_DISPOSITION_LIMITS",input_index:expectedIndex,read_record_count:13,read_record_bytes:2765319,selected_endpoint_occurrence_count:idx.records.reduce((n,r)=>n+r.endpoint_occurrences.length,0),read_records:idx.records.map(r=>recordByRole[r.role]),interval:idx.interval,source_row_count:sourceRows.length,original_partition30:{admitted:[0,1],rejected:[2,3],explicit_uninvoked:[4,5,6,7,8,9,10,11,12,13],original_run:a.origin,original_adoption:recordByRole["guard30/original/ROOT_ADOPTION.json"].identity,public_types:15,ordered_source_audits:9,prior_providers:47,post_admission_providers:49,qualification:a.qualification,global_status:a.global_status},guard_summaries:summaries,source_rows:sourceRows,source_version_chains:versionChains,copied_provider_rows:providerRows,copied_provider_qualification:o.prior_scope,original_custody30:{status:cu.status,qualification:cu.qualification,execution_facts:cu.execution_facts,actual_partition:cu.actual_partition},original_observer30:{identity:recordByRole["guard30/original/ROOT_OBSERVATION.json"].identity,reported_checks:o.checks.length,reported_all_pass:true,notes:o.notes,qualification:o.qualification},limits:["Only the13 selected immutable original bodies are read here; source/driver/theorem bodies and raw original stdout are linked, not newly compiled or independently re-audited.","Guard30 admission/observer/custody stages are distinct; custody's earlier pending-adoption wording is retained beside the later adoption.","Guard31 original source/type qualification is retained through the selected Guard32 copy result, not a newly read direct Guard31 adoption.","Guard31/32 cache absence does not imply failure or uninvoked status. Later prepared descriptions remain claims with their exact source/version joins.","The four Guard32 fresh-object records do not alone establish full type/audit/adoption results.","No separate official same-object checker exists in these selected contracts; no current native replay, canonical admission, routing, owner/schema admission, or global P196 conclusion is created.","Prior Guard29 rejection/preparation cuts and all changed source versions remain separate historical records.","Complete intermediate fixed176 occurrence inventory remains Recovery's separate version-ledger scope."],actions:{ordinary_immutable_record_reads:13,original_Actions_requests:0,Lean_or_Python_execution:0,ref_writes:0,adapter_edits:0},checks,check_count:checks.length};
};