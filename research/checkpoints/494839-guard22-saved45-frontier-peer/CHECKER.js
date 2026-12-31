export function checkSavedGuard22(input, hashText){
  const canon=v=>v===null?"null":Array.isArray(v)?"["+v.map(canon).join(",")+"]":typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
  const eq=(a,b)=>canon(a)===canon(b),checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),p3=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
  const D=JSON.parse(input.descriptor),I=JSON.parse(input.inverse),C=JSON.parse(input.catalogue),doc=p=>JSON.parse(input.text[p.git_blob]);
  const B=doc(D.batch),K=doc(D.cache),N=doc(D.inventory),A=doc(D.root_adoption),O=doc(D.root_observation),U=doc(D.original_custody),OC=doc(D.original_carrier_catalog),T=doc(D.actual_retention_inventory),PD=doc(D.parent_provider_descriptor);
  const controls=Object.fromEntries(Object.entries(D.control_members).map(([k,v])=>[k,doc(v.pin)])),members=Object.fromEntries(N.members.map(r=>[r.path,r.pin]));
  ck("before parent helper exact",I.before_source===input.parent);
  ck("after current helper exact",I.after_source===input.helper);
  ck("exact parent full identity",eq(hashText(input.parent),I.parent));
  ck("exact current full identity",eq(hashText(input.helper),I.current));
  ck("exact22 sequential helper operations",I.operations.length===22);
  let f=I.before_source;
  for(let i=0;i<I.operations.length;i++){const o=I.operations[i];ck("forward region "+i,f.slice(o.offset,o.offset+o.before.length)===o.before);f=f.slice(0,o.offset)+o.after+f.slice(o.offset+o.before.length);}
  ck("complete helper forward",f===I.after_source);
  let r=I.after_source;
  for(let i=I.operations.length-1;i>=0;i--){const o=I.operations[i];ck("reverse region "+i,r.slice(o.offset,o.offset+o.after.length)===o.after);r=r.slice(0,o.offset)+o.before+r.slice(o.offset+o.after.length);}
  ck("complete helper reverse",r===I.before_source);
  ck("only current name/schema/count/description changes",I.operations.every(o=>!o.before.includes("\n")||o.name==="exact45 copied-provider counts"));
  ck("zero execution and network counters",["source_compiler_invocations","provider_compiler_invocations","imported_type_audit_invocations","original_endpoint_requests","old_archive_downloads","historical_registry_or_ledger_writes"].every(k=>D[k]===0));
  ck("no replay or retry authority",D.actual_source_compilations_allowed===false&&D.passed_type_replay_allowed===false&&D.automatic_retry_allowed===false&&D.separate_official_object_checker===false);
  ck("exact original20 run identity",eq(D.original_run,{run_id:53028590252,job_id:164199125001,head:"4a8ac11230a3486bb85a5d735cce43455bf9328b",stage:"ac8d0a09f0b4359f85fe0459cd90104714390694",attempt:1}));
  ck("original inventory complete176",N.schema==="P196_GUARD20_ROOT_ORIGINAL_LOG_MEMBER_INVENTORY_V1"&&N.status==="COMPLETE_ORIGINAL_CLOUD_STREAM_AND_EXPLICIT_PRIOR_OMISSION_INVENTORY"&&eq(N.counts,{emitted_original_files:126,omitted_prior_payloads:41,metadata_aliases:9,total_observer_members:176})&&N.members.length===176&&Object.keys(members).length===176&&N.artifact_zip_acquired===false);
  ck("exact original inventory batch/cache/catalogue/retention",eq(members["BATCH_RECEIPT.json"],D.batch)&&eq(members["FRESH_CACHE_MANIFEST.json"],D.cache)&&eq(members["prior_object_carriers/CARRIER_CATALOG.json"],D.original_carrier_catalog)&&eq(members["control_evidence/CLOUD_CARRIER_INVENTORY.json"],D.actual_retention_inventory));
  ck("original observed failure retains4 passes",U.original_run.status==="completed"&&U.original_run.conclusion==="failure"&&eq(U.original_inventory,D.inventory)&&eq(U.artifact,D.original_artifact));
  ck("original zip has not been reacquired",U.artifact.zip_acquired===false&&U.artifact.id===18355718725&&U.artifact.bytes===13239261&&U.artifact.sha256==="8ce5dcfb7be1fdbafc98535c53f76935a3c88d01ba71ac0d18369aeac821a4db");
  ck("original whole log retained",eq(U.original_decoded_log,N.original_log)&&U.evidence.decoded_files===126&&U.evidence.decoded_chunks===202&&U.evidence.decoded_bytes===3251563&&U.evidence.prior_omission_markers===41);
  ck("original custody zero reruns",["original_run_reexecutions","original_endpoint_reacquisitions","old_original_endpoint_requests","source_provider_type_reexecutions"].every(k=>U[k]===0));
  ck("original nine aliases match",N.byte_identical_metadata_aliases.length===9&&eq(N.byte_identical_metadata_aliases,U.byte_identical_metadata_aliases)&&N.byte_identical_metadata_aliases.every(x=>eq(members[x.path],members[x.original_path])&&eq(members[x.path],x.pin)));
  const originalRows=[...OC.rows].sort((a,b)=>a.path.localeCompare(b.path)).map(x=>({path:x.path,pin:x.pin}));
  ck("historical41 expected retained rows",OC.rows.length===41&&eq(OC.descriptor,D.parent_provider_descriptor)&&eq(T.expected,originalRows)&&eq(T.retained_and_omitted,originalRows)&&eq(T.missing,[])&&T.expected_count===41&&T.omitted_count===41&&T.omitted_payload_bytes===27821393);
  ck("original omission has actual evidence only",T.configured===true&&T.complete===true&&T.artifact_retention===true&&T.new_source_type_object_payloads_omitted===0&&T.source_or_provider_or_type_execution===0);
  ck("original41 markers exact",eq([...N.explicit_original_prior_omission_markers].sort((a,b)=>a.path.localeCompare(b.path)),originalRows.map(x=>({...x,artifact_bytes_retained:true,catalogue:D.original_carrier_catalog,reason:"EXACT_PRIOR_PROVIDER_DUPLICATE"}))));
  ck("Root20 complete adoption and observer joins",A.status==="FOUR_NEW_NATIVE_OBJECTS_AND_EXACT_IMPORTED_TYPES_ACCEPTED_TWO_WHOLE_SOURCE_REJECTIONS_PRESERVED"&&eq(A.custody,D.original_custody)&&eq(A.original_inventory,D.inventory)&&eq(A.batch,D.batch)&&eq(A.cache,D.cache)&&eq(A.observation,D.root_observation)&&eq(A.reader_qualification,D.reader_qualification)&&eq(A.observer,D.observer)&&eq(A.expected_plan,D.observer_plan)&&eq(A.observer_distinct_peer,D.observer_peer));
  ck("Root20 observer complete partition",O.status==="VERIFIED_ORIGINAL_PARTITION_ADOPTION_CANDIDATES"&&O.comparisons===867&&O.checks.length===867&&O.checks.every(x=>x.pass===true)&&eq(O.findings,[])&&O.complete_batch_and_cache_verified===true&&eq(O.adoptable_new_sources,A.accepted)&&eq(O.consumed_source_identities,A.consumed));
  for(const[k,item]of Object.entries(D.control_members))ck("control member "+k,eq(members[item.path],item.pin));
  const act=controls.activation,whole=act.whole_activation;
  ck("original activation exact",act.activation_commit===D.original_run.head&&act.stage_commit===D.original_run.stage&&act.run_id===D.original_run.run_id&&act.run_attempt===1);
  ck("original executed authority triple",eq(act.controller,D.original_controller)&&eq(whole.controller,D.original_controller)&&eq(act.authority,D.original_authority)&&eq(whole.authority,D.original_authority)&&eq(act.workflow,D.original_workflow)&&eq(whole.workflow,D.original_workflow));
  ck("original manifest/selection exact",eq(whole.manifest,D.original_manifest)&&eq(whole.selection,D.original_selection)&&eq(D.control_members.manifest.pin,D.original_manifest)&&eq(D.control_members.selection.pin,D.original_selection));
  ck("same official runtime/limits as executed21",eq(controls.manifest.runtime,input.runtime)&&eq(controls.manifest.limits,input.limits));
  ck("original six result partition",eq(B.results.map(x=>x.index),[0,1,2,3,4,5])&&eq(B.results.map(x=>x.status),["PASS","PASS","REJECTED","REJECTED","PASS","PASS"])&&eq(B.uninvoked,[]));
  ck("original exact source/type invocation counts",B.source_compiler_invocations===6&&B.new_guard_source_compiler_invocations===6&&B.imported_type_audit_compiler_invocations===4&&B.dependency_cache_compiler_invocations===0&&B.restored_provider_compiler_invocations===0&&B.prior_passed_type_audit_reexecutions===0);
  ck("original accepted/rejected/consumed indices",eq(A.accepted.map(x=>x.index),[0,1,4,5])&&eq(A.rejected.map(x=>x.index),[2,3])&&eq(A.consumed.map(x=>x.index),[0,1,2,3,4,5]));
  ck("original41plus4 cache identity",K.copied_dependency_count===41&&K.restored_rows.length===41&&K.native_restored_rows.length===20&&K.root361_restored_rows.length===21&&K.verified_new_guard_objects.length===4&&eq(K.rows,[])&&K.root361_new_full_public_type_audits===0&&K.omitted_qualified_objects===48);
  ck("original cache named scope partitions",eq(K.native_restored_rows,K.restored_rows.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS"))&&eq(K.root361_restored_rows,K.restored_rows.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS")));
  ck("original parent descriptor exact",eq(K.guard19_snapshot,D.parent_provider_descriptor)&&eq(PD.root_adoption,A.prior_scope.previous_original_adoption)&&PD.rows.length===41);
  ck("current unique45 topological index/order",D.rows.length===45&&D.provider_order.length===45&&new Set(D.provider_order).size===45&&eq(D.rows.map(x=>x.index),Array.from({length:45},(_,i)=>i))&&eq(D.rows.map(x=>x.module),D.provider_order));
  ck("current exact counts",eq(D.counts,{available_current:45,available_native:24,available_external:21,restored:45,native:24,external_original:21,object_bytes:38902688,native_object_bytes:29968016,external_object_bytes:8934672,compressed_carriers:1,raw_carriers:44,payload_bytes:29603065,new_full_public_type_credit:0,omitted_available_current:0,historical_qualified_omissions_retained:48}));
  ck("current object and payload sums",D.rows.reduce((s,x)=>s+x.object.bytes,0)===38902688&&D.rows.reduce((s,x)=>s+x.transport.payload.bytes,0)===29603065);
  ck("current24native21external scope",D.rows.filter(x=>x.kind==="ROOT361_ORIGINAL_NAMED_AUDITS").length===21&&D.rows.filter(x=>x.kind!=="ROOT361_ORIGINAL_NAMED_AUDITS").length===24);
  const expected=D.rows.map(x=>({module:x.module,source:x.source,object:x.object,kind:x.kind,path:x.transport.retained_path,pin:x.transport.payload,transport_kind:x.transport.kind,qualification_locator:x.qualification_locator,qualification_digest:x.qualification_digest,original_scope_unchanged:true,new_full_public_type_credit:0}));
  ck("new45 catalogue not runtime evidence",C.schema==="P196_GUARD22_EXACT_PRIOR_CARRIER_CATALOG_V1"&&C.status==="EXPECTED_ALLOWLIST_NOT_RUNTIME_EVIDENCE"&&eq(C.descriptor,input.descriptorPin)&&eq(C.rows,expected));
  ck("new45 catalogue exact counts",eq(C.counts,{providers:45,compressed:1,raw:44,object_bytes:38902688,payload_bytes:29603065}));
  const resolve=l=>{let x=doc(l.document);for(const k of l.path)x=x[k];return x;},ready=new Set(),allowedDocs=[D.cache.git_blob,D.root_adoption.git_blob,D.parent_provider_descriptor.git_blob];
  for(const row of D.rows){
    const name=row.module,s=resolve(row.snapshot_locator),q=resolve(row.qualification_locator);
    ck(name+" safe unique module and import order",/^P196(?:\.[A-Za-z_][A-Za-z0-9_]*)+$/.test(name)&&!ready.has(name)&&row.imports.every(n=>ready.has(n)||["Std","Lean"].includes(n)));
    ck(name+" immutable exact locators",allowedDocs.includes(row.snapshot_locator.document.git_blob)&&allowedDocs.includes(row.qualification_locator.document.git_blob));
    ck(name+" complete snapshot digest",eq(hashText(canon(s)),row.snapshot_digest));
    ck(name+" complete qualification digest",eq(hashText(canon(q)),row.qualification_digest));
    ck(name+" no new scope credit",row.original_scope_unchanged===true&&row.new_source_or_type_credit===0);
    if(row.kind==="ORIGINAL_GUARD20_SOURCE_AND_TYPES_PASS"){
      const target=controls.manifest.build_order.find(t=>t.module===name),result=B.results.find(t=>t.index===target.index);
      ck(name+" original Root acceptance",A.accepted.some(x=>eq(x,q))&&q.status==="ACTUAL_SOURCE_AND_IMPORTED_TYPES_PASS"&&eq(q.original_run,{run_id:D.original_run.run_id,job_id:D.original_run.job_id,head:D.original_run.head,attempt:1})&&eq(p3(q.source),row.source)&&eq(q.object,row.object));
      ck(name+" source and exact imported type PASS",result.status==="PASS"&&result.usable_fresh_object===true&&result.original.status==="PASS"&&result.original.exit_code===0&&result.original.adoptable_object===true&&eq(result.original.candidate_object,row.object)&&result.imported_type_audit.status==="PASS"&&result.imported_type_audit.exit_code===0&&eq(result.imported_type_audit.source,target.public_type_audit.source)&&result.imported_type_audit.public_type_count===target.public_type_count);
      ck(name+" exact fresh snapshot",eq(s,{module:name,fresh:{index:target.index,source:target.source,object:row.object,origin:"ORIGINAL_GUARD20_SOURCE_BUILD"}}));
      ck(name+" saved qualified/source/type receipts",eq(doc(q.evidence.qualified_receipt),result)&&eq(doc(q.evidence.source_receipt),result.original)&&eq(doc(q.evidence.type_receipt),result.imported_type_audit));
      for(const kind of ["source","type"]){
        const output=input.text[q.evidence[kind+"_stdout"].git_blob],reports=[];
        for(const m of output.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/gs))reports.push({declaration:m[1],axioms:m[2]===undefined?[]:m[2].split(",").map(x=>x.trim()).filter(Boolean)});
        const record=kind==="source"?result.original:result.imported_type_audit;
        ck(name+" original ordered "+kind+" audit bytes",eq(reports.map(x=>x.declaration),target.audits)&&!output.includes("sorryAx")&&eq(reports,record.printed_axioms)&&reports.every(x=>x.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
      }
    }else{
      const parent=resolve(row.parent_row_locator);
      ck(name+" parent complete row locator and digest",eq(row.parent_row_locator.document,D.parent_provider_descriptor)&&eq(hashText(canon(parent)),row.parent_row_digest));
      ck(name+" original copied qualification actual20",K.restored_rows.some(x=>eq(x,s))&&s.module===name&&eq(p3(s.source),row.source)&&eq(s.object,row.object)&&eq(q,s)&&s.status==="RESTORED_EXACT_PRIOR_QUALIFIED_OBJECT");
      ck(name+" parent source/object/import/scope unchanged",parent.module===name&&eq(parent.source,row.source)&&eq(parent.object,row.object)&&eq(parent.imports,row.imports)&&eq(parent.original_scope,row.original_scope));
      ck(name+" historical authority locator chain unchanged",eq(s.original_snapshot_locator,parent.snapshot_locator)&&eq(s.original_snapshot_digest,parent.snapshot_digest)&&eq(s.original_qualification_locator,parent.qualification_locator)&&eq(s.original_qualification_digest,parent.qualification_digest));
      ck(name+" original retained carrier and no extra credit",eq(s.retained_carrier,row.transport)&&s.original_qualification_scope_unchanged===true&&s.new_full_public_type_credit===0);
      ck(name+" native or original named scope exact",row.kind==="ROOT361_ORIGINAL_NAMED_AUDITS"?(K.root361_restored_rows.some(x=>eq(x,s))&&s.kind===parent.kind&&parent.kind===row.kind&&row.original_scope.no_compile===true&&row.original_scope.no_replay===true&&row.original_scope.full_public_type_audits_granted===0):(row.kind==="QUALIFIED_NATIVE_COPIED_IN_GUARD20"&&K.native_restored_rows.some(x=>eq(x,s))));
    }
    ck(name+" original physical carrier inventory pin",eq(row.transport.object,row.object)&&eq(members[row.guard20_member.path],row.guard20_member.pin)&&eq(row.guard20_member.pin,row.transport.payload));
    if(row.transport.kind==="EXACT_ZLIB_ORIGINAL_OBJECT"){
      const x=doc(row.transport.carrier_descriptor);
      ck(name+" sole bounded Foundation zlib carrier",name==="P196.Foundations.LychrelDigitSums"&&x.schema==="p196-exact-zlib-object-carrier-v1"&&x.algorithm===row.transport.algorithm&&x.algorithm==="zlib"&&eq(x.compressed,row.transport.payload)&&eq(x.object,row.object)&&row.object.bytes===13922984&&row.transport.retained_path==="prior_object_carriers/"+name+".olean.zlib");
    }else ck(name+" raw Git carrier exact",row.transport.kind==="EXACT_RAW_GIT_OBJECT"&&eq(row.transport.payload,row.object)&&row.transport.retained_path==="prior_object_carriers/"+name+".olean");
    ck(name+" payload fits unchanged Git reader",row.transport.payload.bytes<=8388608);
    ready.add(name);
  }
  ck("saved restore excludes all3 rank acquisitions",["P196.CarrySwitchGlobalRank","P196.CarrySwitchOriginalGlobalRank","P196.CarrySwitchGlobalRankTransport"].every(n=>!ready.has(n)));
  ck("saved restore supplies copy3 direct dependencies",ready.has("P196.CarrySwitchCofinalMaximal")&&ready.has("P196.CarrySwitchMaximalRuns"));
  ck("no execution/API/archive calls added",!/\b(?:subprocess|Popen|api_json|download|request)\(/.test(input.helper));
  return {schema:"P196_GUARD22_SAVED45_DISTINCT_COMPONENT_CHECKS_V1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
