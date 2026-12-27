function compareHead13OriginalMetadata(x){
  const checks=[],canon=v=>v===null||typeof v!=="object"?JSON.stringify(v):Array.isArray(v)?"["+v.map(canon).join(",")+"]":"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";
  const eq=(a,b)=>canon(a)===canon(b),ck=(name,pass)=>checks.push({name,pass:!!pass});
  const n=x.native33,r=n.result,a=n.auth,o=n.objects,p=n.publication;
  const rm=new Map(r.subjects.map(y=>[y.module,y])),am=new Map(a.successes.map(y=>[y.module,y])),om=new Map(o.objects.map(y=>[y.module,y]));
  ck("Native33 complete 33 outcomes",r.subjects.length===33&&rm.size===33);
  ck("Native33 historical14/6/13 statuses",r.subjects.filter(y=>y.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS").length===14&&r.subjects.filter(y=>y.status==="OFFICIAL_COMPILE_FAILED").length===6&&r.subjects.filter(y=>y.status==="BLOCKED_BY_FAILED_SUBJECT").length===13);
  ck("Native33 full authentication retained",a.checks.length===613&&a.checks.every(y=>y.pass));
  ck("Native33 original result identity",eq(a.result,n.pins.result)&&eq(o.original_result,n.pins.result)&&eq(p.original_result,n.pins.result));
  ck("Native33 original toolchain exact",eq(a.original_toolchain,r.toolchain));
  ck("Native33 full successful custody",am.size===14&&om.size===14);
  ck("Native33 rejected and blocked retained",a.rejected.length===6&&a.blocked.length===13);
  ck("Native33 publication exact",p.status==="EXACT_ORIGINAL_CUSTODY_PUBLISHED_RAW_REUSE_PENDING"&&p.commit===o.commit&&p.tree===o.tree&&p.sole_parent===o.sole_parent&&p.reference===o.proposed_reference);
  ck("Native33 historical pending locator unchanged",o.reference_publication==="PENDING_INDEPENDENT_PEER_AND_FRESH_ABSENT_REF_GUARD");
  ck("Native33 current publication explicitly separate",p.reference!==undefined&&p.required_before_reuse.includes("raw"));
  for(const y of a.successes){
    const s=rm.get(y.module),z=om.get(y.module);
    ck(y.module+" retained success status",s?.status===y.original_status&&y.original_status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
    ck(y.module+" full original process",eq(y.original_execution,s?.execution)&&eq(y.original_execution,z?.original_execution));
    ck(y.module+" exact source",eq(y.source,s?.source)&&eq(y.source,z?.source));
    ck(y.module+" exact raw object",eq(y.raw_object,s?.object)&&eq(y.raw_object,z?.raw_object));
    ck(y.module+" all printed axioms",eq(y.printed_axioms,s?.axioms)&&eq(y.printed_axioms,z?.printed_axioms));
    ck(y.module+" original stdout stderr",eq(y.stdout,s?.execution.stdout)&&eq(y.stderr,s?.execution.stderr));
    ck(y.module+" historical prior status",y.prior_status===s?.prior_status&&y.verification_kind===s?.verification_kind);
    ck(y.module+" exact compressed identity",eq(y.compressed,z?.compressed)&&eq(y.compressed,z?.transport.pin));
    ck(y.module+" published path and commit",z?.transport.retained_commit===p.commit&&z?.transport.retained_path.startsWith(p.owned_prefix+"/"));
    ck(y.module+" bounded raw gate outstanding",y.installed===false&&z?.installed===false&&y.raw_identity_verification==="REQUIRED_BEFORE_INSTALLATION_NOT_RUN_IN_THIS_INTAKE");
    ck(y.module+" no canonical or ledger adoption",y.canonical_acceptance===false&&y.ledger_adoption===false);
  }
  for(const row of x.selectedNative33){
    const s=rm.get(row.module),y=am.get(row.module),z=om.get(row.module);
    ck(row.module+" selected exact source",eq(row.source,s?.source));
    ck(row.module+" selected exact raw",eq(row.object,s?.object));
    ck(row.module+" selected full original process",eq(row.original_execution,y?.original_execution));
    ck(row.module+" selected full axiom reports",eq(row.printed_axioms,y?.printed_axioms));
    ck(row.module+" selected full toolchain",eq(row.original_toolchain,r.toolchain));
    ck(row.module+" selected historical Forward descriptor unchanged",eq(row.historical_qualified_forward_preserved,r.qualified_forward_original));
    ck(row.module+" selected committed gzip",eq(row.transport.pin,z?.transport.pin)&&row.transport.retained_commit===z?.transport.retained_commit&&row.transport.retained_path===z?.transport.retained_path);
    ck(row.module+" source never recompiled for metadata",row.new_compile_requested===false&&row.proof_replay_requested===false);
    ck(row.module+" raw verification still pending",row.raw_decode_status==="PENDING_REQUIRED_BEFORE_THIS_INSTALLATION"&&row.raw_verification_completed===false&&row.bounded_gzip_and_raw_verification_required===true);
  }
  const f=x.forward,fr=f.result.subjects[0],fo=f.objects.objects[0],record=f.proposal.current_official_original_row;
  ck("Forward single original outcome",f.result.subjects.length===1&&fr.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS");
  ck("Forward complete official source identity",eq(record.source,fr.source)&&eq(record.source,fo.source));
  ck("Forward exact same raw object",eq(record.object,fr.object)&&eq(record.object,fo.raw_object)&&eq(record.object,f.proposal.historical_original_row.object));
  ck("Forward exact original process",eq(record.original_execution,fr.execution)&&eq(record.original_execution,fo.original_execution));
  ck("Forward three full printed axioms",record.printed_axioms.length===3&&eq(record.printed_axioms,fr.axioms)&&eq(record.printed_axioms,fo.printed_axioms));
  ck("Forward exact gzip identity",eq(record.transport.pin,fo.compressed));
  ck("Forward root approved binding",f.release.status==="RELEASED_EXACT_CUSTODY_PUBLICATION_AND_IDENTICAL_OBJECT_PROVENANCE");
  ck("Forward exact published custody",f.publication.status==="PUBLISHED_EXACT_REFERENCE"&&f.publication.commit===record.transport.retained_commit);
  ck("Forward raw install pending",record.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
  ck("Forward history remains qualified",x.baseline.qualified_forward_original.official_acceptance===false&&x.baseline.qualified_forward_original.canonical_acceptance===false);
  ck("Forward no auto adoption",record.automatic_downstream_adoption===false&&record.canonical_acceptance===false&&record.ledger_adoption===false);
  return {schema:"p196-head13-original-metadata-comparison-v1",status:checks.every(y=>y.pass)?"PASS":"FAIL",check_count:checks.length,checks,scope:{selected_native33:2,selected_forward_official:1,complete_native33_outcomes:33,full_native33_successes:14,full_native33_failures:6,full_native33_blocked:13,full_forward_subjects:1},operations:{metadata_only:true,raw_object_reads:0,original_endpoint_calls:0,source_or_native_invocations:0,fixture_or_controller_invocations:0}};
}
