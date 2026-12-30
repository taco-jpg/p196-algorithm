function authenticateGuard4Original(packet,H,C) {
  const checks=[],check=(name,pass)=>checks.push({name,pass:pass===true});
  const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
  const same=(a,b)=>stable(a)===stable(b);
  const r=packet.result,m=packet.manifest,cfg=packet.config,run=packet.run,job=packet.job;
  const head="f65e0d94057e94b089855a640183e38745634f94",prefix="/home/runner/work/_temp/p196-phase53-actual-guards-four-source-work",lean=prefix+"/toolchain/lean-4.19.0-linux/bin/lean";
  check("run exact original identity",run.id===52154390542&&run.run_attempt===1&&run.head_sha===head&&run.event==="push");
  check("run branch workflow",run.head_branch==="ci/494839-phase53-actual-guards-four-source-verification"&&run.workflow_id===470656969&&run.path===".github/workflows/p196_phase53_actual_guards_four_source_verification.yml");
  check("run job terminal failure",run.status==="completed"&&run.conclusion==="failure"&&job.status==="completed"&&job.conclusion==="failure");
  check("job exact original identity",job.id===161272573664&&job.run_id===run.id&&job.run_attempt===1&&job.head_sha===head);
  for(const name of ["Check out the exact activation and its two ancestors","Verify frozen files and run 35 synthetic controller cases","Preserve all receipts, complete logs and original new outputs"]){const s=job.steps.find(x=>x.name===name);check("observed successful step "+name,s?.status==="completed"&&s?.conclusion==="success");}
  check("observed original native step",job.steps.some(x=>x.name==="Restore25 exact original imports and verify four guard/context sources"&&x.status==="completed"&&x.conclusion==="failure"));
  check("full activation binding",same(r.activation,{commit:head,parent:"cc379a5ff2318d9639b5bd07690f768232b3ac5a",ready_only_inverse:true,run_attempt:1,run_id:"52154390542",stage:"1ebe35f04fee5d0a54536dccfa52aca659760b46",stage_tree:"b322e33e3e1c7cb8b69bee709707c4b2763e3fb7",workflow_hash_only_inverse:true}));
  check("current original result schema status",r.schema==="p196-phase53-actual-guards-four-source-verification-result-v1"&&r.status==="SUBJECT_FAILURES_PRESERVED");
  check("exact frozen scope",same(cfg.scope,m.scope)&&m.scope.subjects===4&&m.scope.original_dependencies===25&&m.scope.accepted191_dependencies===25&&m.scope.other_original_dependencies===0&&m.scope.total_modules===29&&m.scope.new_source_axiom_commands===18);
  check("mandatory fixed35",cfg.required_synthetic_tests===35&&m.required_synthetic_cases===35);
  check("complete restoration invocation counts",r.official_subjects===4&&r.restored_original_count===25&&r.restored_prior_official_success_count===0&&r.native_invocations===4);
  for(const k of ["old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])check("global zero "+k,r[k]===0);
  check("no canonical or ledger adoption",r.canonical_acceptance===false&&r.ledger_changed===false);
  check("controller bounded elapsed",Number.isFinite(r.controller_elapsed_seconds)&&r.controller_elapsed_seconds>=0&&r.controller_elapsed_seconds<=cfg.limits.controller_wall_minutes*60);
  check("exact three successful aggregate",same(r.successful_subjects,m.subjects.slice(1).map(x=>x.module))&&same(r.verified_original_cohort,r.successful_subjects));
  const b=m.foundation_bundle,f=r.foundation;
  check("foundation exact complete25 selected rows",same(f.selected,b.selected)&&f.selected.length===25);
  check("foundation immutable original archive",f.original_run_id===b.original_run_id&&f.retained_commit===b.retained_commit&&f.inner.bytes===b.inner.bytes&&f.inner.sha256===b.inner.sha256&&f.archive_bytes===b.archive.zip_bytes&&f.archive_sha256===b.archive.zip_sha256);
  check("foundation complete bounded inspection",f.inspection.all_regular_members===b.cache_regular_members&&f.inspection.declared_regular_bytes===b.cache_regular_bytes&&f.inspection.inner_members_seen===b.cache_regular_members&&f.inspection.selected_object_files===25&&f.inspection.unselected_payload_hashes_computed===0);
  check("foundation no replay reclassification",f.old_source_compiles===0&&f.old_proof_replays===0&&f.old_kernel_object_keys_recomputed===0&&f.original_actions_artifact_downloads===0&&f.old_acceptance_reclassified===false&&f.ledger_read_or_installed===false&&f.new_scoped_inner_streams===1);
  check("foundation bounded decompression",f.decompression.returncode===0&&f.decompression.termination===null&&f.decompression.elapsed_seconds>=0&&f.decompression.elapsed_seconds<=300&&f.decompression.wall_limit_seconds===300&&f.decompression.address_space_limit_bytes===2147483648);
  for(const row of b.selected)check("unchanged accepted191 qualification "+row.module,row.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY"&&row.object.bytes>0&&/^[a-f0-9]{64}$/.test(row.object.sha256)&&/^[a-f0-9]{64}$/.test(row.source_sha256));
  const t=r.toolchain;
  check("official Lean immutable asset",t.asset_id===250981932&&t.bytes===343842845&&t.url===cfg.toolchain.url&&t.authentication==="official GitHub immutable asset ID and HTTPS release transport");
  check("official archive exact observed digest",t.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
  check("official exact Lean version",t.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n");
  check("official exact Lean executable",same(t.executable,{bytes:8880,git_blob:"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",sha256:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}));
  for(const key of ["decompression","version_process"]){const p=t[key];check("toolchain bounded process "+key,p.returncode===0&&p.termination===null&&p.elapsed_seconds>=0&&p.elapsed_seconds<=p.wall_limit_seconds&&p.address_space_limit_bytes===2147483648);}
  check("exact compiler version command",same(t.version_process.command,[lean,"--version"]));
  check("historical research classification preserved",t.historical_research_dependencies_reauthenticated_as_compiled===false);
  const originals=[...b.selected,...m.original_objects],om=new Map(originals.map(x=>[x.module,x])),sm=new Map(m.subjects.map(x=>[x.module,x]));
  check("exact25 plus4 disjoint module union",originals.length===25&&om.size===25&&sm.size===4&&m.original_objects.length===0&&[...sm.keys()].every(x=>!om.has(x)));
  check("exact29 graph keys",same(Object.keys(m.imports).sort(),[...om.keys(),...sm.keys()].sort()));
  const order=m.dependency_order,positions=new Map(order.map((x,i)=>[x,i]));
  check("complete29 unique dependency order",order.length===29&&positions.size===29&&same([...positions.keys()].sort(),[...om.keys(),...sm.keys()].sort()));
  check("exact external Std",same(m.external,["Std"]));
  for(const [mod,imports]of Object.entries(m.imports))check("known topological imports "+mod,imports.every(x=>m.external.includes(x)||positions.has(x)&&positions.get(x)<positions.get(mod)));
  check("originals only depend on originals or Std",originals.every(s=>m.imports[s.module].every(x=>om.has(x)||m.external.includes(x))));
  const shared=r.shared_import_root;
  check("shared import root complete scope",shared.schema==="p196-cp114-shared-import-root-v1"&&shared.shared_root===prefix+"/import-lib"&&shared.original_imports===25&&shared.new_subject_destinations===4&&shared.links.length===29&&new Set(shared.links.map(x=>x.module)).size===29);
  for(const link of shared.links){const old=om.has(link.module),path=link.module.replaceAll(".","/")+".olean";check("shared exact link "+link.module,(old||sm.has(link.module))&&link.kind===(old?"retained-original":"new-subject-output")&&link.import_path===prefix+"/import-lib/"+path&&link.resolved_path===prefix+(old?"/original-lib/":"/new-lib/")+path);}
  for(const k of ["original_payloads_read","original_payloads_modified","old_source_compiles","old_proof_replays"])check("shared zero extra operation "+k,shared[k]===0);
  const prior=r.authenticated_prior_official_originals,selected=r.reused_official_originals;
  check("historical prior official exact pins",same(prior.current_result,m.prior_official.result)&&same(prior.current_authentication,m.prior_official.authentication));
  check("historical four originals not selected",prior.objects.length===4&&prior.new_compile_count===0&&prior.proof_replay_count===0&&prior.canonical_acceptance===false&&prior.ledger_changed===false&&same(selected.selected_modules,[])&&selected.objects.length===0&&selected.historical_originals_authenticated===4&&selected.new_compile_count===0&&selected.proof_replay_count===0);
  check("exact empty original selector",same(m.selected_official_modules,[])&&selected.status==="EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED"&&same(selected.authentication_basis,m.official_success_authentication_basis));
  check("original ordered four subjects",same(r.subjects.map(x=>x.module),m.subjects.map(x=>x.module)));
  const outputs=new Map(packet.outputs.map(x=>[x.module+"/"+x.kind,x]));
  check("exact11 unique retained groups",packet.outputs.length===11&&outputs.size===11&&packet.artifact_only.length===0);
  const accepted=[],envelopes=[];
  function audit(raw,names,module){
    let rest=raw;const rows=[];const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
    while(rest.trim()!==""){
      rest=rest.trimStart();const a=/^'([^'\r\n]+)' depends on axioms:\s*\[([^\]]*)\]\s*/.exec(rest),z=/^'([^'\r\n]+)' does not depend on any axioms\s*/.exec(rest),hit=a||z;
      if(!hit){check("complete audit syntax "+module,false);break;}
      const axioms=a?a[2].split(",").map(x=>x.trim()).filter(Boolean):[];
      check("allowed unique audit axioms "+module+" "+hit[1],axioms.every(x=>allowed.has(x))&&new Set(axioms).size===axioms.length);
      rows.push({declaration:hit[1],axioms});rest=rest.slice(hit[0].length);
    }
    check("complete planned audit names "+module,same(rows.map(x=>x.declaration),names)&&rest.trim()==="");
    return rows;
  }
  for(let i=0;i<4;i++){
    const row=r.subjects[i],s=m.subjects[i],text=packet.sources[i].raw,e=row.execution,pass=i>0;
    check("source exact full bytes "+s.module,same(H.pin(text),s.source)&&same(packet.sources[i].pin,s.source)&&same(row.source,s.source)&&row.source_git_blob===s.source.git_blob);
    check("source original uninvoked classification "+s.module,s.status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED"&&s.verification_kind==="CURRENT_SOURCE_FIRST_INVOCATION"&&row.prior_status==="NOT_INVOKED"&&row.source_changed===false);
    check("full source imports "+s.module,same([...text.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),s.imports)&&same(s.imports,m.imports[s.module]));
    const localPrints=[...text.matchAll(/^#print axioms ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    check("complete source print commands "+s.module,same(localPrints.map(n=>n.startsWith("W20ScalarT240.")?n:s.namespace+"."+n),s.axiom_commands));
    check("observed subject status "+s.module,row.status===(pass?"OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS":"OFFICIAL_COMPILE_FAILED"));
    check("exact compiler command "+s.module,same(e.command,[lean,"-j1","-o",prefix+"/new-lib/"+s.module.replaceAll(".","/")+".olean",s.module.replaceAll(".","/")+".lean"]));
    check("bounded complete process "+s.module,e.returncode===(pass?0:1)&&e.termination===null&&e.elapsed_seconds>0&&e.elapsed_seconds<=1200&&e.peak_rss_kib>0&&e.peak_rss_kib<=6291456&&e.user_seconds>=0&&e.system_seconds>=0);
    check("unchanged limits "+s.module,e.wall_limit_seconds===1200&&e.address_space_limit_bytes===6442450944&&cfg.limits.per_subject_wall_seconds===1200&&cfg.limits.per_subject_address_space_bytes===6442450944&&cfg.limits.per_subject_threads===1);
    for(const kind of ["stdout","stderr"]){
      const out=outputs.get(s.module+"/"+kind),desc=row.retained_log_copies.find(x=>x.kind===kind);
      check("whole original "+kind+" "+s.module,!!out&&same(H.pin(out.raw),e[kind])&&same(out.pin,e[kind]));
      check("exact retained "+kind+" "+s.module,!!desc&&desc.module===s.module&&desc.log_emitted===true&&desc.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&same(desc.whole,out?.pin)&&same(desc.part_pins,out?.part_pins));
    }
    const stdout=outputs.get(s.module+"/stdout").raw,stderr=outputs.get(s.module+"/stderr").raw;
    check("complete empty stderr "+s.module,stderr==="");
    check("actual subject prerequisites satisfied "+s.module,s.imports.filter(x=>sm.has(x)).every(x=>r.subjects.find(a=>a.module===x)?.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"));
    if(!pass){
      check("exact observed redundant-tactic failure",stdout.startsWith("P196/W20ScalarT240/Terminal22Selected16Phase53FourGuard.lean:55:32: error: no goals to be solved\n"));
      check("failed source has no accepted object or audit",["object","retained_original_object","partial_object","axioms"].every(k=>!Object.hasOwn(row,k)));
      continue;
    }
    check("successful stdout no errors warnings sorry",!/\berror:|\bwarning:|\bsorryAx\b/.test(stdout));
    const audited=audit(stdout,s.axiom_commands,s.module);
    check("original recorded audit exact "+s.module,same(audited,row.axioms));
    check("original complete object pin "+s.module,row.object.bytes>0&&row.object.bytes<=67108864&&/^[a-f0-9]{40}$/.test(row.object.git_blob)&&/^[a-f0-9]{64}$/.test(row.object.sha256)&&same(row.retained_original_object,row.object)&&!Object.hasOwn(row,"partial_object"));
    const out=outputs.get(s.module+"/original_object_envelope"),desc=row.retained_log_copies.find(x=>x.kind==="original_object_envelope"),env=JSON.parse(out.raw);
    check("whole envelope original retained descriptor "+s.module,same(H.pin(out.raw),out.pin)&&same(desc.whole,out.pin)&&same(desc.part_pins,out.part_pins)&&desc.log_emitted===true&&desc.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE");
    check("envelope exact field set "+s.module,same(Object.keys(env).sort(),["schema","module","source","original_object","encoding","compressed_bytes","compressed_sha256","data","execution","old_object_recompiled","canonical_acceptance","inherited_research_distribution_qualification_preserved"].sort()));
    check("envelope original producer identity "+s.module,env.schema==="p196-cp114-original-official-object-v1"&&env.module===s.module&&same(env.source,s.source)&&same(env.original_object,row.object)&&same(env.execution,e)&&env.old_object_recompiled===false&&env.canonical_acceptance===false&&env.inherited_research_distribution_qualification_preserved===true);
    check("envelope gzip plus canonical base64 bounds "+s.module,env.encoding==="gzip+base64"&&Number.isSafeInteger(env.compressed_bytes)&&env.compressed_bytes>0&&env.compressed_bytes<=16777216&&env.data.length===4*Math.ceil(env.compressed_bytes/3));
    const compressed=C.decode(env.data),cp=C.pinBytes(compressed);
    check("original compressed bytes identity "+s.module,cp.bytes===env.compressed_bytes&&cp.sha256===env.compressed_sha256&&C.encode(compressed)===env.data);
    envelopes.push({module:s.module,envelope:out.pin,compressed:cp,compressed_base64:env.data,source:s.source,raw_object:row.object,execution:e,printed_axioms:audited,raw_decoded:false,raw_identity_verified:false,installed:false,canonical_acceptance:false});
    accepted.push({module:s.module,source:s.source,object:row.object,execution:e,printed_axioms:audited,qualification:"OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",original_envelope:out.pin,compressed_original:cp,raw_decode_identity_before_install_required:true,canonical_acceptance:false});
  }
  check("independent Guard failure did not block three successors",accepted.length===3&&same(accepted.map(x=>x.module),m.subjects.slice(1).map(x=>x.module)));
  check("exact14 successful audits",accepted.reduce((n,x)=>n+x.printed_axioms.length,0)===14);
  check("Data intended zero prints",m.subjects[2].axiom_commands.length===0&&outputs.get(m.subjects[2].module+"/stdout").raw===""&&same(r.subjects[2].axioms,[]));
  check("Context only Carry and Data",same(m.imports[m.subjects[3].module],[m.subjects[2].module,m.subjects[1].module])&&!m.imports[m.subjects[3].module].includes(m.subjects[0].module));
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196.guard4.original_authentication.v1",status:failures.length?"AUTHENTICATION_FAILED_NO_ADOPTION":"AUTHENTICATED_ORIGINAL_3_PASS_1_FAIL_COMPRESSED_CUSTODY_RAW_PENDING",checks,checks_total:checks.length,checks_passed:checks.length-failures.length,failures,original_identity:packet.identity,result:packet.result_pin,restoration:packet.manifest_pin,ready_inputs:packet.config_pin,parser_receipt:packet.parser_receipt_pin,successful_subjects:accepted,failed_subjects:[r.subjects[0]],complete_subject_records:r.subjects,foundation_original_rows:b.selected,source_qualifications_preserved:true,original_job_log_requests:1,parser_factory_invocations:1,raw_gzip_decodes:0,raw_identity_verified:false,object_installations:0,new_original_objects:[],old_source_compiles:0,old_proof_replays:0,canonical_acceptance:false,ledger_adoption:false,compressed_envelopes:envelopes};
}
