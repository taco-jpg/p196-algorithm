function authenticateSmall11Original(packet,H){
const checks=[];const check=(name,pass)=>checks.push({name,pass:pass===true});
const stable=x=>Array.isArray(x)?"["+x.map(stable).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}":JSON.stringify(x);
const same=(x,y)=>stable(x)===stable(y), pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
const r=packet.result,m=packet.manifest,api=packet.recent_api,cfg=packet.config,run=packet.run,job=packet.job;
const prefix="/home/runner/work/_temp/p196-fresh18-eleven-source-work",lean=prefix+"/toolchain/lean-4.19.0-linux/bin/lean",expectedHead="bb40d53f2cdfb2bd7a350d42ca49bc969c49dbea";
check("original run",run.id===52132614268&&run.run_attempt===1&&run.head_sha===expectedHead&&run.event==="push");
check("original branch and workflow",run.head_branch==="ci/494839-fresh18-eleven-source-verification"&&run.workflow_id===470468711&&run.path===".github/workflows/p196_fresh18_eleven_source_verification.yml");
check("terminal failure retained",run.status==="completed"&&run.conclusion==="failure"&&job.status==="completed"&&job.conclusion==="failure");
check("job identity",job.id===161202774733&&job.run_id===run.id&&job.head_sha===expectedHead);
for(const name of ["Check out the exact activation and its two ancestors","Verify frozen files and run 37 synthetic controller cases","Preserve all receipts, complete logs and original new outputs"]){const s=job.steps.find(s=>s.name===name);check("successful job step "+name,s?.status==="completed"&&s?.conclusion==="success");}
check("native step original failure",job.steps.some(s=>s.name==="Restore31 exact original imports and verify eleven new Fresh18 sources"&&s.conclusion==="failure"));
check("activation full identity",same(r.activation,{commit:expectedHead,parent:"c81b9f734acaf3179cdaf064fbbb8733b00d41f0",ready_only_inverse:true,run_attempt:1,run_id:"52132614268",stage:"8aabb454a84635d1a0e01011fd20cf1678e9c497",stage_tree:"0087f16ae2b4c27d169fa3180a6f923f23258ed8",workflow_hash_only_inverse:true}));
check("result schema and status",r.schema==="p196-fresh18-eleven-source-verification-result-v1"&&r.status==="SUBJECT_FAILURES_PRESERVED");
check("fixed scope",same(cfg.scope,m.scope)&&m.scope.subjects===11&&m.scope.original_dependencies===31&&m.scope.total_modules===42&&m.scope.new_source_axiom_commands===38);
check("global original counts",r.official_subjects===11&&r.restored_original_count===31&&r.restored_prior_official_success_count===0&&r.restored_recent_original_success_count===5&&r.restored_late_original_success_count===1&&r.restored_legacy_qualified_original_count===2);
for(const k of ["old_source_compiles","old_proof_replays","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])check("global zero "+k,r[k]===0);
check("unadopted global boundary",r.canonical_acceptance===false&&r.ledger_changed===false);
check("finite controller duration",Number.isFinite(r.controller_elapsed_seconds)&&r.controller_elapsed_seconds>=0);
check("exact ordered subjects",same(r.subjects.map(x=>x.module),m.subjects.map(x=>x.module))&&new Set(r.subjects.map(x=>x.module)).size===11);
const f=r.foundation,b=m.foundation_bundle;
check("foundation full selected records",same(f.selected,b.selected)&&f.selected.length===23);
check("foundation original custody",f.original_run_id===b.original_run_id&&f.retained_commit===b.retained_commit&&f.inner.bytes===b.inner.bytes&&f.inner.sha256===b.inner.sha256);
check("foundation archive",f.archive_bytes===b.archive.zip_bytes&&f.archive_sha256===b.archive.zip_sha256);
check("foundation exact archive inspection",f.inspection.all_regular_members===b.cache_regular_members&&f.inspection.declared_regular_bytes===b.cache_regular_bytes&&f.inspection.inner_members_seen===b.cache_regular_members&&f.inspection.selected_object_files===23&&f.inspection.unselected_payload_hashes_computed===0);
check("foundation zero replay",f.old_source_compiles===0&&f.old_proof_replays===0&&f.old_kernel_object_keys_recomputed===0&&f.original_actions_artifact_downloads===0&&f.old_acceptance_reclassified===false&&f.ledger_read_or_installed===false&&f.new_scoped_inner_streams===1);
check("foundation decompression success",f.decompression.returncode===0&&f.decompression.termination===null&&f.decompression.elapsed_seconds<=300&&f.decompression.wall_limit_seconds===300);
const t=r.toolchain;
check("official Lean asset",t.asset_id===250981932&&t.bytes===343842845&&t.url==="https://github.com/leanprover/lean4/releases/download/v4.19.0/lean-4.19.0-linux.tar.zst");
check("official archive digest",t.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
check("exact Lean version",t.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n");
check("exact Lean executable",same(t.executable,{bytes:8880,git_blob:"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",sha256:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}));
for(const key of ["decompression","version_process"]){const p=t[key];check("toolchain bounded process "+key,p.returncode===0&&p.termination===null&&p.elapsed_seconds>=0&&p.elapsed_seconds<=p.wall_limit_seconds&&p.address_space_limit_bytes===2147483648);}
check("version process command",same(t.version_process.command,[lean,"--version"]));
check("toolchain inherited qualification",t.historical_research_dependencies_reauthenticated_as_compiled===false);


const originals=[...m.foundation_bundle.selected,...m.original_objects],originalMap=new Map(originals.map(x=>[x.module,x])),subjectMap=new Map(m.subjects.map(x=>[x.module,x]));
check("complete original and subject union",originals.length===31&&originalMap.size===31&&subjectMap.size===11&&[...subjectMap.keys()].every(x=>!originalMap.has(x)));
check("exact graph keys",same(Object.keys(m.imports).sort(),[...originalMap.keys(),...subjectMap.keys()].sort()));
for(const [module,imports] of Object.entries(m.imports))check("known imports "+module,imports.every(x=>x==="Std"||originalMap.has(x)||subjectMap.has(x)));
const shared=r.shared_import_root;
check("shared root exact scope",shared.schema==="p196-cp114-shared-import-root-v1"&&shared.shared_root===prefix+"/import-lib"&&shared.original_imports===31&&shared.new_subject_destinations===11&&shared.links.length===42&&new Set(shared.links.map(x=>x.module)).size===42);
for(const link of shared.links){const old=originalMap.has(link.module),path=link.module.replaceAll(".","/")+".olean";check("shared link "+link.module,(old||subjectMap.has(link.module))&&link.kind===(old?"retained-original":"new-subject-output")&&link.import_path===prefix+"/import-lib/"+path&&link.resolved_path===prefix+(old?"/original-lib/":"/new-lib/")+path);}
for(const k of ["original_payloads_read","original_payloads_modified","old_source_compiles","old_proof_replays"])check("shared zero "+k,shared[k]===0);
const recent=r.recent_originals;
check("recent API exact",same(recent.api,packet.recent_api_pin)&&same(recent.metadata_bindings,m.recent_metadata_bindings)&&same(recent.objects.map(x=>x.module),api.selected_modules));
check("recent bounded authenticated scope",recent.objects.length===5&&recent.historical_batch_subjects===10&&recent.selected_originals===5&&recent.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&recent.status==="ALL_FIVE_SELECTED_ORIGINAL_RAW_IDENTITIES_EXACT_BEFORE_INSTALL");
check("recent no replay or adoption",recent.new_compile_count===0&&recent.old_proof_replays===0&&recent.canonical_acceptance===false&&recent.ledger_adoption===false);
for(const obj of recent.objects){const expected=api.original_objects.find(x=>x.module===obj.module);check("recent selected row exists "+obj.module,!!expected);for(const key of ["source","object","transport","original_execution","printed_axioms"])check("recent "+key+" "+obj.module,same(obj[key],expected?.[key]));check("recent raw exact "+obj.module,obj.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL");}
const forward=r.official_forward_original;
check("official Forward current exact row",same(forward.original,recent.objects.find(x=>x.module==="P196.W20ScalarT240.ActualPrefixForward")));
check("official Forward binding and release",same(forward.binding,m.forward_official_provenance_binding)&&same(forward.independent_release,m.forward_official_provenance_review));
check("historical Forward full preservation",same(forward.historical_row,m.historical_forward_original_row)&&same(r.historical_forward_original_row,m.historical_forward_original_row));
check("official Forward identity before installation",forward.status==="OFFICIAL_PRODUCER_AND_IDENTICAL_RAW_OBJECT_VERIFIED_BEFORE_INSTALL"&&forward.automatic_downstream_adoption===false&&forward.canonical_acceptance===false&&forward.ledger_adoption===false);
const late=r.late_original,lateRow=originalMap.get("P196.W20ScalarT240.LatePrefixTransport");
for(const key of ["module","source","object","transport","original_execution","printed_axioms"])check("Late exact "+key,same(late[key],lateRow[key]));
check("Late metadata exact",same(late.metadata_bindings,m.late_metadata_bindings));
check("Late raw and historical boundary",late.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL"&&late.inherited_forward_qualification===m.prior_late_verification.inherited_forward_qualification&&late.old_source_compiles===0&&late.old_proof_replays===0&&late.canonical_acceptance===false&&late.ledger_adoption===false);
check("legacy exact count",r.legacy_qualified_originals.length===2);
for(const old of r.legacy_qualified_originals){check("legacy complete basis "+old.module,same(old.basis_record,originalMap.get(old.module)));check("legacy unchanged qualification "+old.module,old.official_producer_inferred===false&&old.qualification_changed===false&&old.raw_decode_and_identity_verification==="EXACT_BEFORE_INSTALL");}
check("legacy precise qualifiers",same(r.legacy_qualified_originals.map(x=>[x.module,x.basis_record.qualification]),[["P196.W20ScalarT240.ActualPrefixGuardedForward","QUALIFIED_LOCAL_PASS"],["P196.W20ScalarT240.PrefixTreeMembership","QUALIFIED_LOCAL_FIRST_PASS_INDEPENDENT_SOURCE_REVIEW_PENDING"]]));
const outputMap=new Map(packet.outputs.map(x=>[x.module+"/"+x.kind,x])),passedSet=new Set(),success=[],failedSubjects=[],blockedSubjects=[],envelopes=[];let invocations=0,totalPrints=0;
check("eleven unique retained groups",outputMap.size===11&&packet.outputs.length===11);


for(const spec of m.subjects){
 const s=r.subjects.find(x=>x.module===spec.module),module=spec.module,path=module.replaceAll(".","/"),unmet=spec.imports.filter(x=>subjectMap.has(x)&&!passedSet.has(x));
 check("subject original source pin "+module,s.source_git_blob===spec.source.git_blob&&s.prior_status==="NOT_INVOKED");
 if(s.status==="BLOCKED_BY_FAILED_SUBJECT"){
  check("blocked exact direct dependencies "+module,unmet.length>0&&same(s.unmet_dependencies,unmet));
  check("blocked no execution or accepted object "+module,!Object.hasOwn(s,"execution")&&!Object.hasOwn(s,"object")&&!Object.hasOwn(s,"axioms")&&!packet.outputs.some(x=>x.module===module));
  blockedSubjects.push({...s});continue;
 }
 invocations++;
 check("invoked dependencies all passed "+module,unmet.length===0);
 check("invoked full current source "+module,same(s.source,spec.source)&&s.source_changed===false);
 const e=s.execution;
 check("original bounded command "+module,same(e.command,[lean,"-j1","-o",prefix+"/new-lib/"+path+".olean",path+".lean"]));
 check("original source bounds "+module,e.wall_limit_seconds===1200&&e.address_space_limit_bytes===6442450944&&e.elapsed_seconds>=0&&e.elapsed_seconds<=1200&&Number.isFinite(e.elapsed_seconds)&&e.peak_rss_kib>0&&e.user_seconds>=0&&e.system_seconds>=0);
 check("original source completed "+module,e.termination===null&&Number.isInteger(e.returncode));
 for(const kind of ["stdout","stderr"]){const out=outputMap.get(module+"/"+kind),descriptor=s.retained_log_copies.find(x=>x.kind===kind);check("full "+kind+" identity "+module,!!out&&same(H.pin(out.raw),e[kind])&&same(out.pin,e[kind]));check("retained "+kind+" descriptor "+module,!!descriptor&&descriptor.module===module&&descriptor.log_emitted===true&&descriptor.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&same(descriptor.whole,out.pin)&&same(descriptor.part_pins,out.part_pins));}
 const stdout=outputMap.get(module+"/stdout").raw;
 if(s.status==="OFFICIAL_COMPILE_FAILED"){check("failed returncode and rejected audit "+module,e.returncode!==0&&!Object.hasOwn(s,"object")&&!Object.hasOwn(s,"axioms")&&!Object.hasOwn(s,"retained_original_object"));check("failed original diagnostic retained "+module,stdout.includes("error: unknown namespace 'JointChargeSupport'")&&stdout.includes("sorryAx"));failedSubjects.push({...s});continue;}
 check("successful status and process "+module,s.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&e.returncode===0);
 check("successful original raw declaration "+module,same(s.object,s.retained_original_object)&&s.object.bytes>0&&s.object.bytes<=67108864&&/^[0-9a-f]{40}$/.test(s.object.git_blob)&&/^[0-9a-f]{64}$/.test(s.object.sha256));
 const matches=[...stdout.matchAll(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)],audits=matches.map(x=>({declaration:x[1],axioms:x[2]===undefined?[]:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
 const remainder=stdout.replace(/'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g,"").trim();
 check("successful complete stdout grammar "+module,remainder===""&&!stdout.includes("sorryAx")&&!stdout.includes("error:"));
 check("successful exact declarations "+module,same(audits.map(x=>x.declaration),spec.axiom_commands)&&new Set(audits.map(x=>x.declaration)).size===audits.length);
 check("successful original audit equality "+module,same(audits,s.axioms));
 check("successful allowed axioms "+module,audits.every(x=>x.axioms.every(y=>["propext","Classical.choice","Quot.sound"].includes(y))));
 totalPrints+=audits.length;
 const out=outputMap.get(module+"/original_object_envelope"),desc=s.retained_log_copies.find(x=>x.kind==="original_object_envelope");
 check("successful envelope full text "+module,!!out&&same(H.pin(out.raw),out.pin)&&desc?.module===module&&desc?.log_emitted===true&&desc?.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&same(desc.whole,out.pin)&&same(desc.part_pins,out.part_pins));
 const env=JSON.parse(out.raw);
 check("envelope exact complete keys "+module,same(Object.keys(env).sort(),["canonical_acceptance","compressed_bytes","compressed_sha256","data","encoding","execution","inherited_research_distribution_qualification_preserved","module","old_object_recompiled","original_object","schema","source"].sort()));
 check("envelope original joins "+module,env.schema==="p196-cp114-original-official-object-v1"&&env.encoding==="gzip+base64"&&env.module===module&&same(env.execution,e)&&same(env.source,s.source)&&same(env.original_object,s.object));
 check("envelope qualifications "+module,env.old_object_recompiled===false&&env.inherited_research_distribution_qualification_preserved===true&&env.canonical_acceptance===false);
 check("envelope bounded compressed metadata "+module,Number.isInteger(env.compressed_bytes)&&env.compressed_bytes>0&&env.compressed_bytes<=67108864&&/^[0-9a-f]{64}$/.test(env.compressed_sha256)&&typeof env.data==="string"&&env.data.length===4*Math.ceil(env.compressed_bytes/3));
 envelopes.push({module,envelope:out.pin,compressed_bytes:env.compressed_bytes,compressed_sha256:env.compressed_sha256,base64:env.data,raw_object:s.object});
 success.push({module,source:s.source,object:s.object,execution:e,printed_axioms:audits,original_envelope:out.pin,qualification:"OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS",raw_decode_and_identity_verification:"MANDATORY_PENDING_BEFORE_NEW_INSTALL",canonical_acceptance:false,ledger_adoption:false});
 passedSet.add(module);
}
check("observed exact totals",invocations===4&&r.native_invocations===4&&success.length===3&&failedSubjects.length===1&&blockedSubjects.length===7&&totalPrints===8);
check("global success list exact",same([...passedSet].sort(),r.successful_subjects));
check("all selected print counts",m.subjects.reduce((n,x)=>n+x.axiom_commands.length,0)===38);
return {schema:"p196-small11-original-authentication-checks-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),success,failed_subjects:failedSubjects,blocked_subjects:blockedSubjects,envelopes,counts:{subjects:11,original_imports:31,source_invocations:invocations,successful:success.length,failed:failedSubjects.length,blocked:blockedSubjects.length,accepted_print_reports:totalPrints,retained_groups:packet.outputs.length},payload_decode_performed:false,raw_object_decode_performed:false,old_proof_replays:0,canonical_acceptance:false,ledger_adoption:false};
}
