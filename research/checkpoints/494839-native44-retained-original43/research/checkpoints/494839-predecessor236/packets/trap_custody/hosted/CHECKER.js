function authenticateTrap4Original(x,H){
 const norm=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])]));
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const r=x.result,m=x.manifest,c=x.cfg,t=x.terminal,id=x.identity,base="/home/runner/work/_temp/p196-incoming-trap-four-source-work",jobs=t.jobs.jobs,mods=m.subjects.map(s=>s.module);
 check("exact completed original run",t.run.id===52195781627&&t.run.head_sha===id.head_sha&&id.head_sha==="4af24ac7659fabb97cf1e932b6fe2c93fc2d01ad"&&t.run.run_attempt===1&&t.run.conclusion==="failure"&&t.run.status==="completed");
 check("exact sole completed job",jobs.length===1&&jobs[0].id===161405788481&&jobs[0].run_id===id.run_id&&jobs[0].conclusion==="failure"&&jobs[0].status==="completed");
 check("AST35 and retention succeeded; native step failed",[3,5].every(n=>jobs[0].steps.find(s=>s.number===n)?.conclusion==="success")&&jobs[0].steps.find(s=>s.number===4)?.conclusion==="failure");
 check("one original and one parser",id.original_log_requests===1&&id.parser_invocations===1&&x.parser.status==="COMPLETE"&&x.parser.groups===8);
 check("eight complete unique retained groups",x.outputs.length===8&&new Set(x.outputs.map(o=>o.module+"::"+o.kind)).size===8&&x.groups.artifact_only.length===0);
 check("activation exact ready/candidate/stage",eq(r.activation,{commit:id.head_sha,parent:"073d404ec3976f033832084574940784c33f2488",ready_only_inverse:true,run_attempt:1,run_id:String(id.run_id),stage:c.source_stage_commit,stage_tree:c.source_stage_tree,workflow_hash_only_inverse:true}));
 check("exact result schema and preserved failure status",r.schema==="p196-incoming-trap-four-source-verification-result-v1"&&r.status==="SUBJECT_FAILURES_PRESERVED");
 check("exact4/1/5/9 scope",m.scope.subjects===4&&m.scope.original_dependencies===1&&m.scope.total_modules===5&&m.scope.new_source_axiom_commands===9&&eq(c.scope,m.scope)&&c.required_synthetic_tests===35);
 check("three actual invocations",r.official_subjects===4&&r.native_invocations===3&&r.subjects.length===4);
 check("two exact successful modules",eq(r.successful_subjects,mods.slice(0,2).sort())&&eq(r.verified_original_cohort,mods.slice(0,2).sort()));
 check("no old compile proof or key replay",r.old_source_compiles===0&&r.old_proof_replays===0&&r.old_kernel_object_keys_recomputed===0);
 check("no old artifact download or ledger/canonical adoption",r.original_actions_artifact_downloads===0&&r.canonical_acceptance===false&&r.ledger_changed===false);
 check("bounded controller",r.controller_elapsed_seconds>0&&r.controller_elapsed_seconds<5400);
 check("two compressed transports and zero raw decodes",x.transport.status==="COMPLETE"&&x.transport.base64_decodes===2&&x.transport.raw_gzip_decodes===0);
 const audits=[],accepted=[];
 for(let i=0;i<4;i++){
  const s=m.subjects[i],z=r.subjects[i],out=x.outputs.filter(o=>o.module===s.module),tag=s.module;
  check("exact module and source pin "+tag,z.module===s.module&&z.source_git_blob===s.source.git_blob);
  check("exact historical first invocation "+tag,z.prior_status==="NOT_INVOKED"&&s.prior_status==="NOT_INVOKED");
  check("exact dependency header "+tag,eq(s.imports,m.imports[s.module])&&s.imports.every(d=>d==="P196.W20ScalarT240.Spec"||mods.indexOf(d)<i));
  if(i===3){check("blocked without invocation or retained object "+tag,z.status==="BLOCKED_BY_FAILED_SUBJECT"&&!z.execution&&!z.object&&!z.retained_original_object&&out.length===0&&eq(z.unmet_dependencies,[mods[2]]));continue;}
  const p=z.execution,path=s.module.replaceAll(".","/");
  check("whole source identity "+tag,eq(z.source,s.source)&&z.source_changed===false);
  check("exact compiler command "+tag,eq(p.command,[base+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",base+"/new-lib/"+path+".olean",path+".lean"]));
  check("fixed bounded process "+tag,p.wall_limit_seconds===1200&&p.address_space_limit_bytes===6442450944&&p.elapsed_seconds>0&&p.elapsed_seconds<1200&&p.peak_rss_kib>0&&p.peak_rss_kib*1024<=6442450944&&p.termination===null);
  check("exact retained kinds "+tag,eq(out.map(o=>o.kind),i<2?["stdout","stderr","original_object_envelope"]:["stdout","stderr"]));
  for(const o of out){check("whole retained bytes "+tag+" "+o.kind,eq(H.pin(o.raw),o.pin));const d=z.retained_log_copies.find(d=>d.kind===o.kind);check("descriptor join "+tag+" "+o.kind,d?.module===tag&&d?.log_emitted===true&&d?.status==="EXACT_RETAINED_TEXT_LOG_COPY_COMPLETE"&&eq(d.whole,o.pin));if(o.kind!=="original_object_envelope")check("original process log pin "+tag+" "+o.kind,eq(p[o.kind],o.pin));}
  const stdout=out.find(o=>o.kind==="stdout").raw,stderr=out.find(o=>o.kind==="stderr").raw;
  check("complete empty stderr "+tag,stderr==="");
  if(i===2){check("failed result not accepted "+tag,z.status==="OFFICIAL_COMPILE_FAILED"&&p.returncode===1&&!z.object&&!z.retained_original_object&&!z.axioms);check("observed rewrite and omega diagnostics preserved "+tag,stdout.includes(":36:8: error: tactic 'rewrite' failed")&&stdout.includes(":39:8: error: tactic 'rewrite' failed")&&stdout.includes(":63:40: error: omega")&&stdout.includes("sorryAx"));continue;}
  check("successful process and audit status "+tag,z.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&p.returncode===0&&!z.audit_error&&!z.partial_object);
  const printed=[...stdout.matchAll(/'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)/g)].map(v=>({declaration:v[1],axioms:v[2]===undefined?[]:v[2].split(",").map(a=>a.trim()).filter(Boolean)}));
  check("exact current printed names "+tag,eq(printed.map(v=>v.declaration),s.axiom_commands)&&eq(printed,z.axioms));
  check("allowed printed axioms only "+tag,printed.every(v=>v.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)))&&!stdout.includes("sorryAx")&&!/\.lean:\d+:\d+: error:/.test(stdout));
  check("exact raw object report "+tag,eq(z.object,z.retained_original_object)&&z.object.bytes>0&&z.object.bytes<=67108864&&/^[0-9a-f]{40}$/.test(z.object.git_blob)&&/^[0-9a-f]{64}$/.test(z.object.sha256));
  const e=out.find(o=>o.kind==="original_object_envelope").value,b=x.compressed[i];
  check("envelope source/process/object join "+tag,e.schema==="p196-cp114-original-official-object-v1"&&e.module===tag&&eq(e.source,s.source)&&eq(e.execution,p)&&eq(e.original_object,z.object));
  check("envelope historical qualifications "+tag,e.canonical_acceptance===false&&e.old_object_recompiled===false&&e.inherited_research_distribution_qualification_preserved===true);
  check("compressed bytes match original envelope "+tag,e.encoding==="gzip+base64"&&e.compressed_bytes===b.compressed.bytes&&e.compressed_sha256===b.compressed.sha256&&e.data===b.base64&&b.module===tag&&eq(b.raw_object,z.object)&&eq(b.source,s.source));
  check("raw decode mandatory before installation "+tag,b.raw_decode_and_identity_verification==="MANDATORY_PENDING_BEFORE_INSTALL");
  audits.push(...printed);accepted.push({module:tag,source:s.source,execution:p,printed_axioms:printed,object:z.object,original_envelope:out.find(o=>o.kind==="original_object_envelope").pin,compressed:b.compressed,raw_decode_and_identity_verification:"MANDATORY_PENDING_BEFORE_INSTALL"});
 }
 check("exact two accepted printed audits",audits.length===2);
 const f=r.foundation,b=m.foundation_bundle;
 check("one complete selected foundation row",eq(f.selected,b.selected)&&f.selected.length===1);
 check("foundation archive original identity",f.retained_commit===b.retained_commit&&f.original_run_id===b.original_run_id&&f.archive_bytes===b.archive.zip_bytes&&f.archive_sha256===b.archive.zip_sha256);
 check("foundation inner stream identity",f.inner.bytes===b.inner.bytes&&f.inner.sha256===b.inner.sha256);
 check("foundation bounded inspected counts",f.inspection.selected_object_files===1&&f.inspection.inner_members_seen===b.cache_regular_members&&f.inspection.all_regular_members===b.cache_regular_members&&f.inspection.declared_regular_bytes===b.cache_regular_bytes&&f.inspection.unselected_payload_hashes_computed===0);
 check("foundation decompression and no replay",f.decompression.returncode===0&&f.decompression.termination===null&&f.old_source_compiles===0&&f.old_proof_replays===0&&f.old_kernel_object_keys_recomputed===0&&f.ledger_read_or_installed===false&&f.old_acceptance_reclassified===false);
 check("no recent original selection",r.restored_original_count===1&&r.restored_prior_official_success_count===0&&eq(m.original_objects,[])&&eq(r.reused_official_originals.objects,[])&&eq(r.reused_official_originals.selected_modules,[])&&r.reused_official_originals.new_compile_count===0&&r.reused_official_originals.proof_replay_count===0&&eq(r.reused_official_originals.authentication_basis,c.official_success_authentication_basis));
 const sh=r.shared_import_root;
 check("exact shared import count",sh.links.length===5&&sh.original_imports===1&&sh.new_subject_destinations===4&&sh.original_payloads_modified===0&&sh.original_payloads_read===0&&sh.old_source_compiles===0&&sh.old_proof_replays===0);
 for(const q of sh.links){const old=q.module==="P196.W20ScalarT240.Spec",path=q.module.replaceAll(".","/")+".olean";check("exact shared link "+q.module,(old||mods.includes(q.module))&&q.import_path===base+"/import-lib/"+path&&q.resolved_path===base+(old?"/original-lib/":"/new-lib/")+path&&q.kind===(old?"retained-original":"new-subject-output"));}
 const tc=r.toolchain;
 check("exact official distribution identity",tc.asset_id===250981932&&tc.bytes===343842845&&tc.url===c.toolchain.url&&tc.authentication==="official GitHub immutable asset ID and HTTPS release transport"&&tc.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
 check("exact compiler identity",eq(tc.executable,{bytes:8880,git_blob:"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",sha256:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}));
 check("exact compiler version",tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&eq(H.pin(tc.version),tc.version_process.stdout)&&tc.version_process.returncode===0&&tc.version_process.termination===null);
 check("toolchain complete bounded extraction",tc.unpacked_members===5066&&tc.unpacked_bytes===1672908404&&tc.decompression.returncode===0&&tc.decompression.termination===null&&tc.historical_research_dependencies_reauthenticated_as_compiled===false);
 const failures=checks.filter(z=>!z.pass);return{status:failures.length?"AUTHENTICATION_REVIEW_REQUIRED":"AUTHENTICATED_ORIGINAL_TWO_PASS_ONE_FAILURE_ONE_BLOCKED",checks,checks_total:checks.length,checks_passed:checks.length-failures.length,failures,native_outcome:{invoked:3,passed:2,failed:1,blocked:1},accepted_source_results:accepted,printed_axioms:audits,failed_axiom_diagnostics_rejected:true,raw_gzip_decodes:0,canonical_acceptance:false,ledger_adoption:false};
}
