function authenticateColumnNormalizationOriginal(x,H){
 const checks=[],norm=v=>v===null||typeof v!=="object"?v:Array.isArray(v)?v.map(norm):Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])),eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b)),ck=(name,pass,observed)=>checks.push({name,pass:!!pass,...(observed===undefined?{}:{observed})});
 const r=x.result,m=x.manifest,c=x.cfg,id=x.identity,t=x.terminal,base="/home/runner/work/_temp/p196-column-normalization-source-work",s=m.subjects[0],row=r.subjects[0],p=row.execution,e=x.envelope;
 ck("exact repository and current identity",id.repository==="taco-jpg/p196-algorithm"&&id.run_id===52187560724&&id.job_id===161379400113&&id.head_sha==="c339c8c635236466184f6742696c540da03b9f98");
 ck("terminal run exact head branch path attempt and success",t.run.id===id.run_id&&t.run.head_sha===id.head_sha&&t.run.head_branch===id.branch&&t.run.path===id.workflow_path&&t.run.run_attempt===1&&t.run.status==="completed"&&t.run.conclusion==="success");
 ck("terminal job exact original",t.job.id===id.job_id&&t.job.run_id===id.run_id&&t.job.status==="completed"&&t.job.conclusion==="success");
 for(const n of [3,4,5])ck("hosted mandatory step "+n,t.job.steps.find(z=>z.number===n)?.conclusion==="success");
 ck("one original request and parser session",id.original_log_requests===1&&id.parser_invocations===1&&x.parser.status==="COMPLETE");
 ck("exact log result and parser pins",eq(H.pin(x.log.raw),x.log.pin)&&eq(H.pin(x.resultRaw),x.resultPin)&&eq(H.pin(x.parserSource.raw),x.parserSource.pin));
 ck("three retained groups and zero artifact-only gaps",x.groups.groups.length===3&&x.groups.artifact_only.length===0&&x.outputs.length===3&&new Set(x.outputs.map(z=>z.kind)).size===3);
 ck("exact activation and ready inverses",eq(r.activation,{commit:id.head_sha,parent:x.activation.sole_parent,ready_only_inverse:true,run_attempt:1,run_id:String(id.run_id),stage:c.source_stage_commit,stage_tree:c.source_stage_tree,workflow_hash_only_inverse:true}));
 ck("exact result schema and success",r.schema==="p196-column-normalization-source-verification-result-v1"&&r.status==="COLUMN_NORMALIZATION_OFFICIAL_VERIFICATION_PASS");
 ck("one current successful source",r.official_subjects===1&&r.native_invocations===1&&r.subjects.length===1&&eq(r.successful_subjects,[s.module])&&eq(r.verified_original_cohort,[s.module]));
 ck("no accepted-source or proof replay",r.old_source_compiles===0&&r.old_proof_replays===0&&r.old_kernel_object_keys_recomputed===0);
 ck("no original artifact acquisition or adoption",r.original_actions_artifact_downloads===0&&r.canonical_acceptance===false&&r.ledger_changed===false);
 ck("fixed 1/2/3/14 scope",m.scope.subjects===1&&m.scope.original_dependencies===2&&m.scope.accepted191_dependencies===2&&m.scope.other_original_dependencies===0&&m.scope.total_modules===3&&m.scope.new_source_axiom_commands===14&&eq(c.scope,m.scope));
 ck("fixed35 gate and ready config",c.required_synthetic_tests===35&&m.required_synthetic_cases===35&&c.ready===true);
 ck("fixed subject limits",c.limits.per_subject_wall_seconds===1200&&c.limits.per_subject_address_space_bytes===6442450944&&c.limits.per_subject_threads===1&&c.limits.per_subject_file_bytes===67108864&&c.limits.per_subject_log_bytes===33554432);
 ck("bounded controller completion",Number.isFinite(r.controller_elapsed_seconds)&&r.controller_elapsed_seconds>0&&r.controller_elapsed_seconds<c.limits.controller_wall_minutes*60,r.controller_elapsed_seconds);
 ck("subject source and complete retained bytes",row.module===s.module&&row.source_git_blob===s.source.git_blob&&eq(row.source,s.source)&&eq(H.pin(x.source.raw),s.source)&&eq(x.source.pin,s.source));
 ck("unchanged source first invocation",row.prior_status==="NOT_INVOKED"&&row.source_changed===false&&row.status==="OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS"&&!("audit_error"in row)&&!("partial_object"in row));
 ck("successful original process",p.returncode===0&&p.termination===null);
 const path=s.module.replaceAll(".","/");
 ck("exact sole Lean command",eq(p.command,[base+"/toolchain/lean-4.19.0-linux/bin/lean","-j1","-o",base+"/new-lib/"+path+".olean",path+".lean"]));
 ck("process limits and elapsed",p.wall_limit_seconds===1200&&p.address_space_limit_bytes===6442450944&&p.elapsed_seconds>0&&p.elapsed_seconds<1200);
 for(const k of ["elapsed_seconds","user_seconds","system_seconds","peak_rss_kib"])ck("finite original cost "+k,Number.isFinite(p[k])&&p[k]>=0,p[k]);
 ck("RSS within address-space bound",p.peak_rss_kib*1024<6442450944);
 for(const kind of ["stdout","stderr"]){const out=x.outputs.find(z=>z.kind===kind);ck("full original "+kind+" pin",eq(H.pin(out.raw),out.pin)&&eq(out.pin,p[kind]));}
 const stdout=x.outputs.find(z=>z.kind==="stdout").raw,stderr=x.outputs.find(z=>z.kind==="stderr").raw;
 ck("empty original stderr",stderr==="");
 const selectors=[...x.source.raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(z=>z[1].startsWith("W20ScalarT240.")?z[1]:"W20ScalarT240.ColumnNormalization."+z[1]);
 ck("exact fourteen source audit selectors",selectors.length===14&&eq(selectors,s.axiom_commands));
 const lines=stdout.trimEnd().split("\n"),parsed=[];
 for(const line of lines){let z=/^'([^']+)' depends on axioms: \[(.*)\]$/.exec(line);if(z)parsed.push({declaration:z[1],axioms:z[2]?z[2].split(",").map(w=>w.trim()):[]});else{z=/^'([^']+)' does not depend on any axioms$/.exec(line);if(z)parsed.push({declaration:z[1],axioms:[]});}}
 ck("complete stdout contains exactly14 audit lines",lines.length===14&&parsed.length===14);
 ck("original audit order and full arrays",eq(parsed,row.axioms)&&eq(parsed.map(z=>z.declaration),selectors));
 for(let i=0;i<14;i++){ck("printed declaration "+i,row.axioms[i]?.declaration===selectors[i]);ck("permitted axioms "+i,Array.isArray(row.axioms[i]?.axioms)&&row.axioms[i].axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a)));}
 ck("no sorryAx or error diagnostics",!/\bsorryAx\b|\berror:|\bwarning:|\bpanic\b/i.test(stdout+stderr));
 ck("exact source import",eq([...x.source.raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(z=>z[1]),m.imports[s.module]));
 ck("exact envelope text identity",eq(H.pin(x.envelopeRaw),x.envelopePin));
 ck("envelope schema and same module source process",e.schema==="p196-cp114-original-official-object-v1"&&e.module===row.module&&eq(e.source,row.source)&&eq(e.execution,p));
 ck("same original object in result and envelope",eq(e.original_object,row.object)&&eq(row.retained_original_object,row.object)&&row.object.bytes>0&&row.object.bytes<=67108864&&/^[0-9a-f]{40}$/.test(row.object.git_blob)&&/^[0-9a-f]{64}$/.test(row.object.sha256));
 ck("envelope qualifications preserved",e.encoding==="gzip+base64"&&e.old_object_recompiled===false&&e.canonical_acceptance===false&&e.inherited_research_distribution_qualification_preserved===true);
 ck("exact compressed transport identity",x.compressed.pin.bytes===e.compressed_bytes&&x.compressed.pin.sha256===e.compressed_sha256&&x.compressed.data_base64===e.data&&x.transport.base64_decodes===1&&x.transport.raw_gzip_decodes===0);
 ck("full compressed base64 carrier retained",eq(H.pin(x.carrier.raw),x.carrier.pin)&&x.carrier.raw===e.data+"\n"&&x.carrier.status==="REMOTE_FULL_READBACK");
 ck("raw decode gate explicitly pending",x.compressed.raw_decode==="MANDATORY_PENDING");
 const f=r.foundation,b=m.foundation_bundle;
 ck("exact full foundation carrier",f.archive_bytes===b.archive.zip_bytes&&f.archive_sha256===b.archive.zip_sha256&&f.original_run_id===b.original_run_id&&f.retained_commit===b.retained_commit);
 ck("exact foundation inner stream",f.inner.bytes===b.inner.bytes&&f.inner.sha256===b.inner.sha256);
 ck("complete selected two original rows",eq(f.selected,b.selected)&&f.selected.length===2&&eq(f.selected.map(z=>z.module),m.original_order));
 ck("only selected foundation payloads inspected",f.inspection.selected_object_files===2&&f.inspection.inner_members_seen===b.cache_regular_members&&f.inspection.all_regular_members===b.cache_regular_members&&f.inspection.declared_regular_bytes===b.cache_regular_bytes&&f.inspection.unselected_payload_hashes_computed===0);
 ck("single bounded foundation decompression",f.new_scoped_inner_streams===1&&f.decompression.returncode===0&&f.decompression.termination===null&&f.decompression.wall_limit_seconds===300&&f.decompression.address_space_limit_bytes===2147483648);
 for(const k of ["old_proof_replays","old_source_compiles","old_kernel_object_keys_recomputed","original_actions_artifact_downloads"])ck("foundation no old operation "+k,f[k]===0);
 ck("foundation acceptance and ledger unchanged",f.old_acceptance_reclassified===false&&f.ledger_read_or_installed===false);
 ck("two originals exact restored count",r.restored_original_count===2&&r.restored_prior_official_success_count===0&&m.original_objects.length===0);
 for(let i=0;i<2;i++){const z=b.selected[i],text=x.originalSources[i];ck("original source pin "+z.module,H.pin(text.raw).sha256===z.source_sha256);ck("unchanged original qualification "+z.module,z.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY"&&eq(z,x.originalRows[i]));}
 const shared=r.shared_import_root;
 ck("exact shared root scope",shared.schema==="p196-cp114-shared-import-root-v1"&&shared.shared_root===base+"/import-lib"&&shared.original_imports===2&&shared.new_subject_destinations===1&&shared.links.length===3);
 ck("shared links do not reread mutate or compile originals",shared.original_payloads_modified===0&&shared.original_payloads_read===0&&shared.old_proof_replays===0&&shared.old_source_compiles===0);
 for(const [i,z] of shared.links.entries()){const mod=m.dependency_order[i],rel=mod.replaceAll(".","/")+".olean",old=i<2;ck("exact shared link "+mod,z.module===mod&&z.kind===(old?"retained-original":"new-subject-output")&&z.import_path===base+"/import-lib/"+rel&&z.resolved_path===base+(old?"/original-lib/":"/new-lib/")+rel);}
 const tc=r.toolchain;
 ck("official immutable Lean asset",tc.asset_id===c.toolchain.asset_id&&tc.bytes===c.toolchain.asset_bytes&&tc.url===c.toolchain.url&&tc.authentication==="official GitHub immutable asset ID and HTTPS release transport"&&tc.upstream_asset_digest===null);
 ck("observed official archive identity",tc.observed_archive_sha256==="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe");
 ck("exact Lean executable",eq(tc.executable,{bytes:8880,git_blob:"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d",sha256:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}));
 ck("exact Lean version",tc.version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)\n"&&eq(H.pin(tc.version),tc.version_process.stdout));
 ck("bounded authenticated version process",tc.version_process.returncode===0&&tc.version_process.termination===null&&tc.version_process.wall_limit_seconds===30&&eq(tc.version_process.command,[base+"/toolchain/lean-4.19.0-linux/bin/lean","--version"]));
 ck("complete toolchain members and bounded decompression",tc.unpacked_members===5066&&tc.unpacked_bytes===1672908404&&tc.decompression.returncode===0&&tc.decompression.termination===null&&tc.decompression.wall_limit_seconds===300&&tc.decompression.address_space_limit_bytes===2147483648);
 ck("historical dependencies not reclassified",tc.historical_research_dependencies_reauthenticated_as_compiled===false);
 const empty=r.reused_official_originals,old=r.authenticated_prior_official_originals,prior=m.prior_official;
 ck("historical basis exact full bytes",eq(H.pin(x.basis.raw),m.official_success_authentication_basis));
 ck("no research original selected",empty.schema==="p196-column-normalization-empty-selected-official-originals-v1"&&empty.status==="EMPTY_SELECTED_OFFICIAL_ORIGINAL_SET_AUTHENTICATED"&&empty.historical_originals_authenticated===4&&eq(empty.authentication_basis,m.official_success_authentication_basis)&&eq(empty.selected_modules,[])&&eq(empty.objects,[])&&eq(m.selected_official_modules,[]));
 ck("empty selection no recompilation replay adoption",empty.new_compile_count===0&&empty.proof_replay_count===0&&empty.canonical_acceptance===false&&empty.ledger_changed===false);
 ck("full historical four-source authentication retained",old.schema==="p196-cp114-four-official-originals-reuse-v1"&&old.status==="EXACT_FOUR_OFFICIAL_ORIGINALS_AUTHENTICATED"&&old.objects.length===4&&old.new_compile_count===0&&old.proof_replay_count===0&&old.canonical_acceptance===false&&old.ledger_changed===false);
 ck("historical result and authentication join",eq(old.current_result,prior.result)&&eq(old.current_authentication,prior.authentication)&&old.current_original_run_id===prior.third_run.run_id&&old.current_original_job_id===prior.third_run.job_id);
 for(const z of old.objects){const q=x.basis.value.original_objects.find(a=>a.module===z.module);ck("complete historical source object cost audit "+z.module,!!q&&eq(z.source,q.source)&&eq(z.object,q.object)&&eq(z.original_execution,q.original_execution)&&eq(z.printed_axioms,q.printed_axioms)&&z.recompiled===false&&z.proof_replayed===false);}
 ck("historical earlier pair retained",old.earlier_reuse.objects.length===2&&eq(old.earlier_reuse.objects,old.objects.slice(0,2))&&eq(old.earlier_reuse.authentication,prior.success_batches[0].authentication)&&eq(old.earlier_reuse.result,prior.success_batches[0].result));
 ck("separate current first-invocation and old UNKNOWN labels",r.original_labeled_local_outcome==="NOT_INVOKED"&&prior.original_labeled_local_outcome==="UNKNOWN");
 return {schema:"p196-column-normalization-original-authentication-comparison-v1",status:checks.every(z=>z.pass)?"ALL_PASS":"FAILED",passed:checks.filter(z=>z.pass).length,failed:checks.filter(z=>!z.pass).length,checks};
}
