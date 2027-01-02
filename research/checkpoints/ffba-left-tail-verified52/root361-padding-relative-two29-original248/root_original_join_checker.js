function verifyPaddingRelativeTwo29Joins(I,H){
 const {accepted:a,rejected:b,summary:s,artifacts,bindings,successes,admission,frames,catalog,manifest,decoded}=I;
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const rows=[],ck=(name,pass)=>{rows.push({name,pass:!!pass});if(!pass)throw Error(name);};
 ck("two original terminal rows",s.run_id==="53357398111"&&s.head==="6018ca7ab4b59f3033d6a4520f184e91e2746c00"&&s.targets.length===2);
 ck("accepted exact Padding source/object",a.source.git_blob==="60196cde0cdeaf59073778fbd640aa7ed87d8b27"&&a.object.git_blob==="d6cbd6d7413e94c9bd459bab66bc63fb58fb519b"&&a.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
 for(const[r,i]of[[a,0],[b,1]]){
  ck("source"+i+" exact full source",eq(H(r.exact_source_utf8),catalog.sources[i].source_identity)&&eq(r.source_after,r.source)&&eq(r.source,catalog.sources[i].source_identity));
  ck("source"+i+" complete original binding",eq(r.original_entry.binding,bindings.files[i].binding)&&eq(r.original_entry.binding_identity,bindings.files[i].content_identity)&&r.original_entry.commit===successes[i].original_response.structuredContent.commit_sha&&r.original_entry.readback_complete===true);
  ck("source"+i+" original create-only custody",successes[i].tool==="mcp__codex_apps__github_create_file"&&successes[i].original_response.isError===false&&successes[i].full_creation_commit.files.length===1&&successes[i].full_creation_commit.files[0].status==="added"&&successes[i].full_creation_commit.files[0].sha===bindings.files[i].content_identity.git_blob&&!Object.hasOwn(successes[i].arguments,"sha"));
  ck("source"+i+" exact actual admission",eq(r.original_entry.creation_authority.original_connector_record,admission.entries[i])&&r.original_entry.creation_authority.single_added_file_commit_verified===true);
  for(const name of["compile_carrier","final_carrier"]){const c=r[name],m=artifacts.artifacts.find(x=>x.id===c.artifact_id);ck("source"+i+" "+name+" actual metadata",m&&m.expired===false&&m.name===c.artifact_name&&m.size_in_bytes===c.outer_archive.bytes&&m.digest==="sha256:"+c.outer_archive.sha256&&m.workflow_run.id===53357398111&&m.workflow_run.head_sha===s.head);}
  ck("source"+i+" no provider recompile or replay",r.accepted_provider_compiles===0&&r.accepted_provider_replays===0&&r.provider_source_objects_unchanged===true);
  ck("source"+i+" unchanged official runtime",eq(r.runtime_integrity_before,r.runtime_integrity_after)&&r.runtime_integrity_before.lean_sha256===manifest.runtime.lean_binary_sha256);
  ck("source"+i+" exact once-only terminal row",s.targets[i].invocations===1&&s.targets[i].status===r.status&&eq(s.targets[i].source,r.source)&&eq(s.targets[i].blocked_by,[])&&r.original_entry.once_only_claim_remains_held_on_any_failure===true);
 }
 ck("Relative compile-only failure",b.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&b.verification_status===b.status&&b.invocations===1&&Object.keys(b.stages).length===1&&b.stages.compile.exit_code===1&&b.stages.compile.wall_timeout===false&&!b.object&&!b.imported_axiom_audit&&!b.imported_api_type_checks);
 const c=b.stages.compile;
 ck("complete measured Relative diagnostics",c.stdout===frames["target002-complete/target002-compile.stdout.txt"].raw&&eq(H(c.stdout),c.stdout_identity)&&c.stdout.includes(":284:4: error: unsolved goals")&&c.stdout.includes(":356:2: error: 'change' tactic failed"));
 ck("failed Relative not assigned proof credit",b.inline_axiom_audit.passed===false&&b.inline_axiom_audit.reports.every(x=>x.axioms.includes("sorryAx")));
 ck("all exact original frame descriptors and payloads",decoded.frames.length===45&&decoded.omissions.length===0&&decoded.frames.every(f=>f.descriptor.exact===true&&f.descriptor.redactions===0&&eq(H(f.text),f.identity)&&eq(f.identity,f.descriptor.published)&&eq(f.identity,f.descriptor.original)));
 ck("summary accounting preserves seven accepted theorem reports",s.verified_public_theorem_audits===7&&s.accepted_provider_compiles===0&&s.accepted_provider_replays===0&&s.repository_api_mutations===0&&s.canonical_new_mathematics_credit===0);
 return{schema:"P196_ROOT361_PADDING_RELATIVE_TWO29_JOIN_CHECKS_V1",rows,total:rows.length,failed:0};
}
