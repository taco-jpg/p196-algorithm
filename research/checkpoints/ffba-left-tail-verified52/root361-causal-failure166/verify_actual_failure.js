function verifyCausalFailure(I,H) {
 const checks=[];const ok=(name,p)=>{checks.push({name,pass:!!p});if(!p)throw Error(name);};
 const eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const id=s=>({...H.fileIdentity(s),git_blob:H.gitBlobSha(s)});
 const run=I.run,job=I.jobs.jobs[0],summary=JSON.parse(I.summary.raw),r=JSON.parse(I.receipt.raw),cat=I.catalog.data;
 ok("actual terminal run",run.id===53206568990&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="failure");
 ok("actual terminal job",I.jobs.total_count===1&&job.id===164765538791&&job.run_id===run.id&&job.run_attempt===1&&job.status==="completed"&&job.conclusion==="failure");
 ok("actual original head",run.head_sha==="c48d0824a86783bcaad5583a4ccbf4a35861e5ca"&&job.head_sha===run.head_sha&&summary.head===run.head_sha);
 ok("original terminal endpoint consumed once",I.endpoint.attempts===1&&I.endpoint.terminal===true&&I.endpoint.job===job.id);
 for(const k of ["log","summary","receipt"])ok("exact saved "+k,eq(id(I[k].raw),I[k].identity));
 ok("23 decoded evidence frames",I.frames.length===23&&new Set(I.frames.map(f=>f.label)).size===23);
 for(const f of I.frames)ok("frame identity "+f.label,eq(id(f.raw),f.identity));
 ok("exact terminal frame custody",I.frames.some(f=>f.raw===I.summary.raw&&f.label==="cohort/final-summary.json")&&I.frames.some(f=>f.raw===I.receipt.raw&&f.label==="target001-complete/receipt.json"));
 ok("four catalog rows retained",summary.targets.length===4&&cat.sources.length===4);
 const ledger=[];
 for(let i=0;i<4;i++){
  const t=summary.targets[i],s=cat.sources[i],c=I.creations[i],bid=c.binding_identity;
  ok("source tuple "+i,t.module===s.module&&eq(t.source,s.source_identity)&&eq(id(s.full_source_utf8),s.source_identity));
  ok("original binding tuple "+i,c.source_git_blob===s.source_identity.git_blob&&c.binding.source.git_blob===s.source_identity.git_blob&&c.binding.head===run.head_sha&&c.binding.run_id===String(run.id)&&c.binding.job_id===job.id);
  ok("original conditional creation "+i,c.full_creation_commit.sha===summary.root_bindings[s.source_identity.git_blob]&&c.full_creation_commit.files.length===1&&c.full_creation_commit.files[0].status==="added"&&c.full_creation_commit.files[0].sha===bid.git_blob&&c.full_creation_commit.files[0].filename===c.arguments.path);
  if(i===0){ok("source1 failed after one compiler entry",t.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&t.invocations===1&&t.original_entry.commit===c.full_creation_commit.sha&&eq(t.original_entry.binding_identity,bid));}
  else {ok("downstream zero native entry "+i,t.status==="UNENTERED_BLOCKED"&&t.invocations===0&&t.original_entry===null&&t.blocked_by.length===1&&t.blocked_by[0]===cat.sources[i-1].module);
   ok("no downstream stage evidence "+i,!I.frames.some(f=>f.label.startsWith("target00"+(i+1)+"-")));
   ledger.push({module:t.module,source:t.source,status:t.status,invocations:0,original_entry:null,blocked_by:t.blocked_by,original_root_binding:{creation_commit:c.full_creation_commit.sha,path:c.arguments.path,identity:bid,custody:I.creation_custodies[i].identity},terminal_summary:I.summary.identity,continuation_rule:"Retain original binding bytes and claim. Any future entry requires a separately reviewed zero-entry continuation and a fully verified repaired prerequisite. Do not recreate the global source-entry file."});
  }
 }
 const c=r.stages.compile;
 ok("receipt input source exact",r.exact_source_utf8===cat.sources[0].full_source_utf8&&eq(r.source,cat.sources[0].source_identity)&&eq(r.source_after,r.source));
 ok("only compile stage invoked",Object.keys(r.stages).join(",")==="compile"&&r.invocations===1&&c.process_created===true&&c.exit_code===1&&c.wall_timeout===false);
 ok("native Lean4.19 path",c.argv[0].endsWith("/lean-4.19.0-linux/bin/lean")&&c.argv.includes("-j1"));
 ok("full native stdout retained",eq(id(c.stdout),c.stdout_identity)&&I.frames.some(f=>f.label==="target001-complete/target001-compile.stdout.txt"&&f.raw===c.stdout));
 ok("full native stderr retained",c.stderr===""&&eq(id(c.stderr),c.stderr_identity));
 const errors=c.stdout.split("\n").filter(s=>s.includes(": error:"));
 ok("exact two elaboration errors",errors.length===2&&errors[0].endsWith(":194:54: error: unknown identifier 'he1'")&&errors[1].endsWith(":198:48: error: unknown identifier 'he0'"));
 ok("failed axiom reports rejected",r.inline_axiom_audit.passed===false&&r.inline_axiom_audit.reports.filter(x=>x.axioms.includes("sorryAx")).length===3);
 ok("no failed source adoption",r.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&r.verification_status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&summary.canonical_new_mathematics_credit===0&&summary.verified_public_theorem_audits===0);
 ok("no accepted proof replay",summary.accepted_provider_compiles===0&&summary.accepted_provider_replays===0&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0);
 ok("toolchain unchanged",JSON.stringify(r.runtime_integrity_before)===JSON.stringify(r.runtime_integrity_after)&&r.runtime_integrity_after.status==="EXACT");
 ok("original source and provider bytes unchanged",r.provider_source_objects_unchanged===true);
 for(const carrier of [r.compile_carrier,r.final_carrier,summary.final_evidence_carrier]){
  ok("exact published artifact "+carrier.artifact_id,I.artifacts.artifacts.some(a=>a.id===carrier.artifact_id&&a.name===carrier.artifact_name&&a.size_in_bytes===carrier.outer_archive.bytes&&!a.expired));
 }
 return {schema:"P196_CAUSAL_CURRENT12_TERMINAL_FAILURE_CHECKS_V1",status:"PASS",checks,check_count:checks.length,zero_entry_ledger:ledger,accepted_new_sources:[],failed_source:r.source,compiler_exit:c.exit_code,elapsed_seconds:c.elapsed_seconds};
}