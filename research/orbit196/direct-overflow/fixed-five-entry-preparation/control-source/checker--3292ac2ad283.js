return function check(I,H){
 const tests=[],failed=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const need=(name,pass)=>{tests.push({name,pass:!!pass});if(!pass)failed.push(name);};
 for(const k of Object.keys(I.pins))need("pin "+k,eq(H.pin(I[k]),I.pins[k]));
 const P=JSON.parse(I.plan),D=JSON.parse(I.donorPlan),O=JSON.parse(I.outcome),V=JSON.parse(I.inverse),R=JSON.parse(I.donorReview),S=I.script,W=I.workflow;
 function transform(source,edits,reverse,label){let s=source;for(const[i,e]of(reverse?[...edits].reverse():edits).entries()){const a=reverse?e.after:e.before,b=reverse?e.before:e.after,count=s.split(a).length-1;need(label+" count "+i,count===e.count);s=s.split(a).join(b);}return s;}
 need("exact20script edits",V.script.length===20);need("exact3workflow edits",V.workflow.length===3);
 need("script forward whole",transform(I.donorScript,V.script,false,"SF")===S);
 need("script inverse whole",transform(S,V.script,true,"SI")===I.donorScript);
 need("workflow forward whole",transform(I.donorWorkflow,V.workflow,false,"WF")===W);
 need("workflow inverse whole",transform(W,V.workflow,true,"WI")===I.donorWorkflow);
 const C={};for(const m of S.matchAll(/^([A-Z_]+)=json\.loads\((.+)\)$/gm))C[m[1]]=JSON.parse(JSON.parse(m[2]));
 need("script exact selected plan",eq(C.PLAN_PIN,H.pin(I.plan)));
 for(const [a,b]of[["FIXED","fixed_sources"],["NATIVE_PROFILE","native_evidence_profile"],["ORIGINAL_PREFLIGHTS","original_preflights"],["WRITE_POLICY","write_policy"],["LIMITS","limits"],["IO_POLICY","io_policy"]])need("constant "+a,eq(C[a],P[b]));
 need("donor closed review",R.status==="PASS_FIXED_FIVE_ORIGINAL_BOUNDED_BLOB_PUBLICATION_REVIEW"&&R.failed===0&&eq(R.script,H.pin(I.donorScript))&&eq(R.workflow,H.pin(I.donorWorkflow))&&eq(R.plan,H.pin(I.donorPlan)));
 for(const k of ["write_policy","limits","io_policy"])need("literal donor "+k,eq(P[k],D[k])&&eq(P[k],R[k]||D[k]));
 const blocks=s=>Object.fromEntries([...s.matchAll(/^((?:def|class) [^\n]+\n(?:[ \t]+[^\n]*(?:\n|$)|[ \t]*\n)*)/gm)].map(m=>[m[1].split("\n")[0],m[1]]));
 const a=blocks(S),b=blocks(I.donorScript),changed=["def fixed_selectors():","def validate_native_controls(plan,verified,entered):","def validate_leaf(fixed,expected,verified,queue,plan,aggregate_qualified,prior_promotions):","def choose_and_bind(reader,items,plan):"];
 need("29 operational blocks",Object.keys(a).length===29&&Object.keys(b).length===29);
 for(const k of Object.keys(a))if(!changed.includes(k))need("literal operational "+k,a[k]===b[k]);
 need("only four profile/count blocks differ",Object.keys(a).filter(k=>a[k]!==b[k]).every(k=>changed.includes(k)));
 need("selected bounded plan",P.status==="ROOT_SELECTED_ORIGINAL_FIXED_FIVE_EVIDENCE"&&P.execution_authorized===true);
 need("exact current original run",P.original_artifact.run===O.run&&P.original_artifact.job===O.job&&P.original_artifact.head===O.head&&P.original_artifact.run_attempt===1&&P.original_artifact.conclusion==="failure");
 need("exact original archive",P.original_artifact.artifact===O.archive.id&&P.original_artifact.archive_bytes===O.archive.bytes&&P.original_artifact.archive_sha256===O.archive.sha256&&P.original_artifact.expected_file_count===776);
 need("exact outcome map",eq(P.actual_outcome_map,H.pin(I.outcome)));
 need("exact five source order",eq(P.fixed_sources.map(x=>x.source.git_blob),O.completion.source_order));
 need("exact four accepted original sources",eq(P.expected_qualified_sources,O.completion.accepted));
 need("partial original status preserved",P.expected_aggregate_status===O.completion.status&&P.expected_native_processes===17&&O.completion.native_processes===17);
 need("original provider zero",P.expected_provider_executions===0&&O.completion.provider_builds===0&&O.completion.provider_replays===0);
 need("failed41c remains consumed",P.original_current_failure.source==="41c82a15ae6e5b0bdd567f869f6c79fc9023b9d0"&&eq(P.original_current_failure.compile_log,O.original_failure)&&P.source_expectations[2].recorded_state==="FAILED_CONSUMED"&&!P.expected_qualified_sources.includes(P.original_current_failure.source));
 for(const row of P.source_expectations){
  for(const [key,suffix]of[["expected_report","/"+row.source+"/LEAN_VERIFICATION.json"],["expected_completion","/"+row.source+"/COMPLETION.json"],["expected_consumption","/local_first_entry_consumption/"+row.source+".json"]]){
   const d=O.diagnostics.find(x=>x.path.endsWith(suffix));need("original diagnostic "+row.source.slice(0,8)+" "+key,!!d&&row[key].git_blob===d.original.git_blob&&row[key].bytes===d.original.bytes&&row[key].sha256===d.original.sha256);
  }
  need("object derived only after verification "+row.source.slice(0,8),row.expected_object===null);
 }
 for(const [key,value]of Object.entries(C.KNOWN_NATIVE_CODE))need("exact original native control "+key,eq(value,P.native_controls[key].pin)&&C.NATIVE_PATHS[key]===P.native_controls[key].path);
 need("88/191 current context",P.original_context.initial_providers===88&&P.original_context.initial_context_files===191&&P.original_context.runtime_files===1497);
 need("50 original preflights",eq(P.original_preflights.map(x=>x.count),[14,8,18,10]));
 need("old85/185/16 operational checks absent",!S.slice(32000).split("\n").some(l=>/==\s*85\b|==\s*185\b|counts.*16\]/.test(l)));
 need("fixed write endpoint",P.write_policy.endpoint==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"&&P.write_policy.other_git_writes===0&&P.write_policy.maximum_post_attempts_including_manifest===99);
 need("no new executions or log reads",["job_log_requests","compiler_calls","provider_calls","runtime_calls","test_calls","target_calls"].every(k=>P.io_policy[k]===0)&&P.io_policy.original_artifact_download_requests===1&&!P.io_policy.automatic_retry);
 need("workflow bootstrap exact script",W.includes(JSON.stringify(H.pin(I.script)))&&W.includes("run: python3 -B publish_original_blobs.py "+H.pin(I.script).git_blob));
 need("one activation path",W.includes("research/checkpoints/root972-fixed-five3-evidence-publish1/ACTIVATE.json")&&W.includes("cancel-in-progress: false")&&W.includes("if: github.run_attempt == 1"));
 need("independent peer exact guard remains",a["def guard():"]===b["def guard():"]&&a["def guard():"].includes('peer["status"]=="PASS_FIXED_FIVE_ORIGINAL_BOUNDED_BLOB_PUBLICATION_REVIEW"'));
 return {schema:"P196_QUEUE3_COPY_ONLY_DISTINCT_DELTA_RESULT_V1",status:failed.length?"FINDINGS_OPEN":"PASS_FIXED_FIVE_ORIGINAL_BOUNDED_BLOB_PUBLICATION_REVIEW",passed:tests.filter(x=>x.pass).length,failed:failed.length,failures:failed,checks:tests,scope:{python_execution:false,native_calls:0,archive_requests:0,job_log_requests:0,ref_actions:0}};
};