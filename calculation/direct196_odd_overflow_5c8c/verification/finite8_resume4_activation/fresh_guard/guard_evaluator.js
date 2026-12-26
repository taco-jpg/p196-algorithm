function evaluateResume4Live(c,rs,d){
 const checks=[],collections=[],active=new Map();const ok=(name,v)=>{checks.push({name,passed:!!v});if(!v)throw Error(name);};
 for(const q of c.requests){const r=rs[q.key];ok("received "+q.key,!!r);if(q.key==="reserved_ref")ok("ordinary exact ref absent",r.isError===true&&r.structuredContent?.error_code==="NOT_FOUND"&&String(r.structuredContent?.error).includes("404"));else ok("successful "+q.key,!r.isError&&d[q.key]!==undefined);}
 ok("main commit",d.main_ref.ref==="refs/heads/main"&&d.main_ref.object.type==="commit"&&/^[0-9a-f]{40}$/.test(d.main_ref.object.sha));
 ok("exact primary",d.reservation.id===c.reservation_id&&d.reservation.body===c.reservation_body);
 ok("primary exact frozen pins",[c.candidate,c.tree,c.branch,c.manifest_sha256,c.policy_sha256].every(x=>d.reservation.body.includes(x)));
 ok("matching refs empty",Array.isArray(d.matching_refs)&&d.matching_refs.length===0);
 const k=d.candidate_commit;ok("candidate tree parent",k.sha===c.candidate&&k.commit.tree.sha===c.tree&&k.parents.length===1&&k.parents[0].sha===c.parent);
 ok("29 path Git map",k.files.length===c.files.length&&new Set(k.files.map(x=>x.filename)).size===c.files.length&&k.files.every(x=>c.files.some(y=>y.path===x.filename&&y.git_blob===x.sha&&y.status===x.status)));
 for(const q of c.requests){const z=d[q.key];if(!Array.isArray(z?.workflow_runs))continue;ok("complete collection "+q.key,Number.isInteger(z.total_count)&&z.workflow_runs.length===z.total_count&&new Set(z.workflow_runs.map(x=>x.id)).size===z.total_count);const live=z.workflow_runs.filter(x=>x.status!=="completed");collections.push({key:q.key,total:z.total_count,active:live.map(x=>x.id)});if(q.key.startsWith("repo_")){for(const r of live){const o=active.get(r.id);ok("active identity "+r.id,!o||o.head_sha===r.head_sha&&o.path===r.path&&o.head_branch===r.head_branch);active.set(r.id,r);}}else{ok("owned branch quiescent "+q.key,live.length===0);if(["candidate_runs","reserved_branch_runs"].includes(q.key))ok("zero "+q.key,z.total_count===0);}}
 for(const r of active.values()){const b=String(r.head_branch).toLowerCase();ok("no owned active "+r.id,!c.owned_paths.includes(r.path)&&b!==c.branch.toLowerCase()&&b!==c.legacy_branch.toLowerCase()&&!(b.startsWith("ci/direct196-")&&b.endsWith("-5c8c105226cc")));ok("immutable active workflow "+r.id,/^[0-9a-f]{40}$/.test(r.head_sha)&&/^\.github\/workflows\/[^/]+\.ya?ml$/.test(r.path));}
 for(const [key,id,path]of[["stage1",468610007,c.owned_paths[0]],["output",468639668,c.owned_paths[1]],["finite8",469628432,c.owned_paths[2]]]){const w=d[key+"_workflow"];ok("enabled owned workflow "+key,w.id===id&&w.path===path&&w.state==="active");}
 const e=c.compact_carrier,r=d.compact_carrier_run,j=d.compact_carrier_jobs,a=d.compact_carrier_artifacts;
 ok("successful original carrier run",r.id===e.run_id&&r.head_sha===e.source_commit&&r.run_attempt===1&&r.status==="completed"&&r.conclusion==="success");
 for(const[key,z,field]of[["carrier jobs",j,"jobs"],["carrier artifacts",a,"artifacts"],["original jobs",d.original_native_jobs,"jobs"],["original artifacts",d.original_native_artifacts,"artifacts"]])ok("complete "+key,z.total_count===z[field].length&&new Set(z[field].map(x=>x.id)).size===z.total_count);
 const cj=j.jobs.find(x=>x.id===e.job_id),ca=a.artifacts.find(x=>x.id===e.artifact_id);
 ok("successful original carrier job",cj&&cj.run_id===r.id&&cj.status==="completed"&&cj.conclusion==="success");
 ok("exact unexpired compact archive",ca&&ca.name===e.artifact_name&&ca.size_in_bytes===e.artifact_bytes&&ca.digest==="sha256:"+e.artifact_sha256&&ca.expired===false&&ca.workflow_run.id===r.id&&ca.workflow_run.head_sha===r.head_sha);
 const o=d.original_native_run,oj=d.original_native_jobs.jobs.find(x=>x.id===160817531430),oa=d.original_native_artifacts.artifacts.find(x=>x.id===17937093546);
 ok("old failed native run",o.id===52012378792&&o.head_sha==="dc2880adb7f49fa19465cca9f065972efcda562d"&&o.run_attempt===1&&o.status==="completed"&&o.conclusion==="failure");
 ok("old failed job",oj&&oj.run_id===o.id&&oj.status==="completed"&&oj.conclusion==="failure");
 ok("old archive identity",oa&&oa.size_in_bytes===457939498&&oa.digest==="sha256:2106e05d951ff8b67637b0eeceb17c347648206f946ede6b26e2c97a9e65906f"&&oa.workflow_run.id===o.id&&oa.workflow_run.head_sha===o.head_sha);
 const comments=d.ownership_comments.comments;ok("all-page unique ownership comments",Array.isArray(comments)&&new Set(comments.map(x=>x.id)).size===comments.length);ok("primary in ownership collection",comments.some(x=>x.id===c.reservation_id&&x.body===c.reservation_body));
 return{checks,collections,active_runs:[...active.values()],main:d.main_ref.object.sha,compact_carrier:{run:r.id,job:cj.id,artifact:ca.id,expired:ca.expired},original_native:{run:o.id,job:oj.id,artifact:oa.id,expired:oa.expired}};
}
