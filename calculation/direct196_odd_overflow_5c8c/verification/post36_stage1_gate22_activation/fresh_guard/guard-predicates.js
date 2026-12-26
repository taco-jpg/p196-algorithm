function validateInitialGuards(cfg, raws, data) {
  const checks=[], collections=[], activeMap=new Map();
  function need(label, ok, detail){checks.push({label,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(label);}
  for(const req of cfg.requests){
    const r=raws[req.key];need("received fresh "+req.key,!!r);
    if(req.key==="reserved_ref")need("ordinary exact reserved-ref absence",r.isError===true&&r.structuredContent?.error_code==="NOT_FOUND"&&String(r.structuredContent?.error_data?.status)==="404");
    else need("successful fresh "+req.key,r.isError!==true&&data[req.key]!==undefined);
  }
  need("current main commit",/^[a-f0-9]{40}$/.test(data.main_ref?.object?.sha||"")&&data.main_ref.ref==="refs/heads/main");
  need("candidate-bound primary reservation",data.reservation?.id===cfg.reservation_id&&data.reservation.body===cfg.reservation_body&&data.reservation.body.includes(cfg.candidate)&&data.reservation.body.includes(cfg.branch));
  need("matching refs complete and absent",Array.isArray(data.matching_refs)&&data.matching_refs.length===0);
  const c=data.candidate_commit;
  need("exact candidate actual tree parent",c.sha===cfg.candidate&&c.commit?.tree?.sha===cfg.tree&&c.parents?.length===1&&c.parents[0].sha===cfg.parent);
  need("exact candidate path/blob set",c.files?.length===cfg.files.length&&cfg.files.every(f=>c.files.some(x=>x.filename===f.path&&x.sha===f.git_blob&&x.status===f.status)));
  for(const req of cfg.requests){
    const j=data[req.key];if(!j||!Array.isArray(j.workflow_runs))continue;
    need("complete run collection "+req.key,Number.isSafeInteger(j.total_count)&&j.total_count>=0&&j.total_count===j.workflow_runs.length&&new Set(j.workflow_runs.map(x=>x.id)).size===j.total_count);
    const active=j.workflow_runs.filter(x=>x.status!=="completed");
    collections.push({key:req.key,total:j.total_count,active:active.map(x=>x.id)});
    if(!req.key.startsWith("repo_"))need("owned branch is quiescent "+req.key,active.length===0);
    if(req.key==="candidate_runs"||req.key==="reserved_branch_runs")need("zero "+req.key,j.total_count===0);
    if(req.key.startsWith("repo_"))for(const run of active){const old=activeMap.get(run.id);need("consistent active identity "+run.id,!old||(old.head_sha===run.head_sha&&old.head_branch===run.head_branch&&old.path===run.path));activeMap.set(run.id,run);}
  }
  for(const run of activeMap.values()){
    const ownedBranch=run.head_branch===cfg.branch||run.head_branch===cfg.legacy_branch||(/^ci\/direct196-/.test(run.head_branch||"")&&(run.head_branch||"").endsWith("-5c8c105226cc"));
    const ownedPath=cfg.owned_paths.includes((run.path||"").split("@")[0]);
    need("active run is not this owned branch/path "+run.id,!ownedBranch&&!ownedPath);
    need("active workflow has immutable source path "+run.id,/^[a-f0-9]{40}$/.test(run.head_sha||"")&&/^\.github\/workflows\/[^/]+\.ya?ml(?:@.*)?$/.test(run.path||""));
  }
  for(const [key,path]of [["native_workflow",cfg.native_path],["output_workflow",cfg.output_path]])need("workflow enabled "+key,data[key]?.state==="active"&&data[key].path===path);
  return{checks,collections,active_runs:[...activeMap.values()],main:data.main_ref.object.sha};
}

function staticWorkflowGroups(source) {
  const lines=source.split("\n"), groups=[];let declared=0;
  for(let i=0;i<lines.length;i++){
    const m=lines[i].match(/^(\s*)concurrency:\s*(.*?)\s*$/);if(!m)continue;declared++;
    const rest=m[2];let group;
    if(rest){if(/^[A-Za-z0-9_.:/-]+$/.test(rest))group=rest;else throw Error("nonliteral inline concurrency");}
    else{const indent=m[1].length;for(let j=i+1;j<lines.length;j++){if(!lines[j].trim()||lines[j].trimStart().startsWith("#"))continue;const current=lines[j].match(/^(\s*)/)[1].length;if(current<=indent)break;const g=lines[j].trim().match(/^group:\s*(.*?)\s*$/);if(g){if(group!==undefined)throw Error("duplicate concurrency group");group=g[1];}}}
    if(typeof group!=="string"||!group)throw Error("missing concurrency group");
    if((group.startsWith('"')&&group.endsWith('"'))||(group.startsWith("'")&&group.endsWith("'")))group=group.slice(1,-1);
    if(!/^[A-Za-z0-9_.:/-]+$/.test(group)||group.includes("${{"))throw Error("dynamic concurrency requires separate review");
    groups.push(group);
  }
  return{groups,declared,dynamic:false};
}
