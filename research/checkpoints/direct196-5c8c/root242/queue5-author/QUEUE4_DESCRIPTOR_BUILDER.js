"use strict";
return function buildQueue4Descriptors(I, H) {
  const selection = JSON.parse(I.selection.body);
  const manifest = JSON.parse(I.manifest.body);
  const order = selection.targets.map(t => t.source.git_blob);
  const expectedOrder = ["58c3e67027b8d8d69b2b145c344c428b8ad236c1",
    "f9f5620e824293c164cfd44d2a981e62059ddefd",
    "aaa7ab06133679fb256099f5fc4a21eb1324c5bd",
    "16422e69f0822a7499c2984e4151aedc07a31d27",
    "e4d955538e00b1e4865aab7ea369b4d3a8fc05b7"];
  const need = (ok, message) => { if (!ok) throw Error(message); };
  const samePin = (a,b) => ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  need(JSON.stringify(order)===JSON.stringify(expectedOrder), "Wrong original selection");
  need(manifest.original_run===53045501257 && manifest.original_job===164255015286 &&
    manifest.original_head==="e4d515e3025b956bf1b2d60311b1c75580bb76bd" &&
    manifest.publication_run===53050776724, "Wrong original or recovery publication");
  const custody = JSON.parse(I.custody.body);
  need(custody.publication_run===53050776724 && custody.publication_job===164272356816,
    "Wrong custody publication");
  const files = {}, descriptors = {};
  function add(path, a) {
    need(a && typeof a.body==="string" && samePin(H.pin(a.body),a.pin),
      "Missing or changed original text: "+path);
    need(!files[path] || samePin(files[path].pin,a.pin), "Conflicting path: "+path);
    files[path]=a;
    return {path,pin:a.pin};
  }
  const sharedNames = {publication_manifest:"PUBLICATION_MANIFEST.json",
    custody_adoption:"CUSTODY_ADOPTION.json", queue_ready:"QUEUE_READY.json",
    queue_started:"QUEUE_STARTED.json", queue_result:"QUEUE_RESULT.json",
    queue_completion:"QUEUE_COMPLETION.json", config:"CONFIG.json",
    adapter:"ADAPTER.py", guard:"GUARD.json", selection:"SELECTION.json",
    provider_plan:"PROVIDER_PLAN.json"};
  const shared = {publication_manifest:I.manifest,custody_adoption:I.custody,
    selection:I.selection,config:I.config,adapter:I.adapter,guard:I.guard,
    provider_plan:I.provider_plan};
  for (const role of ["queue_ready","queue_started","queue_result","queue_completion"])
    shared[role]=I.evidence[role];
  const common = {};
  for (const [role,name] of Object.entries(sharedNames))
    common[role]=add("inputs/queue4_original/"+name,shared[role]);
  const leafNames = {source:"SOURCE.lean.txt",audit:"FULL.lean.txt",
    imported_axiom:"IMPORTED.lean.txt",plan:"PLAN.json",target:"TARGET.json",
    report:"REPORT.json",completion:"COMPLETION.json",
    source_consumption:"SOURCE_CONSUMPTION.json",ready:"READY.json",
    promotion:"PROMOTION.json",stage_compile:"stage_compile.log",
    stage_default_replay:"stage_default_replay.log",
    stage_imported_axiom_audit:"stage_imported_axiom_audit.log",
    stage_full_literal_audit:"stage_full_literal_audit.log"};
  for (const index of [0,1,4]) {
    const t=selection.targets[index],s=t.source.git_blob,module=t.module;
    const prefix="inputs/local_verified/queue4/"+s.slice(0,8)+"/";
    const rowArtifact=I.rows[module];
    need(rowArtifact && samePin(H.pin(rowArtifact.body),rowArtifact.pin),
      "Missing exact Root qualified row: "+module);
    const row=JSON.parse(rowArtifact.body);
    const objectMember=manifest.selected.filter(r=>r.role===s+"/accepted_object");
    const workMember=manifest.selected.filter(r=>r.role===s+"/work_object");
    need(objectMember.length===1 && workMember.length===1 &&
      samePin(objectMember[0].original,workMember[0].original) &&
      samePin(row.object,objectMember[0].original) && samePin(row.source,t.source),
      "Original qualified object/source aliases differ: "+module);
    need(row.status==="LEAN_VERIFIED_ORIGINAL_ACCEPTED_OBJECT_COPY_ONLY" &&
      samePin(row.authority.custody_adoption,I.custody.pin) &&
      samePin(row.authority.publication_manifest,I.manifest.pin) &&
      row.authority.provider_replay_allowed===false, "Unqualified row: "+module);
    const roles={};
    for (const [role,name] of Object.entries(leafNames))
      roles[role]=add(prefix+name,I.evidence[s+"/"+role]);
    roles.accepted_object={path:prefix+"ACCEPTED.olean",pin:row.object};
    Object.assign(roles,common);
    roles.qualified_row=add(prefix+"QUALIFIED_ROW.json",rowArtifact);
    need(Object.keys(roles).length===27,"Wrong fixed original role count");
    descriptors[module]={schema:"p196.original-queue4-four-gate-copied-provider.v1",
      status:"LOCAL_FOUR_GATE_VERIFIED_COPY_ONLY",module,source:row.source,
      object:row.object,query_events:t.events,provider_execution_permitted:false,
      canonical_registry_promotion:false,
      original_run:{run_id:53045501257,job_id:164255015286,
        head:"e4d515e3025b956bf1b2d60311b1c75580bb76bd"},
      publication_run:{run_id:53050776724,job_id:164272356816},files:roles};
  }
  need(Object.keys(descriptors).length===3 && Object.keys(files).length===56,
    "Wrong original queued text scope");
  return {descriptors,files,original_object_fetches:0,
    archive_requests:0,job_log_requests:0,native_calls:0};
};
