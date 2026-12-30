(function(){
  const H=(0,eval)(load("review251_hash_helper_code")+"\n({fingerprint,canon})");
  const rows=[], record=(name,pass,detail)=>{rows.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
  const receipt=load("catalog_fix_receipt"),entry=load("catalog_fix_entry"),sources=load("catalog_unregistered_sources");
  const before=load("catalog_frozen_classifier"),after=load("catalog_fix_current_classifier");
  const manifestBefore=load("catalog_frozen_manifest"),manifestAfter=load("catalog_fix_current_manifest");
  const delta=load("catalog_fix_delta");
  const replaceOnce=(s,a,b)=>{if(s.split(a).length!==2)throw Error("span occurrence");return s.replace(a,b);};
  for(const edit of delta.changed_files){
    const old=edit.path===before.path||edit.path==="tools/catalog_archived_lean.py"?before.body:manifestBefore.body;
    const current=edit.path==="tools/catalog_archived_lean.py"?after.body:manifestAfter.body;
    let forward=old,inverse=current;
    for(const x of edit.spans)forward=replaceOnce(forward,x.before,x.after);
    for(const x of [...edit.spans].reverse())inverse=replaceOnce(inverse,x.after,x.before);
    record("exact whole forward and inverse: "+edit.path,forward===current&&inverse===old,{spans:edit.spans.length});
  }
  const a=JSON.parse(manifestBefore.body),b=JSON.parse(manifestAfter.body);
  record("all existing archive manifest entries retained exactly",H.canon(a.checkpoints)===H.canon(b.checkpoints.slice(0,-1)),{old_entries:a.checkpoints.length});
  record("sole appended manifest entry matches fixed selector",H.canon(b.checkpoints.at(-1))===H.canon(entry)&&b.checkpoints.length===a.checkpoints.length+1,{layout:entry.layout});
  const protectedTail=before.body.slice(before.body.indexOf("def partition("));
  record("partition and check_imports remain byte-exact",after.body.endsWith(protectedTail),{bytes:H.fingerprint(protectedTail).bytes});
  record("receipt whole hash matches executable and manifest pins",receipt.pin.git_blob_sha1===entry.receipt_git_blob&&receipt.pin.sha256===entry.receipt_sha256&&after.body.includes(entry.receipt_git_blob)&&after.body.includes(entry.receipt_sha256),receipt.pin);
  const expected=load("maintenance_exact_catalog_failure").unregistered;
  const actual=receipt.parsed.files.map(x=>x.path);
  record("eleven classified paths equal complete actual error set",expected.length===11&&new Set(actual).size===11&&H.canon([...expected].sort())===H.canon([...actual].sort()),{count:actual.length});
  record("all classified files stay outside canonical lean registry",actual.every(x=>!x.startsWith("lean/")&&x.endsWith(".lean")),{registry_changes:0});
  record("all three exact checkpoint roots retained",H.canon(receipt.parsed.roots)===H.canon(entry.roots)&&entry.roots.length===3,{roots:entry.roots});
  const roles={};for(const row of receipt.parsed.files)roles[row.role]=(roles[row.role]||0)+1;
  record("status counts preserve six source-only and original failures",H.canon(roles)===H.canon({"archived-inert-source-only":6,"archived-inert-provider-copy":2,"archived-original-audit-input":1,"archived-inert-attempt":1,"archived-inert-stage-copy":1}),roles);
  for(const row of receipt.parsed.files){
    const s=sources[row.path],p=H.fingerprint(s.body);
    record("exact unchanged source bytes: "+row.path,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1,{git_blob_sha1:row.git_blob_sha1});
    const rawImports=s.body.split("\n").filter(x=>/^[ \t]*(?:public[ \t]+)?import[ \t]+/.test(x)).flatMap(x=>x.replace(/^[ \t]*(?:public[ \t]+)?import[ \t]+/,"").trim().split(/\s+/));
    record("exact inspected import lines: "+row.path,H.canon(rawImports)===H.canon(row.imports),{imports:row.imports,qualification:"Inspected literal import lines only; runtime still uses unchanged lean_source.imports."});
  }
  const evidenceKeys={"cp431-checkpoint":"catalog_cp431_checkpoint","cp431-twelve-ten-source-peer":"catalog_cp431_peer_HANDOFF.json","accepted242-reference":"catalog_242_admission","accepted-reflected-reference":"catalog_reflected_admission","failed243-original":"catalog_243_failure_intake"};
  for(const row of receipt.parsed.evidence){
    const e=load(evidenceKeys[row.id]),p=H.fingerprint(e.body);
    record("exact preserved status evidence: "+row.id,p.bytes===row.bytes&&p.git_blob_sha1===row.git_blob_sha1&&p.sha256===row.sha256,{path:row.path});
  }
  const cp=JSON.parse(load("catalog_cp431_checkpoint").body),hand=JSON.parse(load("catalog_cp431_peer_HANDOFF.json").body);
  record("CP431 four announced subjects remain uninvoked",cp.new_subjects.length===4&&cp.new_subjects.every(x=>x.status.includes("SOURCE_ONLY")&&(x.status.includes("UNINVOKED")||x.status.includes("NEVER_INVOKED"))),{statuses:cp.new_subjects.map(x=>x.status)});
  record("CP431 remaining two peer sources carry no native claim",load("catalog_cp431_peer_HANDOFF.json").body.includes("Uninvoked outside Native43")&&hand.status==="CLOSED_NO_CONCRETE_FINDING_SOURCE_ONLY",{status:hand.status});
  const acc242=JSON.parse(load("catalog_242_admission").body);
  record("frozen242 source and audit match prior actual admission",acc242.exact_source==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6"&&acc242.exact_audit==="9863d0448f8d9a08f93f9981ccc2a5afb8ff3365"&&acc242.component_status==="ROOT_ADMITTED_ACTUAL_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT",{qualification:"Existing admission reused; reference paths remain inert."});
  const accRef=JSON.parse(load("catalog_reflected_admission").body);
  record("frozen Reflected copy matches prior actual admission",accRef.source_binding.git_blob_sha1==="00ca1b40ccd21f4dea21788051cce2846d9bb1dd"&&accRef.status==="THREE_PASS_COMPONENT",{qualification:"Existing admission reused; reference path remains inert."});
  const failure=JSON.parse(load("catalog_243_failure_intake").body);
  record("original243 failure and zero admission retained",failure.status==="COMPLETE_ORIGINAL_FAILED_RECEIPT_ZERO_ADMISSION"&&failure.admitted===false&&failure.leaf_returncode===1,{original_run:failure.original_run,whole_cost:failure.whole_original_charge_seconds});
  record("fresh observed main has unchanged classifier and archive manifest",load("catalog_live_classifier").pin.git_blob_sha1===before.pin.git_blob_sha1&&load("catalog_live_manifest").pin.git_blob_sha1===manifestBefore.pin.git_blob_sha1,{observed_head:load("catalog_observed_main_head")});
  record("five incoming paths absent on observed main remain installation prerequisite",!!load("catalog_main_245")?.error&&!!load("catalog_main_243failure")?.error,{qualification:"Do not install full eleven-path entry without the exact incoming checkpoint material."});
  const preservation=JSON.parse(load("catalog_preservation_changes").body);
  record("no existing preservation edit or mapping applies to changed tooling files",!preservation.changes.some(x=>["tools/catalog_archived_lean.py","docs/audit/archived_lean_paths.json"].includes(x.path))&&!preservation.path_mappings.some(x=>["tools/catalog_archived_lean.py","docs/audit/archived_lean_paths.json"].some(p=>p.startsWith(x.original_prefix)||p.startsWith(x.current_prefix))),{original_baseline:preservation.baseline_commit});
  record("both tooling paths absent at immutable original preservation baseline",["tools/catalog_archived_lean.py","docs/audit/archived_lean_paths.json"].every(p=>String(load("catalog_original_baseline_"+p)?.error||"").includes("404")),{qualification:"Exact path API observations; no preservation_changes modification proposed."});
  return {schema:"p196-maintenance01-classification-author-data-checks-v1",status:"PASS_STATIC_DATA_ONLY",count:rows.length,rows,python_or_catalog_execution:false,native_or_provider_execution:false};
})()
