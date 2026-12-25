function validateRouteReaderSource(I, H, U) {
  let checks=0; const groups={};
  function need(ok,label,group="metadata") { checks++; groups[group]=(groups[group]||0)+1; if(!ok) throw Error(label); }
  const canonical=v=>JSON.stringify(sort(v));
  function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
  const F=I.files,J=p=>JSON.parse(F[p]),pin=s=>({sha256:H(s),bytes:U(s).length});
  const reader=F["read_original_official_success.py"],workflow=F["workflow.yml.draft"];
  const plan=J("plan.json"),manifest=J("source_manifest.json"),request=J("review_request.json");
  need(Object.keys(F).length===31 && I.tree.truncated===false,"Complete 31-file source scope","identities");
  const remote=Object.fromEntries(I.tree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r]));
  need(Object.keys(remote).length===31,"Exact remote leaves","identities");
  need(I.readback.commit===I.commit && I.readback.file_count===31 && I.readback.files.length===31,"Retained publication scope","identities");
  for(const r of I.readback.files){
    need(typeof F[r.path]==="string","Retained raw bytes: "+r.path,"identities");
    need(H(F[r.path])===r.sha256 && U(F[r.path]).length===r.bytes,"Raw size/hash: "+r.path,"identities");
    need(I.blobs[r.path]===r.git_blob && remote[r.path].sha===r.git_blob && remote[r.path].size===r.bytes,"Actual tree blob: "+r.path,"identities");
  }
  need(manifest.file_count===30&&manifest.files.length===30,"Source manifest size","identities");
  const manifestPaths=new Set();
  for(const r of manifest.files){need(!manifestPaths.has(r.path),"No duplicate source manifest entry","identities");manifestPaths.add(r.path);need(canonical(pin(F[r.path]))===canonical({sha256:r.sha256,bytes:r.bytes}),"Nested manifest binding: "+r.path,"identities");}
  need(canonical([...manifestPaths].sort())===canonical(Object.keys(F).filter(p=>p!=="source_manifest.json").sort()),"Complete nonrecursive manifest","identities");
  for(const [current,history,deriv,n] of [
    ["read_original_official_success.py","history/accepted_z_success_reader.py.txt","derivations/reader.json",87],
    ["workflow.yml.draft","history/accepted_z_success_workflow.yml.txt","derivations/workflow.json",8]
  ]){
    const d=J(deriv);need(d.edits.length===n&&d.exact_inverse===true,"Exact edit count "+current,"derivation");
    let forward=F[history];
    for(const [i,e] of d.edits.entries()){
      need(e.sequence===i+1&&Number.isSafeInteger(e.offset)&&e.offset>=0,"Edit sequence and offset","derivation");
      need(forward.slice(e.offset,e.offset+e.old.length)===e.old,"Forward input "+current+" #"+e.sequence,"derivation");
      forward=forward.slice(0,e.offset)+e.new+forward.slice(e.offset+e.old.length);
    }
    need(forward===F[current],"Forward bytes "+current,"derivation");
    let inverse=F[current];
    for(const e of [...d.edits].reverse()){
      need(inverse.slice(e.offset,e.offset+e.new.length)===e.new,"Inverse input "+current+" #"+e.sequence,"derivation");
      inverse=inverse.slice(0,e.offset)+e.old+inverse.slice(e.offset+e.new.length);
    }
    need(inverse===F[history],"Inverse bytes "+current,"derivation");
    const oldPin=d.parent_reader||d.parent,newPin=d.reader||d.result;
    need(canonical(pin(F[history]))===canonical(oldPin)&&canonical(pin(F[current]))===canonical(newPin),"Derivation original/result pins","derivation");
  }
  const parentFiles=Object.fromEntries(I.parentDirectory.filter(r=>r.type==="file").map(r=>[r.name,r.sha]));
  for(const [name,p]of[
    ["read_original_official_success.py","history/accepted_z_success_reader.py.txt"],
    ["plan.json","history/accepted_z_success_plan.json"],
    ["workflow.yml.draft","history/accepted_z_success_workflow.yml.txt"]
  ]) need(parentFiles[name]===I.blobs[p],"Actual immutable predecessor "+name,"derivation");
  function topDefinition(source,name){
    const starts=[...source.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b/gm)];
    const i=starts.findIndex(m=>m[1]===name);
    need(i>=0,"Definition exists "+name,"unchanged_functions");
    const start=starts[i].index,end=i+1<starts.length?starts[i+1].index:source.length;
    return source.slice(start,end).trimEnd();
  }
  const unchanged=["need","digest","request","NoRedirect","blob","file_pin","immutable","dump","download_original","publish_small","strict_json","canonical","bounded_member_name","_audit","require_fields","unique_checkout_member"];
  need(canonical(J("derivations/reader.json").unchanged_functions)===canonical(unchanged),"Claimed unchanged functions","unchanged_functions");
  const unchangedPins={};
  for(const name of unchanged){
    const old=topDefinition(F["history/accepted_z_success_reader.py.txt"],name),now=topDefinition(reader,name);
    need(old===now,"Exact unchanged definition "+name,"unchanged_functions");unchangedPins[name]=H(now);
  }
  const names=["RUN","JOB","ARTIFACT","SOURCE","SIZE","SHA","REPORT_SHA","MEMBER_COUNT","OFFICIAL_PARENT","OFFICIAL_REVIEW_SHA","OFFICIAL_DISPATCH_SHA","OFFICIAL_RECEIPT_SHA","INVOCATION_SHA"];
  need(canonical(plan.unbound_constants)===canonical(names),"Exact unbound constant list","unbound");
  for(const name of names)need((reader.match(new RegExp("^"+name+" = None$","gm"))||[]).length===1,"Unbound literal "+name,"unbound");
  const fields=["original_run","original_job","original_source","original_source_parent","original_artifact","artifact_bytes","artifact_sha256","original_member_count","expected_original_outcome","official_execution_report_sha256","official_execution_review_sha256","official_dispatch_sha256","official_receipt_sha256","invocation_sha256"];
  for(const key of fields)need(plan[key]===null,"Unbound plan "+key,"unbound");
  need(plan.status==="UNBOUND_SOURCE_ONLY_ACTUAL_OFFICIAL_RESULT_REQUIRED"&&plan.original_official_acceptance===false&&plan.source_only===true,"No acceptance in preparation","unbound");
  need(plan.references.length===16&&plan.future_references.length===2&&plan.required_reference_paths.length===18,"Exact reference partition","references");
  for(const r of plan.references)need(canonical(pin(F[r.path]))===canonical({sha256:r.sha256,bytes:r.bytes}),"Concrete reference "+r.path,"references");
  for(const r of plan.future_references)need(r.bytes===null&&r.sha256===null&&r.git_blob===null&&!(r.path in F),"Absent future reference "+r.path,"references");
  need(canonical([...plan.references,...plan.future_references].map(r=>r.path))===canonical(plan.required_reference_paths),"Exact ordered required references","references");
  const main=reader.slice(reader.indexOf("def main():"));
  need(main.indexOf("Actual original official run/artifact/dispatch identities remain UNBOUND")<main.indexOf("out.mkdir()")&&main.indexOf("Actual original official run/artifact/dispatch identities remain UNBOUND")<main.indexOf("request("),"Pre-output/provider unbound refusal","unbound");
  need(main.includes("type(value) is int")&&main.includes("type(SOURCE) is str")&&main.includes("type(OFFICIAL_PARENT) is str"),"Typed future identities","unbound");
  const op=J("reference/official_plan.json"),hp=J("reference/hosted_plan.json"),inv=J("reference/import_inventory.json"),ep=J("reference/endpoint_plan.json"),expected=J("reference/expected_protections.json"),req=J("reference/requirements.json"),cr=J("reference/original_compile_receipt.json"),hm=J("reference/hosted_source_manifest.json");
  const module=op.modules[0],qualified=module.endpoints.map(e=>module.namespace+"."+e);
  need(op.module_count===1&&op.endpoint_count===4&&op.modules.length===1&&module.endpoints.length===4,"One/four scope","actual_route");
  need(canonical(qualified)===canonical(plan.endpoints)&&canonical(ep.endpoints.map(e=>ep.namespace+"."+e))===canonical(qualified)&&canonical(hp.endpoints)===canonical(qualified),"Ordered qualified endpoint correspondence","actual_route");
  need(inv.modules.length===79&&inv.accepted_dependency_modules===79&&inv.prospective_total_module_closure===80,"79/80 inventory","actual_route");
  need(Object.keys(op.files).length===995&&expected.relative_plan_entries===995&&expected.absolute_import_entries===158&&expected.complete_entries===1153&&Object.keys(expected.expected_protected_map).length===1153,"Exact protection counts","actual_route");
  need(canonical(expected.expected_protected_map)===canonical(I.priorFullProtectionMap),"Previously independently reconstructed protection map","actual_route");
  need(req.destinations.length===996&&Object.keys(req.contents).length===633&&req.original_protected_paths===819&&req.actual_compile_protected_paths===820,"Actual restoration scope","actual_route");
  need(hm.schema==="p196-hosted-route-official-source-manifest-v1"&&hm.files.length===24,"Route-specific current manifest schema","actual_route");
  need(cr.protected_inputs_unchanged===true&&typeof cr.protected_inputs_unchanged==="boolean","Actual Route compile Boolean (not Z count schema)","actual_route");
  need(Object.keys(cr.protected_inputs_before).length===820&&canonical(cr.protected_inputs_before)===canonical(cr.protected_inputs_after),"Actual original compile protection map","actual_route");
  need(cr.module===module.module&&cr.status==="COMPILER_SUCCESS"&&cr.returncode===0&&cr.official_replay===false&&cr.old_import_build===false,"Actual compiled-only scope","actual_route");
  need(cr.object_sha256===plan.object_sha256&&cr.object_bytes===52368&&module.object_sha256===cr.object_sha256&&module.compile_receipt_sha256===H(F["reference/original_compile_receipt.json"]),"Genuine object/receipt pin","actual_route");
  need(H(F["reference/ProfileRcRouteProjection.lean.txt"])===module.source_sha256&&module.source_sha256===plan.source_sha256,"Exact unchanged mathematical source","actual_route");
  need(F["reference/run_first_official.py.txt"].includes("'all_restored_bytes_unchanged': True")&&reader.includes("'all_restored_bytes_unchanged': True"),"Actual coordinator Boolean agrees with reader","actual_route");
  need(reader.includes("current_manifest['schema'] == 'p196-hosted-route-official-source-manifest-v1'")&&reader.includes("len(current_manifest['files']) == 24"),"Route manifest reader matches original producer","actual_route");
  const refNames={"hosted_plan_sha256":"reference/hosted_plan.json","official_plan_sha256":"reference/official_plan.json","wrapper_sha256":"reference/run_first_replay.py.txt","helper_sha256":"reference/replay_owned_module.py.txt","coordinator_sha256":"reference/run_first_official.py.txt"};
  for(const [k,p]of Object.entries(refNames))need(plan[k]===H(F[p]),"Exact execution source pin "+k,"actual_route");
  need(plan.reader_sha256===H(reader)&&plan.workflow_sha256===H(workflow),"Plan program pins","identities");
  need(request.reader_sha256===H(reader)&&request.plan_sha256===H(F["plan.json"])&&request.workflow_sha256===H(workflow)&&request.required_status==="PASS_PROFILE_RC_ROUTE_ORIGINAL_OFFICIAL_SUCCESS_INTAKE_SOURCE","Required independent source-review contract","identities");
  need(!/^(?:import subprocess|from subprocess)/m.test(reader)&&!reader.includes("subprocess.")&&!reader.includes("os.system("),"No execution API in reader","execution_boundary");
  need((workflow.match(/^\s*run:/gm)||[]).length===1&&workflow.includes("python -B -E "+plan.package+"/read_original_official_success.py"),"Single owned metadata-reader workflow command","execution_boundary");
  for(const fragment of["timeout-minutes: 20","cancel-in-progress: false","persist-credentials: false","if: always()","if-no-files-found: error","retention-days: 30","actions: read","contents: write"])need(workflow.includes(fragment),"Preserved workflow guard "+fragment,"execution_boundary");
  need(plan.reader_download_limit===1&&plan.reader_archive_scan_limit===1&&plan.automatic_retry===false&&plan.git_ref_writes===0&&plan.git_commit_writes===0,"Single intake and immutable-blob-only boundary","execution_boundary");
  need(plan.maximum_archive_bytes===67108864&&plan.maximum_expanded_bytes===134217728&&plan.maximum_member_bytes===16777216&&plan.maximum_members===4096,"Archive bounds","execution_boundary");
  return {schema:"p196-route-official-reader-independent-source-validation-v1",status:"PASS_SOURCE_DATA_ONLY",reviewed_commit:I.commit,checks,checks_by_group:groups,files:31,manifest_rows:30,reader_edits:87,workflow_edits:8,unchanged_functions:unchangedPins,concrete_references:16,future_references:2,unbound_constants:13,module_count:1,endpoint_count:4,accepted_imports:79,closure:80,strict_relative:995,absolute_import_keys:158,complete_protection_keys:1153,restore_destinations:996,manifest_schema:hm.schema,manifest_rows_original:24,compile_boolean_verified:true,reader_sha256:H(reader),plan_sha256:H(F["plan.json"]),workflow_sha256:H(workflow),source_review_only:true,python_executions:0,reader_calls:0,archive_downloads:0,archive_scans:0,compiler_calls:0,checker_calls:0,proof_calls:0,control_calls:0,ref_mutations:0};
}