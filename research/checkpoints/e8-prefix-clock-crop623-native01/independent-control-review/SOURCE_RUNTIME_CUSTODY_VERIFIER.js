function verifyPrefixClockBindings(input,H,G){
  const checks=[],check=(name,pass,evidence={})=>checks.push({name,pass:!!pass,evidence});
  const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
  const pin=p=>({git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
  const descriptor=x=>({path:x.path,sha256:x.sha256,bytes:x.bytes});
  const r=input.roles,plan=input.plan.json,packet=input.packet.json,api=input.api.json;
  const fp=r.frozen_plan.json,bp=r.baseline_source_plan.json,stage=r.staging.json,freeze=r.original_freeze_alias.json,ad=r.admission.json;
  const all=p=>[...Object.values(p.modules),...p.evidence,...p.support_files];
  const cur=all(fp),old=all(bp),frozen=input.frozenFiles.json;
  const oldMap=new Map(old.map(x=>[x.path,x])),stageMap=new Map(stage.writes.map(x=>[x.path,x]));
  const originalMap=new Map(r.publication.json.files.map(x=>[x.path,x]));
  check("frozen.counts",cur.length===519&&Object.keys(fp.modules).length===1&&fp.evidence.length===490&&fp.support_files.length===28&&frozen.count===519);
  check("frozen.unique_paths",new Set(cur.map(x=>x.path)).size===519&&new Set(frozen.entries.map(x=>x.path)).size===519);
  check("frozen.exact_descriptor_order",eq(frozen.entries.map(descriptor),cur.map(descriptor)));
  let categories={};
  for(const e of frozen.entries){
    const original=cur.find(x=>x.path===e.path),before=oldMap.get(e.path),staged=stageMap.get(e.path);
    const b=!!before&&eq(descriptor(before),descriptor(e)),s=!!staged&&eq(descriptor(staged),descriptor(e));
    check("frozen.covered."+e.path,b||s,{authority:e.source_authority,baseline_exact:b,staging_exact:s});
    const expected=b&&s?"ADMITTED_STAGING_AND_EXECUTED_BASELINE":b?"EXECUTED_BASELINE_SAME_BUNDLE_BASE":"ADMITTED_STAGING";
    check("frozen.authority."+e.path,e.source_authority===expected&&eq(e.baseline_descriptor,b?before:null)&&eq(e.staging_descriptor,s?staged:null));
    const stripped={...e};for(const key of ["source_authority","original_saved_file","baseline_descriptor","staging_descriptor"])delete stripped[key];
    check("frozen.full_descriptor."+e.path,eq(stripped,original));
    if(s){
      const saved=e.original_saved_file,p=saved&&originalMap.get(saved.path);
      check("frozen.actual_preserved_file."+e.path,!!p&&p.git_blob_sha===saved.git_blob&&p.sha256===saved.sha256&&p.bytes===saved.bytes&&saved.sha256===e.sha256&&saved.bytes===e.bytes,{path:saved?.path,pin:saved?pin(saved):null});
    }else check("frozen.no_invented_saved_file."+e.path,e.original_saved_file===null);
    categories[expected]=(categories[expected]||0)+1;
  }
  check("frozen.authority_counts",eq(categories,{ADMITTED_STAGING:26,EXECUTED_BASELINE_SAME_BUNDLE_BASE:486,ADMITTED_STAGING_AND_EXECUTED_BASELINE:7}),{categories});
  check("frozen.exact_same_base",fp.base_commit===bp.base_commit&&fp.base_commit==="8a4befbde3cb808e83ac470d0ae6cdf4e139331d"&&freeze.bundle_base===plan.proof.base_commit&&plan.proof.base_commit===r.baseline_plan.json.proof.base_commit&&fp.proposal_parent_commit===bp.proposal_parent_commit&&fp.proposal_parent_commit===freeze.parent_commit);
  check("frozen.exact_stage_plan",Object.values(stage.source_plan_outputs).length===1&&eq(Object.values(stage.source_plan_outputs)[0],{path:plan.proof.plan_path,sha256:r.frozen_plan.pin.sha256,bytes:r.frozen_plan.pin.bytes}));
  check("frozen.stage_and_changed_counts",stage.writes.length===34&&r.changed.json.files.length===37);
  const changes=new Map(r.changed.json.files.map(x=>[x.path,x]));
  for(const x of stage.writes)check("frozen.staged_changed."+x.path,changes.has(x.path)&&eq(descriptor(changes.get(x.path)),descriptor(x)));
  const onlyCatalogs=r.changed.json.files.filter(x=>!stageMap.has(x.path)).map(x=>x.path).sort();
  check("frozen.only_catalog_extra_changes",eq(onlyCatalogs,["docs/FILE_INDEX.md","docs/catalog/files.csv","docs/catalog/summary.json"]));
  check("frozen.carryover_exact_limits",eq(fp.limits,bp.limits)&&eq(fp.runtime,bp.runtime)&&eq(fp.limits,plan.limits.original_proof_stage_limits));
  check("authority.root_status",ad.status==="ADMITTED_ACTUAL_FROZEN_SOURCE_ONLY_UNCOMPILED"&&ad.scope.new_kernel_acceptance===0&&ad.blockers.length===0);
  for(const [key,artifact] of [["freeze",r.original_freeze_alias],["plan",r.frozen_plan],["staging",r.staging],["changed_files",r.changed],["commit_record",r.commit_record],["commit_intent",r.intent]]){
    check("authority.root_pin."+key,eq(pin(ad.actual_source[key]),artifact.pin),{pin:artifact.pin});
  }
  check("authority.bundle",eq({sha256:ad.actual_source.bundle.sha256,bytes:ad.actual_source.bundle.bytes},{sha256:plan.proof.source_bundle.sha256,bytes:plan.proof.source_bundle.bytes})&&ad.actual_source.bundle.git_blob==="6bf7dd9b32ef3ec2a2296856a0e46740c8c1a2c3");
  check("authority.source_tuple",ad.actual_source.commit===plan.proof.source_commit&&ad.actual_source.tree===plan.proof.source_tree&&freeze.source_commit===ad.actual_source.commit&&freeze.source_tree===ad.actual_source.tree&&r.commit_record.json.source_commit===freeze.source_commit&&r.commit_record.json.source_tree===freeze.source_tree&&ad.actual_source.local_bundle_only_commit===true&&ad.actual_source.remote_get_forbidden===true);
  check("authority.root_full_source",eq(pin(ad.scope.source),r.source.pin)&&eq(pin(ad.source_API),r.source_api.pin));
  check("authority.root_plan_input",eq(ad.actual_input.native_input,plan.accepted_input)&&eq(fp.native_input,plan.accepted_input)&&eq(freeze.actual_input,plan.accepted_input));
  check("authority.root_public_type",ad.scope.public_types.length===1&&ad.scope.public_types[0].source_header===r.source_api.json.public_endpoints[0].header);
  check("authority.root_original_graft",ad.original_subtree.path===packet.original_source_custody.candidate_alias&&ad.original_subtree.sha===packet.original_source_custody.subtree&&ad.original_subtree.files===389&&eq(pin(ad.original_whole),r.original_whole.pin));
  check("authority.stage_source_only",stage.compiler_invoked===false&&stage.checker_invoked===false&&stage.all_new_targets_uncompiled===true&&stage.new_acceptance_claimed===false);
  check("authority.exact101_stage_records",eq(stage.accepted_dependency_bindings,r.required.json.records));
  const declarations=r.source_api.json.current_declarations;
  check("source_api.current49",declarations.length===49&&declarations.filter(x=>!x.private).length===1);
  for(const d of declarations){
    check("source_api.header."+d.name,r.source.text.slice(d.start_utf16,d.type_end_utf16)===d.header&&eq(G.textPin(d.header),pin(d.header_pin)),{start:d.start_utf16,type_end:d.type_end_utf16,header_pin:d.header_pin});
    check("source_api.definition."+d.name,r.source.text.slice(d.start_utf16,d.end_utf16)===d.definition&&eq(G.textPin(d.definition),pin(d.definition_pin)),{start:d.start_utf16,end:d.end_utf16,definition_pin:d.definition_pin});
  }
  check("source_api.reused_genuine",r.source_peer.json.status==="PASS_SOURCE_REPAIR_CURRENT_API_DEPENDENCY_AND_COMPLETE_CUSTODY_ONLY_UNCOMPILED");
  const checkout=input.checkout.json.paths,cm=new Map(input.wholeResult.checkout.map(x=>[x.path,x.entry]));
  const names=new Set(checkout.map(x=>x.path)), generated=input.checkout.json.generated_archives;
  check("runtime.generated_archive_contract",eq(generated,[plan.intake_transport.archive,plan.intake_transport.delta_archive]));
  const ordinaryDescriptors=[plan.wrapper,...Object.values(plan.helpers),plan.intake_transport.parts_manifest,plan.intake_transport.delta_parts_manifest,plan.intake_transport.original_delta_pack_receipt,plan.intake_transport.inventory];
  const ordinaryArtifacts=[r.wrapper||input.wrapper,...Object.values(r),input.deltaParts,input.deltaPack,input.baseParts,input.baseInventory];
  for(const x of ordinaryDescriptors){
    const matches=ordinaryArtifacts.filter(a=>a&&a.pin.sha256===x.sha256&&a.pin.bytes===x.bytes);
    check("runtime.ordinary_pinned_consumer."+x.path,names.has(x.path)&&!!cm.get(x.path)&&matches.some(a=>a.pin.git_blob===cm.get(x.path).sha),{path:x.path,sha256:x.sha256,bytes:x.bytes,git_blob:cm.get(x.path)?.sha});
  }
  const directBundle=cm.get(plan.proof.source_bundle.path);
  check("runtime.direct_bundle_alias",names.has(plan.proof.source_bundle.path)&&directBundle?.sha===ad.actual_source.bundle.git_blob&&directBundle?.size===ad.actual_source.bundle.bytes);
  const freezePath=packet.subject.ci+"/assets/FREEZE_RECEIPT.json";
  check("runtime.direct_freeze_alias",names.has(freezePath)&&cm.get(freezePath)?.sha===r.original_freeze_alias.pin.git_blob);
  const dm=input.deltaParts.json,bm=input.baseParts.json,pack=input.deltaPack.json;
  check("runtime.delta_manifest_contract",input.deltaParts.pin.sha256===plan.intake_transport.delta_parts_manifest.sha256&&dm.original_member_sha256===plan.intake_transport.delta_archive.sha256&&dm.original_member_bytes===plan.intake_transport.delta_archive.bytes&&dm.parts.length===57&&dm.inner_archive_expanded===false);
  check("runtime.delta_pack_contract",pack.delta_archive_sha256===plan.intake_transport.delta_archive.sha256&&pack.delta_archive_bytes===plan.intake_transport.delta_archive.bytes&&pack.delta_manifest_sha256===plan.intake_transport.delta_manifest_sha256&&pack.original_receipts_rewritten===false);
  check("runtime.base_manifest_contract",input.baseParts.pin.sha256===plan.intake_transport.parts_manifest.sha256&&bm.archive_sha256===plan.intake_transport.archive.sha256&&bm.archive_bytes===plan.intake_transport.archive.bytes&&bm.parts.length===13);
  let offset=0;
  for(let i=0;i<dm.parts.length;i++){
    const x=dm.parts[i],entry=cm.get(x.path);
    check("runtime.delta_part."+i,names.has(x.path)&&entry?.sha===x.git_blob_sha&&entry?.size===x.bytes&&x.offset===offset&&x.path.endsWith("/part-"+String(i).padStart(3,"0")+".bin"),{path:x.path,sha:x.git_blob_sha,bytes:x.bytes});
    offset+=x.bytes;
  }
  check("runtime.delta_total",offset===dm.original_member_bytes);
  const baseDir=plan.intake_transport.parts_manifest.path.slice(0,-"PARTS.json".length);
  let totalBase=0;
  for(let i=0;i<bm.parts.length;i++){
    const x=bm.parts[i],path=baseDir+x.path,entry=cm.get(path);
    check("runtime.base_part."+i,x.index===i&&names.has(path)&&entry?.type==="blob"&&entry?.size===x.bytes&&x.path==="part-"+String(i).padStart(3,"0")+".bin",{path,git_blob:entry?.sha,bytes:x.bytes,opaque_body_read:false});
    totalBase+=x.bytes;
  }
  check("runtime.base_total",totalBase===bm.archive_bytes);
  const consumerPaths=[packet.subject.wf,plan.wrapper.path,packet.subject.ci+"/wrapper_plan.json",...Object.values(plan.helpers).map(x=>x.path),packet.subject.ci+"/display_original_failed_target_logs.py",freezePath,plan.proof.source_bundle.path,plan.intake_transport.parts_manifest.path,plan.intake_transport.delta_parts_manifest.path,plan.intake_transport.original_delta_pack_receipt.path,plan.intake_transport.inventory.path,...bm.parts.map(x=>baseDir+x.path),...dm.parts.map(x=>x.path)];
  check("runtime.all87_consumers_exact",eq([...new Set(consumerPaths)].sort(),[...names].sort()),{unique_consumers:new Set(consumerPaths).size,checkout:names.size});
  check("runtime.only_generated_archives_not_checkout",generated.every(x=>!names.has(x.path))&&input.workflow.text.includes('--output "$GITHUB_WORKSPACE/'+generated[0].path+'"')&&input.workflow.text.includes('--output "$GITHUB_WORKSPACE/'+generated[1].path+'"'));
  check("runtime.plan_path_inside_exact_bundle",frozen.entries.some(x=>x.path===fp.runner_path&&x.sha256===plan.proof.controller_sha256)&&freeze.source_plan.path===plan.proof.plan_path&&freeze.source_plan.sha256===r.frozen_plan.pin.sha256);
  const baselineMeta=r.complete_executed_baseline.json;
  const bnodes=baselineMeta.complete_canonical_nodes;
  check("baseline.executed_commit",baselineMeta.executed_baseline_commit.sha===input.baselineCommit.sha&&baselineMeta.executed_baseline_commit.tree.sha===input.baselineCommit.tree.sha&&input.baselineCommit.sha==="6db9963ba1833c5a12f5b4f6588ec0554cbe3750");
  for(const [sha,node] of Object.entries(bnodes)) check("baseline.canonical_node."+sha,node.sha===sha&&node.truncated===false&&G.treeHash(node.tree)===sha);
  for(const z of baselineMeta.complete_original_control_and_part_metadata){
    let current=input.baselineCommit.tree.sha,good=true;
    const parts=z.path.split("/");
    for(let i=0;i<parts.length;i++){
      const node=bnodes[current],entry=node?.tree.find(e=>e.path===parts[i]);
      if(!entry){good=false;break;}
      if(i===parts.length-1)good=entry.sha===z.entry.sha&&entry.mode===z.entry.mode&&entry.type===z.entry.type&&entry.size===z.entry.size;
      else {if(entry.type!=="tree"){good=false;break;}current=entry.sha;}
    }
    check("baseline.exact_metadata_path."+z.path,good,{sha:z.entry.sha,bytes:z.entry.size});
  }
  const selectedBaseline=[["baseline_workflow",r.baseline_packet.json.workflow],["baseline_wrapper",r.baseline_plan.json.wrapper.path],["baseline_plan",r.baseline_packet.json.controls_directory+"/wrapper_plan.json"]];
  for(const [role,path] of selectedBaseline){
    const e=baselineMeta.complete_original_control_and_part_metadata.find(x=>x.path===path)?.entry;
    check("baseline.selected_executable."+role,e?.sha===r[role].pin.git_blob&&e?.size===r[role].pin.bytes,{path,pin:r[role].pin,entry:e});
  }
  const t=r.terminal.json;
  check("baseline.truthful_failed_source_history",t.execution_commit===input.baselineCommit.sha&&t.run_id===52164363587&&t.job_id===161304437567&&t.attempt===1&&t.observed_failure.module==="P196.NeutralNineCap.EightBulkSevenEightPrefixExclusion"&&t.observed_failure.stage==="strict-build-0"&&t.accepted_modules===0);
  const manifest=input.manifest.json,custody=input.custody.json;
  check("custody.exact81",manifest.primary.length===81&&manifest.payload_count===81&&manifest.total_utf8_bytes===13825312&&custody.complete_primary_payloads===81&&custody.complete_primary_utf8_bytes===13825312);
  check("custody.binding",eq(pin(custody.packet),input.packet.pin)&&eq(pin(custody.manifest),input.manifest.pin)&&custody.candidate.commit===input.wholeResult.candidate&&custody.candidate.tree===input.wholeResult.tree);
  let bytes=0;
  for(const m of manifest.primary){
    const a=input.primaryBodies.find(x=>x.pin.git_blob===m.pin.git_blob);
    check("custody.full_body."+m.path,!!a&&a.full_readback===true&&eq(a.pin,pin(m.pin))&&eq(G.textPin(a.text),pin(m.pin)),{pin:pin(m.pin),complete:true});
    bytes+=m.pin.bytes;
  }
  check("custody.actual_total",bytes===13825312,{bytes});
  check("custody.opaque_separate",manifest.opaque_metadata_only.length===1&&manifest.opaque_metadata_only[0].pin.git_blob===ad.actual_source.bundle.git_blob&&!manifest.primary.some(x=>x.pin.git_blob===ad.actual_source.bundle.git_blob));
  return {schema:"p196.prefixclock-native01-independent-source-runtime-custody-bindings.v1",checks,check_count:checks.length,pass:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),frozen_descriptor_counts:categories,runtime_checkout_count:87,full_author_payloads:81,full_author_bytes:13825312,source_math_reproved:false,original_acquisitions:0,opaque_body_reads:0,LOCAL_commit_GETs:0,runtime_actions:0,ref_actions:0};
}
