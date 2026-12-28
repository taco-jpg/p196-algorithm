"use strict";
/* Current three-target synthetic tests. No production original, archive or object body. */
function testThreeTargetParser(verify,make,refresh,staticText,U) {
  const fixed=JSON.parse(staticText),targets=fixed.scope_template.targets,rows=[],cases=[];
  const check=(name,pass,detail)=>{const row={name,pass:pass===true};if(!row.pass&&detail!==undefined)row.detail=detail;rows.push(row);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const names=targets.map(t=>t.module),epPrefix=[0];
  targets.forEach(t=>epPrefix.push(epPrefix.at(-1)+t.endpoints.length));
  const add=(name,options,valid,accepted,stages,failedIndex=null,incompleteIndex=null,full=false)=>
    cases.push({name,options,valid,accepted,stages,failedIndex,incompleteIndex,full});
  check("fixed heterogeneous endpoint counts",equal(targets.map(t=>t.endpoints.length),[5,1,8]));
  check("fixed module/stage/provider counts",equal(fixed.fixed_counts,
    {modules:3,endpoints:14,native_stages:9,retained_providers:124,prospective_modules:127}));
  add("complete ordered cohort",{},true,3,9,null,null,true);
  for(let i=0;i<9;i++)add("failure at stage "+i,{failStage:i},true,Math.floor(i/3),i+1,Math.floor(i/3));
  for(const i of [0,3,6])add("failure-only sorryAx at stage "+i,{failStage:i,failedSorry:true},true,Math.floor(i/3),i+1,Math.floor(i/3));
  add("preflight failure has no stage",{noStages:true},true,0,0);
  for(let n=1;n<9;n++)add("interruption after "+n+" stages",{stopAfterStages:n},true,Math.floor(n/3),n,null,n%3?Math.floor(n/3):null);
  for(let i=0;i<3;i++)add("missing acceptance marker "+i,{omitAcceptanceFor:i},true,i,3*(i+1),null,i);
  add("post-native collection failure",{postNativeFailure:true},true,3,9);
  add("success missing bundle",{noBundle:true},false,0,9);
  add("complete without timestamps",{timestamps:false},true,3,9,null,null,true);
  add("cancelled replay after first admission",{failStage:4,conclusion:"cancelled"},true,1,5,1);
  add("timed out audit after two admissions",{failStage:8,conclusion:"timed_out"},true,2,9,2);
  const caseSummaries=[];
  for(const c of cases){
    const f=make(fixed,U,c.options),r=verify(f.input,staticText,U),tag=c.name;
    check(tag+" validity",r.transcript_valid===c.valid,r.blockers);
    check(tag+" exact accepted prefix",r.accepted_module_count===c.accepted&&
      r.accepted_endpoint_count===epPrefix[c.accepted]&&equal(r.verified_accepted_modules,names.slice(0,c.accepted)));
    check(tag+" exact observed stage count",r.native_stage_count===c.stages);
    check(tag+" full-cohort flag",r.full_cohort_native_acceptance===c.full);
    check(tag+" all-selected flag",r.all_selected_modules_admitted===(c.valid&&c.accepted===3));
    check(tag+" zero external work",r.original_endpoint_requests===0&&r.artifact_requests===0&&
      r.opaque_body_reads===0&&r.native_processes===0&&r.accepted_proof_replays===0&&r.ref_mutations===0);
    check(tag+" retained subset unchanged",r.retained_provider_count===124&&r.provider_retention_performed===false&&
      equal(r.complete_expected_old_objects,fixed.expectedOldObjects)&&equal(r.provider_union_pin,fixed.provider_union_pin));
    check(tag+" exact complete type inventory",equal(r.full_type_inventory,fixed.fullTypes));
    check(tag+" accepted authority and no carrier",r.accepted_authority.length===c.accepted&&
      r.accepted_authority.every((a,i)=>a.module===targets[i].module&&a.received_carrier===null&&
        a.source_packet_commit===fixed.source_core&&equal(a.source_controller_pin,fixed.controller_pin)&&
        equal(a.full_type_inventory,fixed.fullTypes.modules[i])&&equal(a.imports,targets[i].imports)&&
        a.source_origin.commit===targets[i].source_origin_commit&&a.source_origin.path===targets[i].source_origin_path&&
        a.source_origin.bytes===targets[i].source_bytes&&a.source_origin.sha256===targets[i].source_sha256&&
        a.source_origin.git_blob===targets[i].source_git_blob&&
        a.audit_origin.commit===targets[i].audit_origin_commit&&a.audit_origin.path===targets[i].audit_origin_path&&
        a.audit_origin.bytes===targets[i].audit_bytes&&a.audit_origin.sha256===targets[i].audit_sha256&&
        a.audit_origin.git_blob===targets[i].audit_git_blob&&
        equal(a.source_review,targets[i].original_source_review)&&
        equal(a.object,f.accepted[i].object)&&a.dependency_context_sha256===f.accepted[i].dependency_context_sha256&&
        a.original_stage_records.length===3&&a.original_stage_record_bindings.length===3&&
        equal(a.accepted_record.stage_receipts,f.accepted[i].stage_receipts)));
    if(c.valid){
      const observed=new Set(f.stageRecords.map(s=>s.module));
      const expected={accepted:names.slice(0,c.accepted),
        failed:c.failedIndex===null?[]:[names[c.failedIndex]],
        incomplete_unaccepted:c.incompleteIndex===null?[]:[names[c.incompleteIndex]],
        unattempted:names.filter(m=>!observed.has(m))};
      check(tag+" exact failed/incomplete/unattempted partition",equal(r.partition,expected),r.partition);
      check(tag+" no parser blockers",r.checks_failed===0&&r.blockers.length===0);
    }else check(tag+" invalid authority removed",r.partition===null&&r.accepted_authority.length===0&&r.checks_failed>0);
    if(c.options.failedSorry){
      check(tag+" diagnostic is retained only for failed stage",r.failed_stage_axiom_diagnostics.length>0&&
        r.accepted.every(a=>Object.values(a.observed_axioms).every(v=>!v.includes("sorryAx"))));
    }
    caseSummaries.push({name:tag,valid:r.transcript_valid,accepted:r.accepted_module_count,
      endpoints:r.accepted_endpoint_count,stages:r.native_stage_count,parser_checks:r.checks_passed,parser_failures:r.checks_failed});
  }
  function editMarker(x,marker,index,change){
    let n=0,found=false;
    x.log=x.log.split("\n").map(line=>{
      const at=line.indexOf(marker);
      if(at<0||n++!==index)return line;
      const value=JSON.parse(line.slice(at+marker.length));change(value);found=true;
      return line.slice(0,at+marker.length)+JSON.stringify(value);
    }).join("\n");
    if(!found)throw Error("Synthetic marker not found: "+marker+"/"+index);
    refresh(x,U);
  }
  const stage="R95_HEAD117_STAGE ",accepted="R95_HEAD117_MODULE_ACCEPTED ";
  const bads=[
    ["wrong run",x=>x.identity.run_id++],
    ["wrong job",x=>x.identity.job_id++],
    ["wrong attempt",x=>x.identity.run_attempt++],
    ["wrong activation head",x=>x.identity.head="f".repeat(40)],
    ["wrong retained count",x=>x.scope.old_module_count=125],
    ["outside selected cohort append",x=>x.scope.targets.push(JSON.parse(JSON.stringify(x.scope.targets[0])))],
    ["wrong source core",x=>x.scope.source_commit="f".repeat(40)],
    ["wrong source bytes",x=>x.scope.targets[1].source_bytes++],
    ["wrong audit bytes",x=>x.scope.targets[2].audit_bytes++],
    ["nonfrozen scope",x=>x.scope.status="PREPARED"],
    ["terminal byte mismatch",x=>x.terminalPin.bytes++],
    ["terminal Git mismatch",x=>x.terminalOrigin.git_blob="f".repeat(40)],
    ["missing saved-original origin",x=>x.terminalOrigin=null],
    ["wrong saved-original commit",x=>x.terminalCommit.sha="f".repeat(40)],
    ["wrong saved-original tree",x=>x.terminalCommit.tree.sha="f".repeat(40)],
    ["wrong workflow name",x=>x.originalMetadata.run.name="SYNTHETIC wrong workflow"],
    ["wrong native step name",x=>x.originalMetadata.job.steps[2].name="SYNTHETIC wrong native step"],
    ["restoration not successful",x=>x.originalMetadata.job.steps[1].conclusion="failure"],
    ["duplicate compile marker",x=>{x.log+=x.log.split("\n").find(v=>v.includes(stage))+"\n";refresh(x,U);}],
    ["second accepted object corruption",x=>editMarker(x,accepted,1,a=>a.object.bytes++)],
    ["second accepted endpoints missing",x=>editMarker(x,accepted,1,a=>a.endpoints=[])],
    ["third accepted endpoint duplicated",x=>editMarker(x,accepted,2,a=>a.endpoints[1]=a.endpoints[0])],
    ["middle source identity changed",x=>editMarker(x,accepted,1,a=>a.source_sha256="f".repeat(64))],
    ["third dependency context changed",x=>editMarker(x,accepted,2,a=>a.dependency_context_sha256="f".repeat(64))],
    ["receipt count reduced",x=>editMarker(x,accepted,2,a=>a.stage_receipts.pop())],
    ["receipt hash changed",x=>editMarker(x,accepted,1,a=>a.stage_receipts[1].sha256="f".repeat(64))],
    ["success sorryAx marker",x=>editMarker(x,accepted,1,a=>a.observed_axioms[a.endpoints[0]]=["sorryAx"])],
    ["success sorryAx raw stage",x=>{x.log=x.log.replace("Classical.choice, Quot.sound, propext","sorryAx");refresh(x,U);}],
    ["replay changes middle object",x=>editMarker(x,stage,4,s=>s.object_hashes_after[targets[1].module].bytes++)],
    ["wrong direct new dependency",x=>editMarker(x,stage,3,s=>s.direct_dependency_bindings[targets[0].module].bytes++)],
    ["wrong stage target order",x=>editMarker(x,stage,3,s=>s.module=targets[2].module)],
    ["wrong official checker",x=>editMarker(x,accepted,2,a=>a.checker.sha256="f".repeat(64))],
    ["duplicate accepted marker",x=>{x.log+=x.log.split("\n").find(v=>v.includes(accepted))+"\n";refresh(x,U);}],
    ["malformed native marker",x=>{x.log+="R95_HEAD117_STAGE \n";refresh(x,U);}],
    ["duplicate stage JSON key",x=>{x.log=x.log.replace(/(R95_HEAD117_STAGE \{)/,'$1"name":"duplicate",');refresh(x,U);}],
    ["duplicate bundle",x=>{x.log+=x.log.split("\n").find(v=>v.includes("R95_HEAD117_BUNDLE "))+"\n";refresh(x,U);}],
    ["wrong transport mode",x=>editMarker(x,"R95_HEAD117_BUNDLE ",0,b=>b.mode="SYNTHETIC non-standalone")],
    ["later success cannot repair earlier failure",x=>{
      const failed=make(fixed,U,{failStage:3});
      const later=x.log.split("\n").filter(v=>v.includes(stage)||v.includes(accepted));
      x.log=failed.input.log+later.join("\n")+"\n";
      x.originalMetadata=failed.input.originalMetadata;refresh(x,U);
    }]
  ];
  const negativeSummaries=[];
  for(const [name,mutate]of bads){
    const f=make(fixed,U,{});mutate(f.input);const r=verify(f.input,staticText,U);
    check(name+" globally fails closed",!r.transcript_valid&&r.accepted_module_count===0&&
      r.accepted_endpoint_count===0&&r.accepted_authority.length===0&&r.partition===null);
    check(name+" records a blocker",r.checks_failed>0&&r.blockers.length>0);
    negativeSummaries.push({name,accepted:r.accepted_module_count,failures:r.checks_failed});
  }
  const f=make(fixed,U,{}),badStatic=staticText.replace('"retained_providers": 124','"retained_providers": 123'),
    r=verify(f.input,badStatic,U);
  check("compiled static mutation rejected",!r.transcript_valid&&r.accepted_module_count===0&&r.checks_failed>0);
  const empty=verify({schema:"p196-next-three-return-chain-union124-original-input-v1",log:null},staticText,U);
  check("pending actual input cannot claim authority",!empty.transcript_valid&&empty.accepted_module_count===0);
  return {schema:"p196-three-return-chain-synthetic-parser-checks-v1",synthetic_only:true,actual_original_calls:0,
    fixed_counts:fixed.fixed_counts,case_count:cases.length,negative_case_count:bads.length+2,
    checks_passed:rows.filter(x=>x.pass).length,checks_failed:rows.filter(x=>!x.pass).length,
    cases:caseSummaries,negative_cases:negativeSummaries,checks:rows};
}
module.exports={testThreeTargetParser};
