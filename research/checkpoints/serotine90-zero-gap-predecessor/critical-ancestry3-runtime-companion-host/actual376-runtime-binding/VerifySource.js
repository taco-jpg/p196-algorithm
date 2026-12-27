"use strict";
/* Source-only binding review. This does not execute the Python host, any native
   verifier/decoder, a historical gate, a provider call, or an actual fixture. */
function verifyCriticalAncestry3Actual376BindingSource(input, U) {
  const checks=[];
  function need(ok,name,detail){if(!ok)throw Error(name+(detail?" | "+String(detail):""));checks.push({name,status:"PASS"});}
  function norm(r){return {bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256};}
  function canonical(v){if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";if(v!==null&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";return JSON.stringify(v);}
  function eq(a,b){return canonical(a)===canonical(b);}
  function ident(body){return norm(U.rawIdentity(U.utf8Encode(body,33554432)));}
  function verify(w,name,pin){
    need(w&&typeof w.body==="string"&&w.record&&Number.isSafeInteger(w.record.bytes),name+":complete body");
    const r=ident(w.body);need(eq(r,norm(w.record)),name+":bytes/SHA/Git");
    if(pin)need(r.computed_git_blob===pin,name+":frozen pin");
    return w.body;
  }
  function json(w,name,pin){return JSON.parse(verify(w,name,pin));}
  function original(w,name,pin){
    const raw=verify(w,name,pin),p=U.parseLosslessJSON(raw);
    need(p.statistics.tagged_numbers===0,name+":exact safe-integer metadata");
    return p.value;
  }
  function onlyChanges(a,b,allowed,name){
    const differences=[];
    function walk(x,y,path){
      if(eq(x,y))return;
      if(x&&y&&typeof x==="object"&&typeof y==="object"&&!Array.isArray(x)&&!Array.isArray(y)){
        const keys=new Set([...Object.keys(x),...Object.keys(y)]);
        for(const k of keys)walk(x[k],y[k],path+"/"+k);
      }else differences.push(path);
    }
    walk(a,b,"");
    need(eq(differences.slice().sort(),allowed.slice().sort()),name+":exact changed leaves",JSON.stringify(differences));
    return differences;
  }
  need(input.schema==="p196-critical-ancestry3-actual376-runtime-binding-source-input-v1","input schema");
  verify(input.utility,"byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const oldIndex=json(input.baseline_index,"literal baseline index","3796080a68d1f632b8cf8c8e898ccedb991a9839");
  const inverse=json(input.full_inverse,"whole positioned inverse","94140af87e6a65aef1dd197de658886506ef7b65");
  const actual=json(input.genuine_actual376_host_input,"genuine Root HostInput","dc1d5afa183b4bd96205b86100819e4347eb6335");
  const review=json(input.genuine_actual376_host_review,"genuine PASS470 result","b54a522a4865b371ae363e9db8292ad8eaf53d25");
  const selectedPins={
    authority:"88233106440bb30bff9fa38678509b641c10c665",
    spec:"acfd6a9f62dc65e6a29bded72f945ec82d1992a3",
    controller:"6c1a5e4e3e27b37e6afd9c981267adbc866980be",
    workflow:"5958f4028e35c1040731592155cba341d24f36dc",
    inactive:"67f247804f464ea96c08122f2c529f927df1c5d5"
  };
  const oldPins={
    authority:"0ba38c8c2d5109ed52373435ddf12917d0139061",
    spec:"5b8826bf0e73eb23177db0ad2d0125c624c9f23f",
    controller:"1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b",
    workflow:"20d2f3f434f1f12d520885ff941d4381d1fbcec9",
    inactive:"2a0b20e69c261bbe18b16027a4c818cc9c34a06c"
  };
  need(inverse.pairs.length===5&&inverse.literal_sources.length===18,"five changed derivations/eighteen literal supplied sources");
  need(Object.keys(inverse.pool).length===28,"twenty-eight complete inverse pool bodies");
  for(const [pin,w] of Object.entries(inverse.pool))verify(w,"inverse pool "+pin,pin);
  function get(r){const w=inverse.pool[r.body_ref];need(!!w&&eq(w.record,r.record),"complete inverse reference "+r.body_ref);return w;}
  const old={},now={},byRole={};let stages=0;
  for(const p of inverse.pairs){
    need(!byRole[p.role]&&Object.prototype.hasOwnProperty.call(selectedPins,p.role),"unique changed role "+p.role);byRole[p.role]=p;
    const b=get(p.before),a=get(p.after);
    need(b.record.computed_git_blob===oldPins[p.role]&&a.record.computed_git_blob===selectedPins[p.role],"exact before/after "+p.role);
    need(eq(a.record,input.selected[p.role]),"selected record "+p.role);
    old[p.role]=b;now[p.role]=a;
    let current=b.body;
    for(let i=0;i<p.stages.length;i++){
      const d=p.stages[i];stages++;
      need(d.position===i+1&&Number.isSafeInteger(d.offset_utf16)&&d.offset_utf16>=0,"position sequence "+p.role+"/"+i);
      need(eq(ident(current),d.before_record),"forward preimage "+p.role+"/"+i);
      need(U.utf8Encode(current.slice(0,d.offset_utf16),33554432).length===d.offset_utf8,"exact byte offset "+p.role+"/"+i);
      need(current.slice(d.offset_utf16,d.offset_utf16+d.before.length)===d.before,"exact removed span "+p.role+"/"+i);
      current=current.slice(0,d.offset_utf16)+d.after+current.slice(d.offset_utf16+d.before.length);
      need(eq(ident(current),d.after_record),"forward postimage "+p.role+"/"+i);
    }
    need(current===a.body,"whole forward result "+p.role);
    for(let i=p.stages.length-1;i>=0;i--){
      const d=p.stages[i];
      need(current.slice(d.offset_utf16,d.offset_utf16+d.after.length)===d.after,"exact inverse span "+p.role+"/"+i);
      current=current.slice(0,d.offset_utf16)+d.before+current.slice(d.offset_utf16+d.after.length);
      need(eq(ident(current),d.before_record),"inverse postimage "+p.role+"/"+i);
    }
    need(current===b.body,"whole inverse result "+p.role);
  }
  need(stages===21&&inverse.counts.positioned_stages===21,"twenty-one exact positioned spans");
  const spec=JSON.parse(now.spec.body),oldSpec=JSON.parse(old.spec.body),authority=JSON.parse(now.authority.body),template=JSON.parse(old.authority.body),inactive=JSON.parse(now.inactive.body),oldInactive=JSON.parse(old.inactive.body);
  const directory="research/checkpoints/serotine90-zero-gap-predecessor/critical-ancestry3-runtime-companion-host";
  need(byRole.authority.before_path===directory+"/authority/RuntimeCompanionAuthority.template.json"&&byRole.authority.after_path===directory+"/authority/runtime-companion.original.json","authority derived without deleting its template");
  need(byRole.authority.kind==="DERIVE_GENUINE_METADATA_AUTHORITY_KEEP_TEMPLATE","authority provenance class");
  for(const p of inverse.pairs.filter(p=>p.role!=="authority"))need(p.before_path===p.after_path,"same destination "+p.role);
  need(spec.state==="ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3","bound historical parent state");
  const specChanged=onlyChanges(oldSpec,spec,[
    "/state","/parent/source_commit","/parent/base_commit","/parent/run_id","/parent/job_id","/parent/attempt","/parent/terminal_conclusion",
    "/parent/artifact/id","/parent/artifact/bytes","/parent/artifact/sha256","/parent/artifact_name",
    "/parent/manifest_record","/parent/primary_artifact/id","/parent/primary_artifact/bytes","/parent/primary_artifact/sha256",
    "/parent/primary_binding_record","/parent/primary_payload_files","/parent/root_runtime_authority_record","/parent/observed_selection"
  ],"spec delta");
  need(now.controller.body===old.controller.body.replace('SPEC_GIT = "'+oldPins.spec+'"','SPEC_GIT = "'+selectedPins.spec+'"'),"host has only dependent SPEC_GIT change");
  need(old.controller.body.split('SPEC_GIT = "'+oldPins.spec+'"').length===2,"unique host spec pin");
  need(now.workflow.body===old.workflow.body.replace(oldPins.controller,selectedPins.controller).replace(oldPins.spec,selectedPins.spec),"workflow has only host/spec pin propagation");
  need(old.workflow.body.split(oldPins.controller).length===2&&old.workflow.body.split(oldPins.spec).length===2,"unique workflow dependent pins");
  onlyChanges(oldInactive,inactive,["/workflow_git_blob","/spec_git_blob","/controller_git_blob","/parent_artifact_id"],"inactive activation delta");
  need(inactive.state==="INACTIVE_SOURCE_ONLY","current activation remains inactive");
  for(const field of ["base_commit","root_host_review","fresh_carrier_clearance"])need(inactive[field]===null,"current activation NULL "+field);
  need(inactive.workflow_git_blob===selectedPins.workflow&&inactive.spec_git_blob===selectedPins.spec&&inactive.controller_git_blob===selectedPins.controller,"all dependent activation pins");
  need(inactive.parent_artifact_id===17981385223,"activation binds only the new companion");
  need(Object.values(spec.future).every(x=>x===null),"all future current execution fields NULL");
  need(spec.output_raw_contract.current_artifact===null&&spec.output_raw_contract.current_binding_record===null&&spec.output_raw_contract.current_native_originals===null,"all current output observations NULL");
  need(spec.parent.archive_body_held===false,"companion ZIP body remains unheld");
  need(spec.parent.native_admission_required===false&&spec.parent.project_objects_to_install===1,"runtime custody requires no parent native admission");
  need(eq(spec.source_files,oldSpec.source_files),"all eighteen supplied source records literal");
  need(eq(spec.component,oldSpec.component)&&eq(spec.foundation,oldSpec.foundation),"native component and Foundation authority literal");
  for(const k of ["runtime","runtime_helper","native_limits","native_group_caps","native_prior_debits","compact320","transport","limits","counts","host_binding_export","output_raw_contract","producer","paths","current_job_metadata","workflow"])
    need(eq(spec[k],oldSpec[k]),"literal frozen field "+k);
  const supplied=new Set();
  for(const r of inverse.literal_sources){
    need(!supplied.has(r.path),"unique literal source path "+r.path);supplied.add(r.path);
    const row=spec.source_files.find(x=>x.path===r.path);
    need(!!row&&eq(norm(row),r.record)&&r.body_ref===r.record.computed_git_blob,"exact supplied source "+r.path);
    need(inverse.pool[r.body_ref].record.computed_git_blob===row.computed_git_blob,"complete supplied source body "+r.path);
  }
  need(spec.component.controller.computed_git_blob==="b9b2bc84d84000076dd5ae0182e6e7ce0e767464"&&spec.component.scope.computed_git_blob==="e0a1225ace0de40d1951a16058f9a1fc9fba61eb"&&spec.component.inactive_binding.computed_git_blob==="d21657b1df0faacb9db44839eab82a5d9d1cbaa3","native b9b2/e0a/d216 untouched");
  const c=spec.counts;
  need(c.new_modules===3&&c.full_endpoints===6&&c.explicit_arguments===27&&c.native_stages===9,"fixed three/six/twenty-seven/nine");
  need(c.retained_parent_objects===1&&c.retained_parent_context_files===2&&c.initial_objects===1&&c.initial_context_files===8&&c.final_objects===4&&c.final_context_files===11,"strict Foundation one/two to one/eight to four/eleven");
  need(c.old25_restoration===0&&c.old31_restoration===0&&c.accepted_dependency_native_runs===0,"zero unrelated parent-object restoration and accepted reruns");
  need(spec.output_raw_contract.native_members===67&&spec.output_raw_contract.separate_host_binding_members===2,"native67 plus separate2 unchanged");
  need(eq(spec.native_group_caps,{wall_seconds:1200,cpu_seconds:1200})&&eq(spec.native_prior_debits,{attempts:0,wall_seconds:0,cpu_seconds:0}),"1200 cumulative group with zero prior");
  need(spec.native_limits.virtual_memory_bytes===8589934592&&spec.native_limits.threads===1&&spec.native_limits.per_audit_wall_seconds===60,"strict8GiB oneCPU audit60 unchanged");
  const p=spec.parent;
  need(authority.schema===template.schema&&authority.state==="ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY","existing authority schema and bound custody-only state");
  need(eq(authority.producer_source,template.producer_source)&&eq(authority.producer_source,Object.fromEntries(["host","spec","workflow","selector"].map(k=>[k,spec.producer[k]]))),"exact unchanged recovery372 producer source");
  const expectedExecution={source_commit:"b966b92ce697b154df10f020e3bef3b7d739b009",base_commit:"21bc79f10bd21aa147a27621f6d991bc1aa21132",run_id:52120507222,job_id:161164041588,attempt:1,terminal_conclusion:"success"};
  need(eq(authority.producer_execution,expectedExecution),"genuine historical actual376 tuple");
  need(eq(authority.producer_execution,Object.fromEntries(Object.keys(expectedExecution).map(k=>[k,p[k]]))),"parent matches authority execution");
  const originalExpected={...expectedExecution,terminal_outcome:"SUCCESS"};delete originalExpected.terminal_conclusion;
  need(eq(actual.execution,originalExpected)&&eq(review.execution,originalExpected),"Root input and result exact actual376 execution");
  need(review.status==="PASS_GENUINE_FOUNDATION_FULL93_RECOVERY372_HOST_OUTPUT_BOUNDARY_NATIVE_ADMISSION_PENDING"&&review.check_count===470&&review.native_admission===false,"reuse exact Root470 custody result without native admission");
  need(review.optional_companion.status==="SELECTED_AND_UPLOADED_METADATA_ONLY","observed companion selection/upload metadata status");
  need(review.optional_companion.manifest_body_held===false&&review.optional_companion.manifest_identity_is_selector_report_only===true,"reported-only manifest identity");
  need(review.optional_companion.artifact_payload_acquired===false&&review.optional_companion.archive_payload_identity_authenticated===false&&review.optional_companion.exact_member_bijection_verified_from_archive===false,"no archive-body or member-bijection claim");
  need(review.output_zip_body_requests===0&&review.optional_companion.current_archive_requests===0,"zero current archive acquisitions in supplied Root review");
  const authNames=["terminal_jobs","artifacts","primary_custody_marker","selector_marker"];
  need(eq(Object.keys(authority.originals).sort(),authNames.slice().sort()),"exact four original observation bodies");
  const originalPins={terminal_jobs:"b5d53ca363ebfc98593cc630c1ceb2de0a38655d",artifacts:"fe24f7b8038152eac55aa754e12eb803deb990eb",primary_custody_marker:"56b02767a81edf0eba78575a7faa5b5852f7d4da",selector_marker:"104cfb7f969906815bf329e70b8d498ab49c7356"};
  const observed={};
  for(const name of authNames){
    const row=authority.originals[name];
    need(eq(Object.keys(row).sort(),["body","record"]),name+":original row schema");
    observed[name]=original(row,"original "+name,originalPins[name]);
    need(row.record.bytes<=spec.limits.small_json_bytes,name+":original byte cap");
  }
  need(authority.originals.terminal_jobs.body===actual.terminal_jobs.body&&eq(authority.originals.terminal_jobs.record,norm(actual.terminal_jobs.record)),"jobs complete literal original from supplied HostInput");
  need(authority.originals.artifacts.body===actual.artifacts_metadata_original.body&&eq(authority.originals.artifacts.record,norm(actual.artifacts_metadata_original.record)),"artifacts complete literal original from supplied HostInput");
  const log=verify(actual.original_log,"complete supplied original LOG","1f45682067d3fee558c024df356856d5d5b3e588");
  need(eq(authority.original_log_record,norm(actual.original_log.record)),"closed LOG reference exact");
  const markerSources=[
    ["primary_custody_marker",spec.producer.custody_marker,review.original_markers.custody],
    ["selector_marker",spec.producer.selector_marker,review.optional_companion.selection_marker]
  ];
  for(const [name,prefix,held] of markerSources){
    const rows=log.split(/\r?\n/).filter(line=>line.includes(" "+prefix+" "));
    need(rows.length===1,"unique genuine LOG marker "+name);
    const payload=rows[0].slice(rows[0].indexOf(" "+prefix+" ")+prefix.length+2);
    need(payload===authority.originals[name].body&&payload===held.raw,"literal exact LOG payload "+name);
    need(eq(authority.originals[name].record,norm(held.record)),"original marker identity "+name);
  }
  const jobs=observed.terminal_jobs;
  need(jobs.total_count===1&&jobs.jobs.length===1,"one exact terminal producer job");
  const job=jobs.jobs[0];
  for(const [key,want] of Object.entries({id:p.job_id,run_id:p.run_id,run_attempt:1,head_sha:p.source_commit,head_branch:spec.branch,status:"completed",conclusion:p.terminal_conclusion,workflow_name:spec.producer.workflow_identity.name,name:spec.producer.workflow_identity.job_name}))need(job[key]===want,"producer original job "+key);
  for(const title of ["Upload whole primary with exact compact25 and current full93 custody","Select exact runtime companion after complete primary custody","Upload complete runtime-only companion"]){
    const found=job.steps.filter(x=>x.name===title);
    need(found.length===1&&found[0].status==="completed"&&found[0].conclusion==="success","genuine terminal step "+title);
  }
  const metadata=observed.artifacts;
  need(metadata.total_count===2&&metadata.artifacts.length===2&&new Set(metadata.artifacts.map(x=>x.id)).size===2,"complete two artifact metadata originals");
  for(const [role,authRole,prefix,id,size,digest] of [
    ["artifact","companion_artifact","companion_artifact_name_prefix",17981385223,622667940,"6eed7fd0379bfab3565953467bc2acf56e48343e7c197b10c5deadecf47100a4"],
    ["primary_artifact","primary_artifact","primary_artifact_name_prefix",17980569407,10399673700,"1dac065673ca1300ce74d382e6ee42a0ac1637fbdc87b17cbe90a057c2d9ba40"]
  ]){
    const rows=metadata.artifacts.filter(x=>x.id===id);need(rows.length===1,"genuine artifact "+role);
    const row=rows[0],expected={id,bytes:size,sha256:digest},name=spec.producer[prefix]+p.run_id+"-1";
    need(eq(p[role],expected),"bound artifact identity "+role);
    need(row.size_in_bytes===size&&row.digest==="sha256:"+digest&&row.expired===false&&row.name===name,"original artifact metadata "+role);
    need(row.workflow_run.id===p.run_id&&row.workflow_run.head_sha===p.source_commit&&row.workflow_run.head_branch===spec.branch,"original artifact execution "+role);
    need(eq(authority[authRole],role==="artifact"?{...expected,name}:expected),"authority artifact projection "+role);
  }
  need(p.artifact_name==="foundation-full93-runtime-52120507222-1"&&p.artifact.id!==p.primary_artifact.id,"new companion is distinct from primary");
  need(p.artifact.bytes<=spec.limits.parent_max_archive_bytes&&p.artifact.bytes<=1073741824,"finite1GiB companion intake cap");
  need(![17786433755,17951617177,17951910982,17949691791,17969286790,17971991313,17972463584,17975892589,17977269883].includes(p.artifact.id),"no historical endpoint selected");
  const custody=observed.primary_custody_marker,selection=observed.selector_marker;
  need(custody.status==="COMPLETE_OUTPUT_INVENTORY"&&custody.files===642&&p.primary_payload_files===642&&authority.primary_payload_files===642,"genuine complete primary inventory count642");
  need(custody.custody_errors===0&&custody.unverified_files===0&&eq(custody.fallback_upload_paths,[]),"zero reported primary custody omissions");
  need(custody.whole_current372_verified===true&&custody.retained_compact320_verified===true,"original source custody flags");
  need(eq(custody.request_counts,{current_job_metadata_requests:1,parent_archive_endpoint_requests:1,parent_storage_transfers:1}),"original producer request counts only");
  need(custody.native_acceptance===false,"custody marker claims no native acceptance");
  need(selection.status==="SELECTED_COMPLETE_RUNTIME_COMPANION"&&selection.primary_artifact_id===p.primary_artifact.id&&selection.primary_retained===true,"exact runtime companion selection");
  need(selection.complete_artifact_regular_files===3&&selection.complete_uncompressed_bytes===622667490&&selection.complete_uncompressed_bytes<=spec.limits.parent_expanded_bytes,"three selected members and finite expansion report");
  need(selection.provider_requests===0&&selection.native_processes===0&&selection.native_acceptance===false,"selector has zero new request/native credit");
  need(eq(selection.compact_record,spec.producer.compact_record)&&eq(selection.compact_record,spec.compact320.whole_record),"exact retained compact320 identity");
  for(const [name,r] of [["manifest_record",selection.manifest_record],["primary_binding_record",selection.primary_binding_record]]){
    need(eq(authority[name],r)&&eq(p[name],r),"reported original identity "+name);
    need(Number.isSafeInteger(r.bytes)&&r.bytes>0&&/^[a-f0-9]{40}$/.test(r.computed_git_blob)&&/^[a-f0-9]{64}$/.test(r.sha256),"complete reported fingerprint "+name);
  }
  need(eq(custody.binding_record,selection.primary_binding_record),"selector/custody exact primary-binding agreement");
  need(eq(authority.manifest_record,{bytes:1699,computed_git_blob:"958cf80a11ad6690592e88cf653f495884d48c81",sha256:"d89f73f69d55c1a73d1e6d50ec97816aa7fae9ef468075f30aae5d1d22e59188"}),"reported manifest pin");
  need(eq(authority.primary_binding_record,{bytes:179014,computed_git_blob:"ae87331247ec67110cfe42860079bf31d64b8f3b",sha256:"769bbc9d4e8742db2390f14a493bcdde0e62cf8fb8d5182bf6f953f06319d1ad"}),"reported primary-binding pin");
  need(authority.companion_selected===true&&authority.primary_upload_success===true&&authority.companion_upload_success===true,"authority selected/uploaded flags from originals");
  need(authority.native_admission_claimed===false&&authority.project_objects_to_install===1,"no parent native admission and sole Foundation copy");
  need(p.observed_selection===true&&p.selection_required===true&&p.regular_files===3&&p.archive_prefix==="","existing exact companion input convention");
  need(eq(p.root_runtime_authority_record,now.authority.record)&&p.root_runtime_authority_file===directory+"/authority/runtime-companion.original.json","root authority exact path and complete pin");
  need(now.authority.record.bytes<=spec.limits.root_authority_bytes&&authority.manifest_record.bytes<=spec.limits.manifest_bytes&&authority.primary_binding_record.bytes<=spec.limits.primary_binding_bytes,"existing finite original-record bounds");
  need(authority.qualification.includes("unrequested and unheld")&&authority.qualification.includes("selector/custody reports only")&&authority.qualification.includes("Native admission is false"),"truthful bound-authority qualification");
  for(const key of ["host","spec","workflow"]){
    const body=verify(actual["host_"+(key==="workflow"?"workflow":key==="host"?"source":"spec")],"held producer "+key,spec.producer[key].computed_git_blob);
    need(eq(ident(body),spec.producer[key]),"producer full byte identity "+key);
  }
  const selectorBody=verify(actual.host_selector,"held producer selector",spec.producer.selector.computed_git_blob);
  need(eq(ident(selectorBody),spec.producer.selector),"producer selector full byte identity");
  need(now.controller.body.includes('template.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)')&&now.controller.body.includes('"Only two activation paths may change"'),"unchanged inactive-to-two-path activation gate");
  need(now.controller.body.includes('validate_root_authority(spec, authority_raw)')&&now.controller.body.includes('require(len(records) == 22'),"unchanged exact authority and22-source preflight");
  need(!spec.source_files.some(x=>x.path===p.root_runtime_authority_file),"authority has a separate nonalias preflight path");
  need(eq(spec.host_binding_export,{...oldSpec.host_binding_export}),"both separate original exports unchanged");
  need(spec.host_binding_export.prefix==="ANCESTRY3_HOST_BINDING"&&spec.host_binding_export.first_transfer_id===9100000000&&spec.host_binding_export.maximum_files===2,"unchanged binding/copy decoder contract");
  need(Object.values(input.operations).every(x=>x===0),"all prohibited or inherited gate operations remain zero");
  need(eq(oldIndex.selected.controller,old.controller.record)&&eq(oldIndex.selected.spec,old.spec.record)&&eq(oldIndex.selected.workflow,old.workflow.record)&&eq(oldIndex.selected.inactive,old.inactive.record),"baseline selected index matches complete before-bodies");
  return {
    schema:"p196-critical-ancestry3-actual376-runtime-binding-source-checks-v1",
    status:"PASS_BOUND_PAST_RUNTIME_METADATA_CURRENT_ACTIVATION_INACTIVE",
    checks,check_count:checks.length,
    selected:Object.fromEntries(Object.entries(now).map(([k,w])=>[k,w.record])),
    historical_execution:expectedExecution,
    companion_artifact:authority.companion_artifact,
    primary_artifact:authority.primary_artifact,
    four_original_observations:Object.fromEntries(authNames.map(k=>[k,authority.originals[k].record])),
    root_host_input:input.genuine_actual376_host_input.record,root_host_review:input.genuine_actual376_host_review.record,
    original_log:authority.original_log_record,
    reported_only:{manifest_record:authority.manifest_record,primary_binding_record:authority.primary_binding_record,bodies_held:false,archive_member_bijection_verified:false},
    inverse:{record:input.full_inverse.record,pairs:5,positioned_stages:stages,literal_supplied_sources:18,complete_pool_bodies:28},
    native_scope:{modules:3,full_endpoints:6,arguments:27,stages:9,raw_originals:67,separate_originals:2,parent_objects:1,parent_files:2,initial_objects:1,initial_files:8,final_objects:4,final_files:11},
    current_activation:inactive,
    native_admission_claimed:false,
    artifact_or_log_acquisitions:0,
    current_native_actual_or_decoder_invocations:0,
    old_gate_reexecutions:0,
    qualification:"Source binding and authentic saved historical metadata only. The complete original bodies remain literal. Reported manifest/primary-binding identities do not imply held bodies, archive authentication, native acceptance, current execution or activation. No historical gate was rerun."
  };
}
