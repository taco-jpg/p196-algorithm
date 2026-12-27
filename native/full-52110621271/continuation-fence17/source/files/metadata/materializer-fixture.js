return async function runSyntheticFenceFixtures({materializerRaw, manifestRaw, transition, identityUTF8}) {
  const need=(ok,label)=>{if(!ok)throw Error(label);};
  const sorted=v=>Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v;
  const encoded=v=>JSON.stringify(sorted(v),null,2)+"\n";
  const clone=v=>JSON.parse(JSON.stringify(v));
  const same=(a,b)=>encoded(a)===encoded(b);
  const materialize=new Function(materializerRaw)();
  const expectedDonor=JSON.parse(materializerRaw.match(/const expectedDonor = (\{[^\n]+\});/)[1]);
  const expectedManifest=JSON.parse(materializerRaw.match(/const expectedManifest = (\{[^\n]+\});/)[1]);
  const originalManifest=JSON.parse(manifestRaw),policy="compiler_policy_transition.py";
  const pair=side=>({bytes:transition[side].bytes,sha256:transition[side].sha256});
  const outcomes=[];
  const cases=["valid","donor-bytes","donor-sha","donor-extra","current-bytes","current-sha",
    "reverse","same-old","same-new","donor-missing","unchanged-control","runtime-policy"];
  for(const kind of cases){
    const manifest=clone(originalManifest),controls=Object.fromEntries(manifest.files.map(r=>[r.path,{bytes:r.bytes,sha256:r.sha256}]));
    controls[policy]=pair("before");
    for(const name of ["compilation_progress.py","cache_metadata_preflight.py","test_compiler_policy_transition.py","workflow.yml.in"])
      controls[name]={bytes:1,sha256:"d".repeat(64)};
    const donor={
      schema_version:1,purpose:"SYNTHETIC_SMALL_FIXTURE_NOT_AN_ACTUAL_BINDING",
      candidate_commit:manifest.actual_candidate.commit,candidate_tree:manifest.actual_candidate.tree,
      main_updated:false,source:{synthetic_only:true,not_the_real_source_map:true},
      compiler_policy_execution:{mode:"same-policy-build-progress",cache_restore_allowed:true,
        cache_fallback_allowed:false,compilation_progress_only:true,inherited_replay_acceptance:false,
        fresh_official_replays_required:manifest.donor.source_counts.active_modules,
        accepted_unchanged_count_required:0,source_state_sha256:"a".repeat(64)},
      runtime_contract:{compiler_policy:clone(manifest.compiler_policy)},
      control_files:controls,native_command:["synthetic-only-never-executed"],cache_epoch:"synthetic-only"
    };
    const active=manifest.files.find(r=>r.path===policy);
    if(kind==="donor-bytes")donor.control_files[policy].bytes++;
    if(kind==="donor-sha")donor.control_files[policy].sha256="e".repeat(64);
    if(kind==="donor-extra")donor.control_files[policy].unbound=true;
    if(kind==="current-bytes")active.bytes++;
    if(kind==="current-sha")active.sha256="f".repeat(64);
    if(kind==="reverse"){donor.control_files[policy]=pair("after");Object.assign(active,pair("before"));}
    if(kind==="same-old")Object.assign(active,pair("before"));
    if(kind==="same-new")donor.control_files[policy]=pair("after");
    if(kind==="donor-missing")delete donor.control_files[policy];
    if(kind==="unchanged-control")donor.control_files["prepare_runtime.py"].sha256="9".repeat(64);
    if(kind==="runtime-policy")donor.runtime_contract.compiler_policy.compiler_argv_prefix=["-j2"];
    const oldRaw=encoded(donor),mRaw=encoded(manifest);
    // Identity checks are explicit synthetic unit-test seams, not an assertion
    // that these small fixture strings are the authentic10.6MiB donor/manifest.
    const fixtureIdentity=raw=>raw===oldRaw?expectedDonor:raw===mRaw?expectedManifest:identityUTF8(raw);
    let result=null,error=null;
    try{result=await materialize({completeDonorRaw:oldRaw,manifestRaw:mRaw,identityUTF8:fixtureIdentity});}
    catch(e){error=String(e.message);}
    if(kind==="valid"){
      need(result&&error===null,"valid transition rejected");
      need(result.spans.length===2&&result.inverse.length===2,"only two top-level values");
      const after=JSON.parse(result.complete_after_utf8);
      need(same(after.control_files[policy],pair("after")),"exact new policy row");
      for(const key of ["schema_version","purpose","candidate_commit","candidate_tree","source",
                        "runtime_contract","native_command","cache_epoch","main_updated"])
        need(same(after[key],donor[key]),"preserved "+key);
      let cursor=0,out="";
      for(const span of result.inverse){need(result.complete_after_utf8.slice(span.offset,span.offset+span.old.length)===span.old,"inverse preimage");out+=result.complete_after_utf8.slice(cursor,span.offset)+span.new;cursor=span.offset+span.old.length;}
      out+=result.complete_after_utf8.slice(cursor);need(out===oldRaw,"whole synthetic inverse");
      for(const key of ["source_approval","input_approval","authority","controller","activation","native_result"])
        need(result[key]===null,"fixture cannot issue "+key);
      outcomes.push({case:kind,status:"passed",expected:"admitted exact tuple pair; whole two-field inverse",result_identity:result.after,source_map_real:false});
    }else{
      need(result===null&&error!==null,"invalid transition admitted: "+kind);
      outcomes.push({case:kind,status:"passed",expected:"rejected",observed_error:error});
    }
  }
  return {schema:"p196.compiler-policy.fence17.synthetic-materializer-fixtures.v1",
    status:"PASSED_SYNTHETIC_DATA_ONLY",cases:outcomes,case_count:outcomes.length,
    complete_donor_identity_mocked:true,complete_manifest_identity_mocked:true,
    actual_large_binding_read:false,actual_binding_materialized:false,
    python_tests_executed:false,native_commands:0,network_calls:0,authority_issued:false,
    qualification:"These small synthetic fixtures exercise the actual JS materializer after explicit mocked identity seams. They neither authenticate nor construct a real donor, complete source map, Root authority or native attempt."};
};