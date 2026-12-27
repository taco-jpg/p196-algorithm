function verifyRemainingThreeActualControlSource(I,U){
  const checks=[];const req=(value,label)=>{if(!value)throw Error(label);checks.push(label);};
  const norm=r=>({bytes:r.bytes??r.size,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
  const same=(a,b)=>U.equalLosslessValues(a,b);
  const identity=raw=>U.rawIdentity(U.utf8Encode(raw,33554432));
  function authenticated(x,label){req(x&&typeof x.raw==="string",label+" full body");U.assertIdentity(identity(x.raw),norm(x.record),label);checks.push(label+" exact bytes");return x.raw;}
  req(I.schema==="p196-remaining3-actual-host-control-source-input-v1","Exact source input schema");
  const before=authenticated(I.baseline_verifier,"Historical352 host verifier");
  const oldDecoder=authenticated(I.baseline_binding_decoder,"Historical binding decoder");
  const oldInput=JSON.parse(authenticated(I.baseline_actual352_input,"Whole unchanged historical352 input"));
  const current=authenticated(I.selected.verifier,"Selected current host verifier");
  const decoder=authenticated(I.selected.binding_decoder,"Selected binding decoder");
  const template=JSON.parse(authenticated(I.selected.template,"NULL actual input template"));
  const decoderTemplate=JSON.parse(authenticated(I.selected.decoder_template,"NULL decoder template"));
  const contract=JSON.parse(authenticated(I.selected.contract,"Literal output contract"));
  const inverse=JSON.parse(authenticated(I.selected.inverse,"Whole positioned construction inverse"));
  const host=authenticated(I.producer.host,"Literal10d55 producer");
  const spec=JSON.parse(authenticated(I.producer.spec,"Literal e0c10 specification"));
  const workflow=authenticated(I.producer.workflow,"Literal f852 workflow");
  const inactive=JSON.parse(authenticated(I.producer.inactive,"Exact inactive binding"));
  authenticated(I.producer.root_source_review,"Source-only Root host review45");
  authenticated(I.producer.host_peer_index,"Host independent index45");
  req(I.baseline_verifier.record.computed_git_blob==="402940043d7615e859f396dd5e1596f2e469d0fb","Exact historical65 checker pin");
  req(I.baseline_actual352_input.record.computed_git_blob==="2dc9b1432d8e4ed624703f989422c61845e07a1f","Exact historical actual352 input pin");
  req(I.baseline_binding_decoder.record.computed_git_blob==="dd5ab8b8ed55a02dc1694733b35572ba9d680a4d","Exact original dd5 decoder");
  req(I.producer.host.record.computed_git_blob==="10d55ad4a6961cbcbe0646502c0c8a0d7ad85ef7"&&
      I.producer.spec.record.computed_git_blob==="e0c10ee8dc97df1f5ebffbbf8b98369a697d6cba"&&
      I.producer.workflow.record.computed_git_blob==="f8523b6343f5ca0bc253f330115292eaa87ea5bc","Exact three producer controls");
  req(inactive.state==="INACTIVE_SOURCE_ONLY"&&inactive.base_commit===null&&inactive.root_host_review===null&&inactive.fresh_carrier_clearance===null,"Original inactive source control unbound");
  req(inactive.parent_artifact_id===17966102054&&spec.parent.artifact.id===17966102054,"Current parent352 selected only");
  const wanted={new_modules:3,full_endpoints:5,explicit_arguments:60,native_stages:9};
  req(same(spec.component.unchanged_scope,wanted)&&same(contract.scope.modules,3)&&contract.scope.arguments===60,"Literal current3/5/60/9");
  req(spec.counts.parent_objects===31&&spec.counts.parent_context_files===80&&spec.counts.initial_context_files===86&&spec.counts.final_objects===34&&spec.counts.final_context_files===89,"Exact source-only31/80 to31/86 to34/89");
  req(spec.component.native_prior_debits.wall_seconds===662&&spec.component.native_prior_debits.cpu_seconds===605,"Literal historical aggregate debits");
  req(spec.component.native_group_caps.wall_seconds===1200&&spec.component.native_group_caps.cpu_seconds===1200,"Unchanged1200 group");
  const sourcePaths=new Set(spec.source_files.map(x=>x.path));for(const k of ["controller_path","spec_path","inactive_path"])sourcePaths.add(spec.workflow[k]);sourcePaths.add(spec.parent.root_custody_review_file);
  req(sourcePaths.size===110&&current.includes("source.value.selected_files===110"),"Exact107 plus3 source marker count");
  req(spec.companion.enabled===false&&inactive.optional_companion_disabled===true&&!workflow.includes("Select bounded companion"),"Producer has no companion selection");
  req(current.includes('I.artifacts_metadata.total_count===1')&&current.includes('artifacts.length===1')&&!current.includes('SELECTED_COMPLETE_COMPANION'),"New verifier requires one primary only");
  req(current.includes('original18-remaining3-retained352-')&&workflow.includes('name: original18-remaining3-retained352-'),"Exact primary artifact name");
  req(current.includes('REMAINING3_CURRENT352_SOURCE')&&host.includes('print("REMAINING3_CURRENT352_SOURCE '),"Exact source marker");
  req(current.includes('REMAINING3_CURRENT352_CUSTODY')&&host.includes('print("REMAINING3_CURRENT352_CUSTODY '),"Exact complete-custody marker");
  req(current.includes('c.whole_current352_verified===true')&&host.includes('"whole_current352_verified":verified'),"Exact genuine current352 custody field");
  req(current.includes('ROOT_BOUND_ONE_CURRENT352_PRIMARY_FOR_REMAINING3')&&host.includes('ROOT_BOUND_ONE_CURRENT352_PRIMARY_FOR_REMAINING3'),"Actual activation state joins producer");
  req(current.includes('ab792e63ca6808caaec6aedf4abdd597b8cb82b8')&&I.producer.inactive.record.computed_git_blob==='ab792e63ca6808caaec6aedf4abdd597b8cb82b8',"Exact two-path before-binding pin");
  req(current.includes('I.activation_delta.length===2')&&current.includes('x.before===null')&&current.includes('x.after.sha===a.workflow_git_blob'),"Two-path future activation boundary preserved");
  req(current.includes('for(const n of [2,3,5,6])')&&current.includes('x.number===4'),"Actual workflow source/native/collector/upload stage numbers");
  req(current.includes('workflowId.computed_git_blob==="f8523b6343f5ca0bc253f330115292eaa87ea5bc"'),"Complete current workflow hash required");
  req(spec.output_raw_contract.success_native_originals===70&&spec.output_raw_contract.success_native_members.length===70&&new Set(spec.output_raw_contract.success_native_members).size===70,"Literal native70 distinct set");
  req(current.includes("native.files.length<=70")&&current.includes('native.files.length===70')&&current.includes('spec.output_raw_contract.success_native_members.slice().sort()'),"Partial max70/full70 exact names gate");
  req(contract.originals.total_distinct_success_files===72&&contract.originals.binding_count===2&&same(contract.originals.success_native_members,spec.output_raw_contract.success_native_members),"Native70 plus two separate originals");
  req(same(contract.originals.separate_bindings,spec.host_binding_export.members)&&spec.host_binding_export.prefix==="REMAINING3_HOST_BINDING","Exact two binding names and prefix");
  req(decoder.includes('REMAINING3_HOST_BINDING_(BEGIN|CHUNK|COMPLETE|EXPORT)')&&decoder.includes('v.transfer_id-8700000000'),"Exact distinct frames and transfer range");
  req(decoder.includes('p196-remaining3-host-original-component-bindings-export-v1')&&decoder.includes('p196-remaining3-host-binding-originals-decoded-v1'),"Both literal new decoder schemas");
  req(oldDecoder.includes('report.native31_members_added===0')&&!decoder.includes('report.native31_members_added')&&decoder.includes('report.native_raw_members_added===0'),"Only genuine report counter selected");
  req(decoder.includes('native31_files_added:0')&&current.includes('bindings.native31_files_added===0'),"Separate legacy zero output counter preserved and understood");
  const report=JSON.parse(oldInput.binding_decoder.body).reports[0].report;
  req(report.native_raw_members_added===0&&!Object.hasOwn(report,"native31_members_added"),"Historical original report demonstrates the actual field");
  req(/"native_raw_members_added":\s*0/.test(host)&&current.includes('exportReport.native_raw_members_added===0'),"Current literal producer and host check use the same report field");
  req(decoder.includes('expected.require_both===true')&&decoder.includes('reports.length===1')&&decoder.includes('files.length===2&&incomplete.length===0'),"Strict complete-two-report gate remains");
  req(decoder.includes('U.assertIdentity(record,normalize(t.begin.record)')&&decoder.includes('equal(header,t.begin)')&&decoder.includes('U.decodeCanonicalBase64(v.base64)'),"Complete original frame identity/chunk joins retained");
  req(decoder.includes('frameBytes<=4194304&&frameCount<=180')&&decoder.includes('r.bytes<=1048576')&&decoder.includes('total<=2097152'),"Finite frame and raw bounds retained");
  req(decoder.includes('12288')&&decoder.includes('16384')&&decoder.includes('33554432'),"Fixed chunk and original LOG caps retained");
  req(decoder.includes('original.replace(/^\\uFEFF/,"")'),"Original leadingBOM parsing preserves whole original bytes");
  req(decoder.includes('U.parseLosslessJSON(body)')&&decoder.includes('U.equalBytes(U.utf8Encode(body),raw)'),"Exact original UTF8 and lossless JSON parsing retained");
  req(current.includes('binding_export_report_raw_body:"NOT_EXPORTED_REPORT_METADATA_ONLY_NO_RESERIALIZED_RAW_HASH_CLAIM"'),"No invented raw binding-report body");
  req(current.includes('output_manifest_body:"NO_OPTIONAL_SELECTION_MANIFEST_BY_REVIEWED_SOURCE"')&&current.includes('primary_binding_body:"ARTIFACT_ONLY"'),"Truthful unheld current custody bodies");
  req(current.includes('I.current_output_archive_body_requests===0')&&current.includes('I.current_output_archive_bodies_held===false')&&current.includes('I.original_log_acquisition_requests===1'),"Actual intake counters remain required observations");
  req(current.includes('native_admission:false')&&current.includes('NATIVE_ADMISSION_PENDING'),"Host control does not admit native mathematics");
  req(Object.keys(template.execution).length===6&&Object.values(template.execution).every(x=>x===null),"All future execution valuesNULL");
  for(const k of ["terminal_jobs","activation","fresh_clearance","original_log","native_decoder","binding_decoder","artifacts_metadata_original"])req(template[k].body===null&&template[k].record===null,"Unbound authentic current input "+k);
  for(const k of ["activation_delta","artifacts_metadata","current_output_archive_body_requests","current_output_archive_bodies_held","original_log_acquisition_requests"])req(template[k]===null,"Unobserved current fieldNULL "+k);
  for(const[k,p]of[["host_source","host"],["host_spec","spec"],["host_workflow","workflow"],["root_source_review","root_source_review"]])req(template[k].body===I.producer[p].raw&&same(norm(template[k].record),norm(I.producer[p].record)),"Literal fixed template body "+k);
  req(decoderTemplate.log===null&&decoderTemplate.expected.source_commit===null&&decoderTemplate.expected.run_id===null&&decoderTemplate.expected.attempt===null&&decoderTemplate.expected.log_record===null&&decoderTemplate.expected.require_both===true,"No decoder fixture and strict invocation template");
  req(inverse.pairs.length===5&&inverse.counts.stages===34&&inverse.counts.positions===36,"Complete5/34/36 inverse boundary");
  let stages=0,positions=0;
  for(const pair of inverse.pairs){
    U.assertIdentity(identity(pair.before.raw),norm(pair.before.record),"before "+pair.path);
    U.assertIdentity(identity(pair.after.raw),norm(pair.after.record),"after "+pair.path);
    let forward=pair.before.raw;
    for(const st of pair.stages){
      req(same(identity(forward),norm(st.before)),"Positioned before identity "+st.label);
      for(const n of [...st.positions].reverse()){req(forward.slice(n,n+st.old.length)===st.old,"Exact forward span "+st.label+" "+n);forward=forward.slice(0,n)+st.new+forward.slice(n+st.old.length);}
      req(same(identity(forward),norm(st.after)),"Positioned after identity "+st.label);
      stages++;positions+=st.positions.length;
    }
    req(forward===pair.after.raw,"Whole forward body "+pair.path);
    let backward=pair.after.raw;
    for(const st of [...pair.stages].reverse()){
      for(const n of st.positions.map((p,j)=>p+j*(st.new.length-st.old.length)).reverse()){
        if(backward.slice(n,n+st.new.length)!==st.new)throw Error("Inverse span "+st.label);
        backward=backward.slice(0,n)+st.old+backward.slice(n+st.new.length);
      }
    }
    req(backward===pair.before.raw,"Whole inverse body "+pair.path);
  }
  req(stages===34&&positions===36,"All positioned stages verified in both directions");
  req(inverse.pairs[0].before.raw===before&&inverse.pairs[0].after.raw===current&&inverse.pairs[1].before.raw===oldDecoder&&inverse.pairs[1].after.raw===decoder,"Old/new verifier and decoder correspondence");
  new Function(current);new Function(decoder);checks.push("Both JavaScript sources syntax-constructed; neither target entry invoked");
  req(Object.values(I.operations).every(v=>v===0),"No actual/fixture/provider/native/ref/old-suite actions");
  req(Object.values(contract.operations).every(v=>v===0),"Contract keeps all current invocation/action counts zero");
  return {schema:"p196-remaining3-actual-host-control-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_SYNTHETIC_INVOCATION",
    check_count:checks.length,checks,verifier:I.selected.verifier.record,decoder:I.selected.binding_decoder.record,
    inverse:I.selected.inverse.record,scope:{modules:3,endpoints:5,arguments:60,stages:9,native_originals:70,separate_bindings:2},
    actual_verifier_invocations:0,decoder_invocations:0,synthetic_invocations:0,provider_requests:0,native_runs:0,
    current_execution:null,current_native_acceptance:null};
}
