function buildReceived174Bindings(I,A,H) {
  const clone=x=>JSON.parse(JSON.stringify(x)),json=x=>JSON.stringify(x,null,2)+"\n";
  const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
  const eq=(a,b)=>stable(a)===stable(b),check=(ok,m)=>{if(!ok)throw Error(m);};
  const pinEq=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  for(const [name,r]of Object.entries(I.records))check(pinEq(H(r.body),r.pin),"Complete input "+name);
  check(pinEq(H(I.installer_template),I.installer_template_pin),"Exact unarmed installer template");
  const C=JSON.parse(I.records.case.body),U=JSON.parse(I.records.union94.body),P=C.providers[0],module=P.module;
  check(C.case_id==="run-52137135594"&&C.providers.length===1&&C.selected_member_count===10,"Exact174 receiving group");
  check(module==="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile"&&P.original_target_index===1,"Exact first original target");
  check(U.provider_count===94&&U.providers.length===94&&U.order.length===94&&U.source_object_files===188,"Base94");
  check(eq(C.original_scope,JSON.parse(I.records.original_scope.body))&&pinEq(C.original_scope_pin,I.records.original_scope.pin),"Exact frozen SIX scope");
  const oldObjects=Object.fromEntries(U.providers.map(r=>[r.module,{bytes:r.object.bytes,sha256:r.object.sha256}]));
  check(eq(C.expected_old_objects,oldObjects),"Literal original94 object map");
  check(C.original_scope.targets.length===6&&C.original_old_module_count===94,"Original6/94");
  const accepted=JSON.parse(I.records.acceptance.body);
  check(accepted.length===1&&eq(accepted[0].original_acceptance,P.accepted_record),"Literal saved accepted174 record");
  const plan={schema:"p196-five-received-git1-restoration-plan-v1",status:"PENDING_ACTUAL_VERIFIED_RECEIVED174",module_order:[module],
    provider_count_before:94,extra_provider_count:1,provider_count_after:95,source_object_files_before:188,source_object_files_added:2,source_object_files_after:190,
    original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,canonical_keys_created:0,trace_files_created:0,
    production_intake_performed_by_this_preparation:false,base_union_pin:I.records.union94.pin,case_pin:I.records.case.pin,validator_pin:I.records.validator.pin,
    limits:{max_object_bytes:4194304,max_metadata_bytes:1048576,max_total_bytes:8388608},
    original:clone(C.original),original_partition:clone(C.original_partition),
    original_source_packet_commit:C.original_source_packet_commit,original_scope_pin:clone(C.original_scope_pin),
    original_dependency_context_sha256:C.dependency_context_sha256,
    original_source_authority:clone(P.source_authority),original_audit_authority:clone(P.audit_authority),
    descriptor_origin:null,case_origin:null,carrier:null,receiver_identity:null,
    accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",
    saved_acceptance_origin:{...I.records.acceptance.origin,...I.records.acceptance.pin},
    qualification:"Only a received immutable Git descriptor and its exact10 members can complete this plan. No original/archive/payload or proof process is requested by this builder."};
  const result={status:"PENDING_ACTUAL_VERIFIED_RECEIVED174",files:{"EXTRA_RECEIVED_GIT1_PLAN.json":json(plan),"restore_received_git1.py":I.installer_template,"validate_received_originals.py":I.records.validator.body,"RECEIVED174_ORIGINAL_CASE.json":I.records.case.body},read_addresses:[],bound_plan:false};
  check((I.installer_template.match(/^PLAN_PIN = None$/gm)||[]).length===1,"Single pending PLAN_PIN");
  if(A===null)return result;
  check(A&&typeof A==="object"&&A.descriptor&&A.carrier_metadata,"Actual received descriptor and Git metadata required");
  const R=A.descriptor,D=JSON.parse(R.body),origin=R.origin,meta=R.commit_metadata,carrierMeta=A.carrier_metadata;
  check(pinEq(H(R.body),origin),"Complete actual descriptor pin");
  check(/^[0-9a-f]{40}$/.test(origin.commit)&&meta.sha===origin.commit&&meta.tree&&/^[0-9a-f]{40}$/.test(meta.tree.sha),"Actual descriptor metadata");
  check(D.schema==="p196-verified-original-modules-receiving-v2"&&D.status==="VERIFIED","Actual v2 VERIFIED descriptor");
  check(D.case_id===C.case_id&&D.purpose===C.purpose&&eq(D.module_order,[module]),"Exact descriptor174 case");
  check(eq(D.original,C.original)&&eq(D.original_partition,C.original_partition)&&D.original_source_packet_commit===C.original_source_packet_commit,"Exact original authority");
  check(D.received_original_requests===1&&D.accepted_proof_processes===0&&D.native_processes===0&&D.ref_mutations===0,"Original receiving boundary");
  check(eq(D.canonical_keys,{[module]:null}),"No invented canonical key");
  check(eq(D.accepted_records,[P.accepted_record])&&eq(D.full_public_types,{[module]:P.full_type}),"Full accepted record/type custody");
  check(D.dependency_context_sha256===C.dependency_context_sha256&&D.historical_context_provider_count===94&&eq(D.expected_old_objects,C.expected_old_objects),"Literal historical94 context");
  check(D.selected_member_count===10&&D.original_stage_receipts===3,"Exact10/3");
  check(D.carrier.format==="immutable-git-members"&&carrierMeta.sha===D.carrier.commit&&carrierMeta.tree.sha===D.carrier.tree,"Actual carrier metadata");
  check(meta.parents.length===1&&meta.parents[0].sha===D.carrier.commit,"Descriptor sole carrier parent");
  check(origin.path===C.output_prefix+"/VERIFIED_ORIGINALS.json","Exact descriptor path");
  check(D.case_origin.commit===D.carrier.commit&&D.case_origin.path===C.output_prefix+"/CASE.json"&&pinEq(D.case_origin,I.records.case.pin),"Exact current CASE origin");
  check(D.receiver.reviewed_source_commit===I.receiver_source_commit&&/^[0-9a-f]{40}$/.test(D.receiver.head)&&Number.isSafeInteger(D.receiver.run_id)&&D.receiver.run_id>0&&D.receiver.run_attempt===1&&typeof D.receiver.job==="string"&&D.receiver.job.length>0,"Actual receiver identity");
  const provider={source:{bytes:P.source.bytes,sha256:P.source.sha256},object:clone(P.object),imports:clone(P.imports),accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"};
  check(eq(D.providers,{[module]:provider}),"Exact receiver verified provider");
  const wanted=Object.fromEntries(Object.entries(C.shared_member_paths));
  for(const [role,path]of Object.entries(P.member_paths))wanted[module+"/"+role]=path;
  check(eq(Object.keys(D.carrier.members).sort(),Object.keys(wanted).sort()),"Exact10 carrier roles");
  const memberOrigins=D.carrier.members;
  let total=origin.bytes;
  for(const [key,name]of Object.entries(wanted)){
    const o=memberOrigins[key],role=key.includes("/")?key.slice(key.lastIndexOf("/")+1):key;
    check(o.commit===D.carrier.commit&&o.path===C.output_prefix+"/members/"+name&&o.original_member===name,"Exact original member path "+key);
    check(Number.isSafeInteger(o.bytes)&&o.bytes>0&&o.bytes<=(role==="object"?4194304:1048576)&&/^[0-9a-f]{64}$/.test(o.sha256)&&/^[0-9a-f]{40}$/.test(o.git_blob),"Complete bounded member pin "+key);
    if(["source","audit"].includes(role))check(pinEq(o,P[role]),"Exact accepted text "+role);
    if(role==="object")check(o.bytes===P.object.bytes&&o.sha256===P.object.sha256,"Exact accepted object metadata");
    if(role.endsWith("_receipt"))check(o.sha256===P.accepted_record.stage_receipts.find(x=>x.name==="01-"+role.replace("_receipt","")).sha256,"Exact saved stage pin");
    if(role==="dependency_context")check(o.sha256===C.dependency_context_sha256,"Exact original dependency context");
    total+=o.bytes;
  }
  check(total<=8388608,"Fixed installer aggregate bound");
  Object.assign(plan,{status:"VERIFIED_RECEIVED_MEMBERS",descriptor_origin:clone(origin),case_origin:clone(D.case_origin),carrier:clone(D.carrier),receiver_identity:clone(D.receiver)});
  const planBody=json(plan),planPin=H(planBody),line="PLAN_PIN = "+JSON.stringify(planPin);
  const installer=I.installer_template.replace("PLAN_PIN = None",line);
  check(installer.replace(line,"PLAN_PIN = None")===I.installer_template,"PLAN_PIN-only exact inverse");
  const row={module,imports:clone(P.imports),source:clone(memberOrigins[module+"/source"]),object:clone(memberOrigins[module+"/object"]),
    restoration:"received_git1",accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",
    acceptance:{original:clone(P.accepted_record),accepted_record_origin:clone(memberOrigins[module+"/accepted_record"]),
      source_origin:clone(P.source_authority),audit_origin:clone(P.audit_authority),descriptor_origin:clone(origin),
      stage_receipts:Object.fromEntries(["compile","replay","audit"].map(k=>[k,clone(memberOrigins[module+"/"+k+"_receipt"])])),
      native_replayed_here:false,original_record_unchanged:true}};
  const union=clone(U);
  Object.assign(union,{schema:"p196-five-source-provider-union95-v1",status:"VERIFIED_RECEIVED_PROVIDER_MANIFEST_NATIVE_RESTORATION_PENDING",
    provider_count:95,order:U.order.concat(module),providers:U.providers.concat(row),base_provider_count:94,base_source_object_files:188,
    extra_provider_count:1,extra_source_object_files:2,source_object_files:190,base_union_pin:clone(I.records.union94.pin),
    extra_received_descriptor:clone(origin),extra_plan_origin:null,extra_plan_pin:planPin,inherited_received_git3_provider_count:3,
    production_restoration_by_this_preparation:false,original_artifact_requests:0,accepted_proof_processes:0,native_processes:0});
  check(eq(union.providers.slice(0,94),U.providers)&&eq(union.order.slice(0,94),U.order),"All94 literal provider rows preserved");
  check(new Set(union.order).size===95&&union.providers.length===95,"Exact95 unique closure");
  const addresses=[{role:"received174_descriptor",...clone(origin),content_kind:"utf8"},...Object.entries(memberOrigins).map(([role,o])=>({role,...clone(o),content_kind:role.endsWith("/object")?"opaque":"utf8"}))];
  check(addresses.length===11&&new Set(addresses.map(r=>r.commit+"\n"+r.path)).size===11,"Exactly11 unique current cache read addresses");
  check(addresses.filter(r=>r.content_kind==="opaque").length===1,"One opaque accepted object, metadata only");
  return {status:"ACTUAL_RECEIVED174_PLAN_AND_INSTALLER_BOUND",bound_plan:true,plan_pin:planPin,installer_pin:H(installer),read_addresses:addresses,
    files:{"EXTRA_RECEIVED_GIT1_PLAN.json":planBody,"restore_received_git1.py":installer,"validate_received_originals.py":I.records.validator.body,
      "RECEIVED174_ORIGINAL_CASE.json":I.records.case.body,"PROVIDER_UNION95.json":json(union),
      "RECEIVED174_READ_ADDRESSES.json":json({schema:"p196-five95-received174-read-addresses-v1",addresses,opaque_payload_reads_by_builder:0}),
      "RECEIVED174_BINDING_DELTA.json":json({schema:"p196-five95-received174-binding-delta-v1",before_template_pin:H(I.installer_template),after_installer_pin:H(installer),
        exact_before:"PLAN_PIN = None",exact_after:line,inverse_exact:true,plan_pin:planPin,descriptor_origin:origin,
        actual_descriptor_metadata:meta,actual_carrier_metadata:carrierMeta,original_requests:0,native_processes:0,opaque_payload_reads:0})}};
}
