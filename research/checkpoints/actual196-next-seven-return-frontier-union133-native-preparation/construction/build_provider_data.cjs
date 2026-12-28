"use strict";
module.exports=function buildReceivedProviderData(args){
  const {H,descriptor,descriptorOrigin,caseObject,caseText,baseUnion,baseUnionOrigin,batchOrigin,custodyAdmissionOrigin,formalResultOrigin,targets,baselineProject}=args;
  const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canonical(a)===canonical(b),pin=t=>H(t),pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
  const require=(c,m)=>{if(!c)throw Error(m);};
  require(args.rootAdmissionConfirmed===true,"Root actual133 admission is required");
  for(const x of [descriptorOrigin,batchOrigin,custodyAdmissionOrigin])require(/^[a-f0-9]{40}$/.test(x.commit)&&typeof x.path==="string"&&x.path.length>0,"Actual immutable custody origin");
  const module="P196.Actual196NongrowthAdjacency.ZeroArmIncomingObstructions";
  require(descriptor.status==="VERIFIED"&&descriptor.schema==="p196-verified-original-modules-receiving-v2","Actual v2 descriptor");
  require(eq(descriptor.module_order,[module])&&descriptor.selected_member_count===10&&descriptor.original_stage_receipts===3,"Exact selected object and receipts");
  require(descriptor.historical_context_provider_count===132&&caseObject.original_old_module_count===132,"Historical132 context");
  require(eq(descriptor.original,caseObject.original)&&eq(descriptor.original_partition,caseObject.original_partition),"Same original partial run");
  require(eq(descriptor.expected_old_objects,caseObject.expected_old_objects),"Exact132 object map");
  require(eq(descriptor.accepted_records,caseObject.providers.map(p=>p.accepted_record)),"Exact accepted record");
  require(descriptor.carrier.format==="immutable-git-members"&&Object.keys(descriptor.carrier.members).length===10,"Exact immutable member carrier");
  require(eq(pick(descriptor.case_origin,["bytes","sha256","git_blob"]),pin(caseText)),"Whole CASE identity");
  require(descriptor.case_origin.commit===descriptor.carrier.commit,"Actual CASE carrier commit");
  require(baseUnion.provider_count===132&&baseUnion.providers.length===132&&!baseUnion.order.includes(module),"Literal132 base and new provider");
  const provider=caseObject.providers[0],memberOrigins=Object.fromEntries(Object.keys(provider.member_paths).map(role=>[role,descriptor.carrier.members[module+"/"+role]]));
  require(Object.values(memberOrigins).every(Boolean),"All seven provider member roles");
  for(const role of ["source","object"])require(eq(pick(memberOrigins[role],["bytes","sha256"]),pick(provider[role],["bytes","sha256"])),"Original "+role+" identity");
  const row={
    module,imports:provider.imports,
    source:{...pick(memberOrigins.source,["bytes","sha256","git_blob"]),original_source_authority:provider.source_authority,received_commit:memberOrigins.source.commit,received_path:memberOrigins.source.path,received_git_blob:memberOrigins.source.git_blob},
    object:memberOrigins.object,trace:null,accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",
    acceptance:{formal_result:{...formalResultOrigin,json_pointer:"/accepted/0"},identity:pick(caseObject.original,["run_id","job_id","run_attempt","head"]),record:provider.accepted_record,documentary_case_origin:descriptor.case_origin},
    transport_status:"VERIFIED_ACTUAL_RECEIVED_GIT_MEMBERS",descriptor_origin:descriptorOrigin,member_origins:memberOrigins,restoration:"received_zero_arm_incoming",
    source_file:"accepted-source-inputs/ZeroArmIncomingObstructions.lean.txt",original_target_index:1,accepted_proof_replay_allowed:false
  };
  const union={
    schema:"p196-original-provider-union133-v1",status:"VERIFIED_ACTUAL_RECEIVED_GIT_PROVIDER_UNION",
    provider_count:133,ready_provider_count:133,source_object_files:266,ready_source_object_files:266,
    base_provider_count:132,base_union_origin:baseUnionOrigin,base_rows_literal:true,standard_modules:baseUnion.standard_modules,
    order:baseUnion.order.concat(module),providers:baseUnion.providers.concat(row),
    accepted_module_rebuilds:0,accepted_module_replays:0,original_archive_requests:0,restoration_executed:false,
    received_group_descriptor:descriptorOrigin,received_batch_origin:batchOrigin,root_custody_admission_confirmed:true,custody_admission_origin:custodyAdmissionOrigin,
    qualification:"All132 baseline provider rows are literal. Only the accepted and actually received ZeroArmIncomingObstructions source/object pair is appended for import-only use. The remaining seven targets are not accepted by this data publication."
  };
  const unionText=JSON.stringify(union,null,2)+"\n";
  const measured=descriptorOrigin.bytes+Object.values(descriptor.carrier.members).reduce((n,x)=>n+x.bytes,0);
  const plan={
    schema:"p196-next-return-received-zero-arm-incoming-restoration-plan-v1",status:"VERIFIED_RECEIVED_MEMBERS",
    module_order:[module],provider_count_before:132,provider_count_after:133,extra_provider_count:1,
    source_object_files_before:264,source_object_files_added:2,source_object_files_after:266,
    base_union_pin:pick(baseUnionOrigin,["bytes","sha256","git_blob"]),complete_union_pin:pin(unionText),validator_pin:args.validatorPin,
    groups:[{case_id:caseObject.case_id,case_file:"received-zero-arm-incoming-groups/"+caseObject.case_id+"/CASE.json",case_pin:pin(caseText),module_order:[module],purpose:caseObject.purpose,
      original:caseObject.original,original_partition:caseObject.original_partition,historical_context_provider_count:132,selected_member_count:10,
      descriptor_origin:descriptorOrigin,case_origin:descriptor.case_origin,receiver_identity:descriptor.receiver,carrier:descriptor.carrier}],
    limits:{max_object_bytes:provider.object.bytes,max_metadata_bytes:1048576,max_total_bytes:16777216},
    measured_selected_and_descriptor_bytes:measured,measured_largest_object_bytes:provider.object.bytes,
    original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,canonical_keys_created:0,trace_files_created:0,ref_mutations:0,
    production_intake_performed_by_this_preparation:false,
    qualification:"One Root-admitted accepted provider is restored only from its immutable received members. The original132 context,10 selected members,three PASS receipts and exact direct imports are retained. The earlier132 restoration remains literal; this append performs no original request or accepted proof process."
  };
  require(measured<=plan.limits.max_total_bytes&&descriptorOrigin.bytes<=1048576,"New append fixed byte caps");
  const project=JSON.parse(JSON.stringify(baselineProject));
  Object.assign(project,{schema:"p196-next-seven-return-frontier-project-closure-v1",status:"READY_FIXED_SOURCE_API_CLOSURE",old_module_count:133,new_module_count:7,new_endpoint_count:16,new_native_stages:21,
    old_modules:union.providers.map(p=>pick(p,["module","imports","source","object","restoration","accepted_key","acceptance_kind"])),
    new_modules:targets.map(t=>pick(t,["module","imports","endpoints"])),project_order:union.order.concat(targets.map(t=>t.module)),
    provider_union_pin:pin(unionText),qualification:"Exact133 import-only providers are the historical132 plus one actually received zero-arm incoming object. The unchanged140-node/274-edge closure has seven remaining new modules. No accepted proof is rebuilt or replayed."});
  require(eq(project.project_order,baselineProject.project_order),"Whole140 topology order remains literal");
  const seen=new Set();for(const n of project.old_modules.concat(project.new_modules)){require(eq(project.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196."))),"Project edge identity");require(n.imports.filter(x=>x.startsWith("P196.")).every(d=>seen.has(d)),"Topological direct import");seen.add(n.module);}
  require(seen.size===140&&Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===274,"Exact graph140/274");
  return{union,unionText,plan,planText:JSON.stringify(plan,null,2)+"\n",project,projectText:JSON.stringify(project,null,2)+"\n",provider:row};
};
