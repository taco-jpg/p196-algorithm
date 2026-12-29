"use strict";
module.exports=function buildReceivedReturnFrontierFive(args){
  const {H,descriptor,descriptorOrigin,caseObject,caseText,baseUnion,baseUnionOrigin,batchOrigin,custodyAdmissionOrigin,formalResultOrigin,formalResult,targets,baselineProject}=args;
  const canonical=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canonical(a)===canonical(b),pin=t=>H(t),pick=(x,ks)=>Object.fromEntries(ks.map(k=>[k,x[k]]));
  const require=(c,m)=>{if(!c)throw Error(m);};
  require(args.rootAdmissionConfirmed===true,"Root actual138 admission is required");
  for(const x of [descriptorOrigin,batchOrigin,custodyAdmissionOrigin,formalResultOrigin])require(/^[a-f0-9]{40}$/.test(x.commit)&&typeof x.path==="string"&&x.path.length>0,"Actual immutable custody origin");
  const modules=["P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction","P196.Actual196NongrowthAdjacency.OneFiveTwelveNineIncoming","P196.Actual196NongrowthAdjacency.TenThirteenEightReturnObstruction","P196.Actual196NongrowthAdjacency.TenThirteenSixteenReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSevenFourthSeventeenLowerBound"];
  require(descriptor.status==="VERIFIED"&&descriptor.schema==="p196-verified-original-modules-receiving-v2","Actual v2 descriptor");
  require(eq(descriptor.module_order,modules)&&descriptor.selected_member_count===38&&descriptor.original_stage_receipts===15,"Exact selected object and receipts");
  require(descriptor.historical_context_provider_count===133&&caseObject.original_old_module_count===133,"Historical133 context");
  require(eq(descriptor.original,caseObject.original)&&eq(descriptor.original_partition,caseObject.original_partition),"Same original partial run");
  require(eq(descriptor.expected_old_objects,caseObject.expected_old_objects),"Exact133 object map");
  require(eq(descriptor.accepted_records,caseObject.providers.map(p=>p.accepted_record)),"Exact accepted record");
  require(descriptor.carrier.format==="immutable-git-members"&&Object.keys(descriptor.carrier.members).length===38,"Exact immutable38-member carrier");
  require(eq(pick(descriptor.case_origin,["bytes","sha256","git_blob"]),pin(caseText)),"Whole CASE identity");
  require(descriptor.case_origin.commit===descriptor.carrier.commit,"Actual CASE carrier commit");
  require(baseUnion.provider_count===133&&baseUnion.providers.length===133&&modules.every(m=>!baseUnion.order.includes(m)),"Literal133 base and five new providers");
  require(eq(caseObject.providers.map(p=>p.module),modules),"Exact ordered five CASE providers");
  require(eq(formalResult.verified_accepted_modules,modules)&&formalResult.accepted_module_count===5&&formalResult.accepted_endpoint_count===13,"Saved first-five acceptance");
  require(eq(formalResult.accepted,caseObject.providers.map(p=>p.accepted_record)),"Actual acceptance and received CASE agree");
  const rows=caseObject.providers.map((provider,index)=>{
  const module=provider.module;
  const memberOrigins=Object.fromEntries(Object.keys(provider.member_paths).map(role=>[role,descriptor.carrier.members[module+"/"+role]]));
  require(Object.keys(memberOrigins).length===7&&Object.values(memberOrigins).every(Boolean),"All seven provider member roles");
  for(const role of ["source","object"])require(eq(pick(memberOrigins[role],["bytes","sha256"]),pick(provider[role],["bytes","sha256"])),"Original "+role+" identity");
  const row={
    module,imports:provider.imports,
    source:{...pick(memberOrigins.source,["bytes","sha256","git_blob"]),original_source_authority:provider.source_authority,received_commit:memberOrigins.source.commit,received_path:memberOrigins.source.path,received_git_blob:memberOrigins.source.git_blob},
    object:memberOrigins.object,trace:null,accepted_key:null,acceptance_kind:"ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT",
    acceptance:{formal_result:{...formalResultOrigin,json_pointer:"/accepted/"+index},identity:pick(caseObject.original,["run_id","job_id","run_attempt","head"]),record:provider.accepted_record,documentary_case_origin:descriptor.case_origin},
    transport_status:"VERIFIED_ACTUAL_RECEIVED_GIT_MEMBERS",descriptor_origin:descriptorOrigin,member_origins:memberOrigins,restoration:"received_return_frontier_five",
    source_file:"accepted-source-inputs/"+module.split(".").pop()+".lean.txt",original_target_index:index+1,accepted_proof_replay_allowed:false
  };
  require(provider.accepted_record.stage_receipts.length===3&&provider.accepted_record.stage_receipts.every(r=>r.status==="PASS"),"Three literal original PASS receipts");
  return row;
  });
  const union={
    schema:"p196-original-provider-union138-v1",status:"VERIFIED_ACTUAL_RECEIVED_GIT_PROVIDER_UNION",
    provider_count:138,ready_provider_count:138,source_object_files:276,ready_source_object_files:276,
    base_provider_count:133,base_union_origin:baseUnionOrigin,base_rows_literal:true,standard_modules:baseUnion.standard_modules,
    order:baseUnion.order.concat(modules),providers:baseUnion.providers.concat(rows),
    accepted_module_rebuilds:0,accepted_module_replays:0,original_archive_requests:0,restoration_executed:false,
    received_group_descriptor:descriptorOrigin,received_batch_origin:batchOrigin,root_custody_admission_confirmed:true,custody_admission_origin:custodyAdmissionOrigin,
    qualification:"All133 baseline rows remain literal. Exactly five accepted and actually received providers are appended import-only. The two remaining targets are not accepted by this data publication."
  };
  const unionText=JSON.stringify(union,null,2)+"\n";
  const measured=descriptorOrigin.bytes+Object.values(descriptor.carrier.members).reduce((n,x)=>n+x.bytes,0);
  const maxObject=Math.max(...caseObject.providers.map(p=>p.object.bytes));
  require(targets.length===2&&targets.reduce((n,t)=>n+t.endpoints.length,0)===3,"Fixed2/3 target closure");
  const plan={
    schema:"p196-next-return-received-return-frontier-five-restoration-plan-v1",status:"VERIFIED_RECEIVED_MEMBERS",
    module_order:modules,provider_count_before:133,provider_count_after:138,extra_provider_count:5,
    source_object_files_before:266,source_object_files_added:10,source_object_files_after:276,
    base_union_pin:pick(baseUnionOrigin,["bytes","sha256","git_blob"]),complete_union_pin:pin(unionText),validator_pin:args.validatorPin,
    groups:[{case_id:caseObject.case_id,case_file:"received-return-frontier-five-groups/"+caseObject.case_id+"/CASE.json",case_pin:pin(caseText),module_order:modules,purpose:caseObject.purpose,
      original:caseObject.original,original_partition:caseObject.original_partition,historical_context_provider_count:133,selected_member_count:38,
      descriptor_origin:descriptorOrigin,case_origin:descriptor.case_origin,receiver_identity:descriptor.receiver,carrier:descriptor.carrier}],
    limits:{max_object_bytes:maxObject,max_metadata_bytes:1048576,max_total_bytes:16777216},
    measured_selected_and_descriptor_bytes:measured,measured_largest_object_bytes:maxObject,
    original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,canonical_keys_created:0,trace_files_created:0,ref_mutations:0,
    production_intake_performed_by_this_preparation:false,
    qualification:"Five Root-admitted providers are restored only from immutable received members. The original133 context,38 selected members,15 PASS receipts and exact direct imports are retained. Earlier133 restoration remains literal; no original request or accepted proof process is performed."
  };
  require(measured<=plan.limits.max_total_bytes&&descriptorOrigin.bytes<=1048576,"New append fixed byte caps");
  const project=JSON.parse(JSON.stringify(baselineProject));
  Object.assign(project,{schema:"p196-next-two-return-frontier-project-closure-v1",status:"READY_FIXED_SOURCE_API_CLOSURE",old_module_count:138,new_module_count:2,new_endpoint_count:3,new_native_stages:6,
    old_modules:union.providers.map(p=>pick(p,["module","imports","source","object","restoration","accepted_key","acceptance_kind"])),
    new_modules:targets.map(t=>pick(t,["module","imports","endpoints"])),project_order:union.order.concat(targets.map(t=>t.module)),
    provider_union_pin:pin(unionText),qualification:"Exact138 import-only providers are the literal133 plus five actually received objects. The unchanged140-node/274-edge closure has two remaining modules. No accepted proof is rebuilt or replayed."});
  require(eq(project.project_order,baselineProject.project_order),"Whole140 topology order remains literal");
  const seen=new Set();for(const n of project.old_modules.concat(project.new_modules)){require(eq(project.project_edges[n.module],n.imports.filter(x=>x.startsWith("P196."))),"Project edge identity");require(n.imports.filter(x=>x.startsWith("P196.")).every(d=>seen.has(d)),"Topological direct import");seen.add(n.module);}
  require(seen.size===140&&Object.values(project.project_edges).reduce((n,x)=>n+x.length,0)===274,"Exact graph140/274");
  return{union,unionText,plan,planText:JSON.stringify(plan,null,2)+"\n",project,projectText:JSON.stringify(project,null,2)+"\n",providers:rows};
};
