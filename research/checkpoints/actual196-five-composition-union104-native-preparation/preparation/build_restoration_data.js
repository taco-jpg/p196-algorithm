function buildFive104RestorationData(I,H) {
 const json=x=>JSON.stringify(x,null,2)+"\n", clone=x=>JSON.parse(JSON.stringify(x));
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const require=(c,m)=>{if(!c)throw Error(m);},eq=(a,b)=>stable(a)===stable(b),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const base=JSON.parse(I.base_union),prospective=JSON.parse(I.prospective),bindings=JSON.parse(I.bindings);
 require(base.provider_count===94&&base.source_object_files===188&&base.providers.length===94,"Exact original94");
 require(eq(prospective.providers.slice(0,94),base.providers)&&eq(prospective.order.slice(0,94),base.order),"Literal94 provider preservation");
 const existing=bindings.providers.filter(p=>p.existing_carrier),received=bindings.providers.filter(p=>!p.existing_carrier);
 require(existing.length===4&&received.length===6&&prospective.provider_count===104,"Fixed4 plus6 extras");
 const excluded="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile";
 require(!prospective.order.includes(excluded),"Accepted174 excluded");
 const by=Object.fromEntries(bindings.providers.map(p=>[p.module,p]));
 const current=clone(prospective.providers),currentBy=Object.fromEntries(current.map(p=>[p.module,p]));
 const files={"PROVIDER_UNION94.json":I.base_union};
 const existingPlan={schema:"p196-five104-existing-git4-restoration-plan-v1",status:"VERIFIED_EXISTING_GIT_MEMBERS",
   provider_count_before:94,provider_count_after:98,source_object_files_before:188,source_object_files_added:8,source_object_files_after:196,
   module_order:existing.map(p=>p.module),providers:[],original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,
   canonical_keys_created:0,trace_files_created:0,ref_mutations:0,production_intake_performed_by_this_preparation:false,
   limits:{max_object_bytes:4194304,max_metadata_bytes:1048576,max_total_bytes:8388608},
   base_union_pin:H(I.base_union),historical_source_intake:I.intake_origin};
 for(const p of existing){
   const row=currentBy[p.module],carrier=p.existing_carrier;
   require(p.accepted_record.module===p.module&&p.accepted_record.canonical_replay_key===null&&carrier.accepted_key===null,"Exact existing standalone authority");
   require(eq(row.acceptance_record,p.accepted_record)&&eq(pair(row.source),pair(carrier.members.source))&&eq(pair(row.object),pair(carrier.members.object)),"Existing source/object/record identity");
   require(Object.keys(carrier.members).length===10&&p.saved_stage_records.length===3,"Ten existing original members/three stages");
   row.restoration="existing_git4";row.acceptance_kind="ORIGINAL_STANDALONE_ACCEPTANCE_EXISTING_GIT";
   row.transport_status="ACTUAL_EXISTING_GIT_MEMBERS";row.transport_members=clone(carrier.members);
   existingPlan.providers.push({module:p.module,imports:p.imports,accepted_key:null,
     acceptance_kind:row.acceptance_kind,production_intake_performed_by_this_preparation:false,
     source:pair(carrier.members.source),object:pair(carrier.members.object),audit:pair(carrier.members.audit),
     endpoints:p.accepted_record.endpoints,full_type:p.full_type,accepted_record:p.accepted_record,
     run_identity:carrier.run_identity,dependency_context:carrier.dependency_context,
     saved_stage_records:p.saved_stage_records,carrier_commit:carrier.commit,members:carrier.members});
 }
 const union98={legacy_module_count:base.legacy_module_count,legacy_graft_count:base.legacy_graft_count,legacy_modules:base.legacy_modules,standard_modules:base.standard_modules,base94_metadata:Object.fromEntries(Object.entries(base).filter(([k])=>!["order","providers"].includes(k))),original_artifact_requests:0,accepted_proof_processes:0,native_processes:0,canonical_keys_recomputed:false,new_trace_files:false,original196_status:"UNDECIDED",schema:"p196-five104-intermediate-union98-v1",status:"PREPARED_EXACT_ACCEPTED_UNION_NATIVE_RESTORATION_PENDING",
   provider_count:98,source_object_files:196,order:[...base.order,...existing.map(p=>p.module)],
   providers:[...clone(base.providers),...existing.map(p=>clone(currentBy[p.module]))],
   base_provider_count:94,base_source_object_files:188,extra_provider_count:4,extra_source_object_files:8,
   base_union_pin:H(I.base_union),production_restoration_by_this_preparation:false};
 files["PROVIDER_UNION98.json"]=json(union98);
 existingPlan.complete_union_pin=H(files["PROVIDER_UNION98.json"]);
 files["EXTRA_EXISTING_GIT4_PLAN.json"]=json(existingPlan);
 const receivedPlan={schema:"p196-five104-received-git6-restoration-plan-v1",status:"VERIFIED_RECEIVED_MEMBERS",
   provider_count_before:98,provider_count_after:104,source_object_files_before:196,source_object_files_added:12,source_object_files_after:208,
   module_order:[],groups:[],original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,
   canonical_keys_created:0,trace_files_created:0,ref_mutations:0,production_intake_performed_by_this_preparation:false,
   limits:{max_object_bytes:4194304,max_metadata_bytes:1048576,max_total_bytes:16777216},
   base_union_pin:H(files["PROVIDER_UNION98.json"]),validator_pin:H(I.validator),historical_source_intake:I.intake_origin};
 const seen=new Set(),available=new Map(union98.providers.map(p=>[p.module,{source:pair(p.source),object:pair(p.object)}]));
 for(const input of I.groups){
   const d=JSON.parse(input.descriptor),c=JSON.parse(input.case);
   require(d.schema==="p196-verified-original-modules-receiving-v2"&&d.status==="VERIFIED","Actual verified v2 group");
   require(d.carrier.commit===input.carrier_commit&&d.case_origin.commit===input.carrier_commit,"Exact received carrier");
   require(eq(d.case_origin,input.case_origin)&&eq(H(input.case),Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,d.case_origin[k]]))),"Whole original CASE");
   require(eq(d.module_order,c.providers.map(p=>p.module))&&eq(d.original,c.original)&&eq(d.original_partition,c.original_partition),"Original group partition/order");
   require(d.received_original_requests===1&&d.accepted_proof_processes===0&&d.native_processes===0&&d.ref_mutations===0,"Actual one acquisition/data-only receiving");
   require(Object.keys(d.carrier.members).length===3+7*c.providers.length&&d.selected_member_count===c.selected_member_count,"Exact group role count");
   require(d.historical_context_provider_count===c.original_old_module_count&&eq(d.expected_old_objects,c.expected_old_objects),"Historical context retained");
   const caseFile="received-groups/"+c.case_id+"/CASE.json";files[caseFile]=input.case;
   receivedPlan.groups.push({case_id:c.case_id,case_file:caseFile,case_pin:H(input.case),
     descriptor_origin:input.descriptor_origin,case_origin:input.case_origin,receiver_identity:d.receiver,
     original:d.original,original_partition:d.original_partition,carrier:d.carrier,module_order:d.module_order,
     historical_context_provider_count:d.historical_context_provider_count,selected_member_count:d.selected_member_count});
   for(const p of c.providers){
     require(!seen.has(p.module)&&by[p.module]&&!by[p.module].existing_carrier&&!available.has(p.module),"Exact unique received provider");
     seen.add(p.module);
     const row=currentBy[p.module],accepted=by[p.module];
     require(eq(p.accepted_record,accepted.accepted_record)&&eq(pair(row.source),pair(p.source))&&eq(pair(row.object),p.object),"Preserved received acceptance identity");
     require(eq(p.imports,row.imports)&&eq(d.providers[p.module].source,pair(p.source))&&eq(d.providers[p.module].object,p.object),"Received source/object/import projection");
     for(const dep of p.imports)require(available.has(dep)&&eq(available.get(dep),p.direct_dependency_pins[dep]),"Current exact direct dependency "+p.module+"/"+dep);
     row.restoration="received_git6";row.acceptance_kind="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT";
     row.transport_status="ACTUAL_RECEIVED_GIT_MEMBERS";
     row.object={...row.object,...d.carrier.members[p.module+"/object"],body_read:false};
     row.transport_source=clone(d.carrier.members[p.module+"/source"]);
     row.received_descriptor_origin=clone(input.descriptor_origin);row.received_case_origin=clone(input.case_origin);
     row.received_carrier={commit:d.carrier.commit,tree:d.carrier.tree};
     receivedPlan.module_order.push(p.module);
     available.set(p.module,{source:pair(p.source),object:p.object});
   }
 }
 require(seen.size===6&&eq([...seen].sort(),received.map(p=>p.module).sort())&&available.size===104,"Exact received6/current104 closure");
 const union104={legacy_module_count:base.legacy_module_count,legacy_graft_count:base.legacy_graft_count,legacy_modules:base.legacy_modules,standard_modules:base.standard_modules,base94_metadata:Object.fromEntries(Object.entries(base).filter(([k])=>!["order","providers"].includes(k))),original_artifact_requests:0,accepted_proof_processes:0,native_processes:0,canonical_keys_recomputed:false,new_trace_files:false,original196_status:"UNDECIDED",schema:"p196-five-composition-union104-v1",status:"PREPARED_EXACT_ACCEPTED_UNION_NATIVE_RESTORATION_PENDING",
   provider_count:104,source_object_files:208,order:prospective.order,providers:current,
   base_provider_count:94,base_source_object_files:188,extra_provider_count:10,extra_source_object_files:20,
   existing_git4_provider_count:4,received_git6_provider_count:6,
   base_union_pin:H(I.base_union),intermediate_union_pin:H(files["PROVIDER_UNION98.json"]),
   production_restoration_by_this_preparation:false,accepted174_included:false,received_groups:receivedPlan.groups.map(g=>({case_id:g.case_id,descriptor_origin:g.descriptor_origin,case_origin:g.case_origin}))};
 require(eq(union104.providers.slice(0,94),base.providers),"All94 original rows remain literal");
 files["PROVIDER_UNION104.json"]=json(union104);
 receivedPlan.complete_union_pin=H(files["PROVIDER_UNION104.json"]);
 files["EXTRA_RECEIVED_GIT6_PLAN.json"]=json(receivedPlan);
 files["validate_received_originals.py"]=I.validator;
 const existingBytes=existingPlan.providers.reduce((n,p)=>n+Object.values(p.members).reduce((a,m)=>a+m.bytes,0),0);
 const receivedBytes=receivedPlan.groups.reduce((n,g)=>n+g.descriptor_origin.bytes+Object.values(g.carrier.members).reduce((a,m)=>a+m.bytes,0),0);
 require(existingBytes<=existingPlan.limits.max_total_bytes&&receivedBytes<=receivedPlan.limits.max_total_bytes,"Fixed aggregate transport caps");
 return {files,union98,union104,existingPlan,receivedPlan,statistics:{base_providers:94,existing_providers:4,received_providers:6,providers:104,
   source_object_files:208,existing_member_read_bytes:existingBytes,received_member_read_bytes:receivedBytes,
   received_group_count:I.groups.length,received_member_count:receivedPlan.groups.reduce((n,g)=>n+g.selected_member_count,0)}};
}