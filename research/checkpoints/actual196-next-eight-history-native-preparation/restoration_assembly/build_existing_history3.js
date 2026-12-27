function buildExistingHistoryThree(input,H){
 const req=(v,m)=>{if(!v)throw Error(m);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),json=x=>JSON.stringify(x,null,2)+"\n";
 const pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob}),pair=x=>({bytes:x.bytes,sha256:x.sha256});
 const base=JSON.parse(input.base_union110_text),old95=JSON.parse(input.union95_text),prospective=JSON.parse(input.prospective_union_text);
 req(base.provider_count===110&&base.providers.length===110,"actual110 input");
 const extra174=old95.providers.find(x=>x.module==="P196.Actual196NongrowthAdjacency.TenSeventeenFourIncomingProfile");
 req(extra174&&extra174.restoration==="received_git1"&&!base.order.includes(extra174.module),"literal accepted174 extra");
 const expected174=prospective.providers[110];req(expected174.module===extra174.module&&eq(pair(expected174.source),pair(extra174.source))&&eq(pair(expected174.object),pair(extra174.object))&&eq(expected174.imports,extra174.imports),"original174 pair/imports");
 const union111={schema:"p196-next-eight-provider-union111-v1",status:"VERIFIED_ORIGINAL_TRANSPORT_BINDINGS_NATIVE_PENDING",
  provider_count:111,source_object_files:222,legacy_module_count:6,legacy_graft_count:111,base_union_pin:H(input.base_union110_text),
  standard_modules:base.standard_modules,order:base.order.concat([extra174.module]),providers:base.providers.concat([extra174]),
  git1_local_subset_certificate:{input_provider_count:94,input_source_object_files:188,local_result_provider_count:95,returned_extra_rows:1,complete_input_count:110,complete_output_count:111},
  original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,ref_mutations:0};
 const union111Text=json(union111),map=input.map,[ten,prefix,physical]=map.modules,wanted=map.modules.map(x=>x.module);
 req(eq(wanted,prospective.providers.slice(111).map(x=>x.module)),"exact existing3 order");
 const members={},addresses=[];
 const roleNames={source:"actual-target-files/"+ten.module.replace(/\./g,"/")+".lean",object:"actual-target-files/"+ten.module.replace(/\./g,"/")+".olean",
  audit:"original-target-inputs/"+ten.module+"/audit.lean.txt",accepted_record:"accepted-modules/"+ten.module+".json",
  dependency_context:"dependency-context.json",run_identity:"actual-run-identity.json",artifact_bindings:"artifact-bindings.json",
  compile_receipt:"stages/02-compile.json",replay_receipt:"stages/02-replay.json",audit_receipt:"stages/02-audit.json"};
 for(const[role,name]of Object.entries(roleNames)){
  const r=input.standalone_members[name];req(r&&r.origin.commit==="0aab075511a3063f1fa881e2de0ae178ff12b0ff","exact standalone carrier");
  req(r.binding.entry.sha===r.origin.git_blob&&r.binding.entry.size===r.origin.bytes&&r.metadata.sha===r.origin.commit,"actual standalone path");
  if(role!=="object")req(eq(H(r.text),pin(r.origin)),"complete ordinary standalone member");
  members[role]={...r.origin,original_member:name};
  addresses.push({...r.origin,content_kind:role==="object"?"opaque":"utf8",read_roles:["existing_history3_"+role]});
 }
 const readRole=role=>JSON.parse(input.standalone_members[roleNames[role]].text);
 const record=readRole("accepted_record"),sourceText=input.standalone_members[roleNames.source].text,auditText=input.standalone_members[roleNames.audit].text;
 req(record.status==="STANDALONE_ACCEPTED_MODULE"&&record.module===ten.module&&record.explicit_imported_types===1,"exact TenNineOne record");
 const raw=ten.required_public_interfaces[0].raw_public_type,endpoint=record.endpoints[0];
 req(sourceText.includes(raw)&&auditText.includes(raw.trim()),"complete TenNineOne retained imported type");
 const full={module:ten.module,endpoints:record.endpoints,full_public_types:{[endpoint]:raw.trim()},full_expanded_types:{[endpoint]:raw.trim()},
  raw_public_types:{[endpoint]:raw},raw_expanded_types:{[endpoint]:raw},argument_counts:[9],explicit_imported_type_count:1};
 const standalone={module:ten.module,carrier_commit:members.source.commit,members,imports:ten.direct_imports,accepted_key:null,
  production_intake_performed_by_this_preparation:false,accepted_record:record,endpoints:record.endpoints,full_type:full,
  run_identity:readRole("run_identity"),dependency_context:readRole("dependency_context"),
  saved_stage_records:["compile","replay","audit"].map(kind=>readRole(kind+"_receipt")),original_authority:ten};
 const inventory=JSON.parse(input.prefix_inventory.text),intake=JSON.parse(input.base_intake.text),closure=JSON.parse(input.base_closure.text);
 req(Object.keys(inventory).length===66&&Object.values(inventory).reduce((n,p)=>n+p.bytes,0)===17287818,"Prefix inventory66");
 req(eq(pin(prefix.archive),{bytes:intake.archive.bytes,sha256:intake.archive.sha256,git_blob:intake.archive.git_blob}),"literal base original92 archive");
 const oldPrefix=closure.modules.find(x=>x.module===prefix.module);
 req(oldPrefix.original_accepted_key===prefix.accepted_key,"Prefix original canonical key");
 for(const role of ["source","object","trace"]){
  req(eq(inventory[prefix[role].member],pair(prefix[role])),"Prefix exact selected member");
  req(oldPrefix[role+"_bytes"]===prefix[role].bytes&&oldPrefix[role+"_sha256"]===prefix[role].sha256,"Prefix old closure identity");
 }
 const prefixPlan={...prefix,imports:prefix.direct_imports,archive_file:intake.archive.file,archive_source_commit:intake.archive.source_commit,
  inventory_file:intake.archive.manifest_file,inventory_pin:H(input.prefix_inventory.text),inventory,
  source_authority_preserved:true,canonical_report_complete_body_read_claimed:false};
 const fullInventory=JSON.parse(input.physical_inventory.text),excluded=physical.foundation_portable_exclusion;
 req(Object.keys(fullInventory).length===47&&excluded.length===4&&excluded.every(x=>x in fullInventory),"Physical original inventory47");
 const portableInventory=Object.fromEntries(Object.entries(fullInventory).filter(([k])=>!excluded.includes(k)));
 req(Object.keys(portableInventory).length===43&&Object.values(portableInventory).reduce((n,p)=>n+p.bytes,0)===2172910,"Physical exact portable43");
 for(const[name,value]of Object.entries(physical.members))req(eq(portableInventory[name],pair(value)),"Physical selected member pin");
 req(eq(H(input.physical_source.text),pin(physical.source_origin))&&H(input.physical_audit.text).sha256===physical.members["sources/Audit01.lean"].sha256,"Physical complete source/audit");
 const producerPlan=JSON.parse(input.physical_plan.text),summary=JSON.parse(input.physical_summary.text),originalIntake=JSON.parse(input.physical_intake.text);
 req(eq(summary,originalIntake.acceptance)&&summary.plan_sha256===H(input.physical_plan.text).sha256,"Physical actual source plan/summary");
 req(producerPlan.targets[1].module===physical.module&&!producerPlan.targets[1].reuse_compiled&&!producerPlan.targets[1].reuse_replay,"Physical actual non-reuse target");
 const physicalPlan={...physical,imports:physical.direct_imports,full_inventory:fullInventory,portable_inventory:portableInventory,
  excluded_original_members:excluded,selected_members:physical.members,selected_member_bytes:350483,audit_pin:pair(H(input.physical_audit.text)),
  original_intake:originalIntake,summary,producer_plan:producerPlan,producer_target:producerPlan.targets[1],producer_plan_pin:H(input.physical_plan.text),
  producer_source_pin:H(input.physical_producer.text),raw_receipt_schema_authority:{commit:input.physical_producer.commit,path:input.physical_producer.path,...H(input.physical_producer.text)}};
 addresses.push({...physical.archive,content_kind:"opaque",read_roles:["existing_history3_physical_portable_zip"]});
 for(const item of input.archive_path_bindings){
  req(item.metadata.sha===item.origin.commit&&item.binding.entry.sha===item.origin.git_blob&&item.binding.entry.size===item.origin.bytes&&item.body_read===false,"actual opaque archive leaf");
 }
 const rows=map.modules.map(m=>{
  const old=prospective.providers.find(x=>x.module===m.module);req(old&&eq(pair(old.source),pair(m.source))&&eq(pair(old.object),pair(m.object))&&eq(old.imports,m.direct_imports),"same existing3 provider tuple");
  const source=m===ten?members.source:{...m.source,archive:m.archive,original_source_authority:m.source_origin};
  const object=m===ten?members.object:{...m.object,archive:m.archive};
  return{...old,source,object,imports:m.direct_imports,trace:m.trace,accepted_key:m.accepted_key,acceptance_kind:m.acceptance_kind,
   restoration:"existing_history3",transport_status:"VERIFIED_EXISTING_GIT_TRANSPORT_NATIVE_RESTORATION_PENDING",original_source_authority:m.source_origin,
   existing_transport_authority:{commit:input.map_record.commit,path:input.map_record.path,...H(input.map_record.text)}};
 });
 const union114={schema:"p196-next-eight-provider-union114-v1",status:"VERIFIED_ORIGINAL_TRANSPORT_BINDINGS_NATIVE_PENDING",
  provider_count:114,source_object_files:228,legacy_module_count:6,legacy_graft_count:111,base_union_pin:H(union111Text),
  standard_modules:base.standard_modules,order:union111.order.concat(wanted),providers:union111.providers.concat(rows),
  original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,ref_mutations:0};
 req(union114.providers.length===114&&new Set(union114.order).size===114,"unique exact114");
 const union114Text=json(union114),measured=Object.values(members).reduce((n,v)=>n+v.bytes,0)+979915+350483;
 req(measured===2504364,"exact selected existing3 bytes");
 const plan={schema:"p196-next8-existing-history3-restoration-plan-v1",status:"VERIFIED_EXISTING_TRANSPORT_BINDINGS",
  module_order:wanted,provider_count_before:111,provider_count_after:114,source_object_files_before:222,source_object_files_added:6,source_object_files_after:228,
  base_union_pin:H(union111Text),complete_union_pin:H(union114Text),foundation:map.exact_existing_foundation,
  standalone,prefix:prefixPlan,physical:physicalPlan,measured_selected_bytes:measured,
  limits:{max_object_bytes:4194304,max_metadata_bytes:1048576,max_total_selected_bytes:8388608,max_prefix_archive_bytes:8388608,
   max_prefix_expanded_bytes:20971520,max_prefix_entry_bytes:16777216,max_prefix_members:256,max_physical_archive_bytes:1048576,max_physical_expanded_bytes:4194304},
  original_endpoint_requests:0,accepted_proof_replays:0,native_processes:0,canonical_keys_created:0,context_trace_files_created:0,ref_mutations:0,
  qualification:"The immutable canonical Prefix object/trace key is checked from the original archive. Its large corrected report body remains metadata-only in this preparation. TenNineOne and Physical retain null canonical keys; no Foundation substitution, proof replay, or original acquisition.",
  source_map_authority:{commit:input.map_record.commit,path:input.map_record.path,...H(input.map_record.text)}};
 const planText=json(plan);
 const old=input.old_existing4_source;
 const common=old.slice(old.indexOf("def require("),old.indexOf("def restore(")).trimEnd();
 const start=old.indexOf("        member_roles = "),end=old.indexOf("        installed = {}",start);
 req(start>=0&&end>start,"whole standalone validator block");
 const standaloneBody=old.slice(start,end).trimEnd().split("\n").map(x=>x.startsWith("    ")?x.slice(4):x).join("\n");
 let installer=input.template;
 for(const[k,v]of Object.entries({__MODULES__:"("+wanted.map(x=>JSON.stringify(x)).join(", ")+",)",__PLAN_PIN__:JSON.stringify(H(planText)),
  __BASE_UNION_PIN__:JSON.stringify(H(union111Text)),__COMPLETE_UNION_PIN__:JSON.stringify(H(union114Text)),__COMMON_HELPERS__:common,__STANDALONE_BODY__:standaloneBody})){
   req(installer.split(k).length===2,"unique template placeholder "+k);installer=installer.replace(k,v);
 }
 req(!/__([A-Z_]+)__/.test(installer),"complete installer template");
 return{union111,union111Text,union114,union114Text,plan,planText,installer,addresses,
  copied_blocks:{common_helpers:common,standalone_validation:standaloneBody,original_common_pin:H(common),original_standalone_pin:H(old.slice(start,end).trimEnd())}};
}
