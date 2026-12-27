function checkReceivedProtocol(I,H) {
 const checks=[], c=(name,ok)=>checks.push({name,passed:!!ok});
 const canon=x=>JSON.stringify(x===null||typeof x!=="object"?x:Array.isArray(x)?x.map(y=>JSON.parse(canon(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(canon(x[k]))])));
 const eq=(a,b)=>canon(a)===canon(b), pair=x=>({bytes:x.bytes,sha256:x.sha256}), pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const plan=JSON.parse(I.plan), descriptor=JSON.parse(I.descriptor), binding=JSON.parse(I.binding), base=JSON.parse(I.base91), old=JSON.parse(I.prepared_plan), validation=JSON.parse(I.validation);
 const modules=["P196.Actual196NongrowthAdjacency.TenEightFourObstruction","P196.Actual196NongrowthAdjacency.TenSeventeenThirteenObstruction","P196.Actual196NongrowthAdjacency.OneNineTwelveOffDiagonalIncomingProfile"];
 c("received plan full pin",eq(H(I.plan),binding.bound_plan));
 c("received installer full pin",eq(H(I.installer),binding.bound_source));
 c("received descriptor full pin",eq(H(I.descriptor),pin(plan.descriptor_origin)));
 c("prepared installer inverse is complete and unique",I.installer.split(binding.after).length===2&&I.installer.replace(binding.after,binding.before)===I.prepared_installer&&eq(H(I.prepared_installer),binding.prepared_source));
 c("prepared plan full pin retained",eq(H(I.prepared_plan),binding.prepared_plan));
 c("PLAN_PIN names the actual ready plan",binding.after==="PLAN_PIN = "+JSON.stringify({bytes:H(I.plan).bytes,sha256:H(I.plan).sha256,git_blob:H(I.plan).git_blob}));
 const restored=JSON.parse(JSON.stringify(plan));
 for(const key of ["status","shared_members","carrier","descriptor_origin","qualification"])restored[key]=old[key];
 restored.providers.forEach((row,i)=>row.members=old.providers[i].members);
 c("only receiving metadata changes in prepared plan",eq(restored,old));
 c("ready schema and status",plan.schema==="p196-six-received-git3-restoration-plan-v1"&&plan.status==="VERIFIED_RECEIVED_MEMBERS");
 c("fixed provider and file boundaries",plan.provider_count_before===91&&plan.extra_provider_count===3&&plan.provider_count_after===94&&plan.source_object_files_before===182&&plan.source_object_files_added===6&&plan.source_object_files_after===188);
 c("base91 exact complete identity",eq(H(I.base91),plan.base_union_pin)&&base.provider_count===91&&base.providers.length===91&&eq(base.order,base.providers.map(x=>x.module)));
 c("fixed topological three-provider order",eq(plan.providers.map(x=>x.module),modules)&&eq(descriptor.module_order,modules));
 c("ordered descriptor accepted-record array",Array.isArray(descriptor.accepted_records)&&eq(descriptor.accepted_records.map(x=>x.module),modules));
 const available=new Set(base.order);
 for(const row of plan.providers){c("topological direct imports "+row.module,!available.has(row.module)&&row.imports.every(x=>available.has(x)));available.add(row.module);}
 c("completed provider closure94",available.size===94);
 c("ready descriptor received exactly once without proof or ref action",descriptor.schema==="p196-verified-original-modules-receiving-v1"&&descriptor.status==="VERIFIED"&&descriptor.received_original_requests===1&&descriptor.native_processes===0&&descriptor.accepted_proof_processes===0&&descriptor.ref_mutations===0);
 c("installer creates no original intake or proof authority",plan.original_endpoint_requests===0&&plan.accepted_proof_replays===0&&plan.native_processes===0&&plan.production_intake_performed_by_this_preparation===false&&plan.canonical_keys_created===0&&plan.trace_files_created===0);
 c("original identity and partial partition retained",eq(descriptor.original,plan.original)&&eq(descriptor.original_partition,plan.original_partition)&&eq(plan.original_partition.accepted,modules)&&plan.original_partition.failed.length===1&&plan.original_partition.unattempted.length===5&&plan.original_partition.incomplete_unaccepted.length===0);
 c("exact descriptor carrier identity",eq(descriptor.carrier,plan.carrier)&&plan.carrier.format==="immutable-git-members"&&/^[0-9a-f]{40}$/.test(plan.carrier.commit)&&/^[0-9a-f]{40}$/.test(plan.carrier.tree));
 const roles=["accepted_record","audit","audit_receipt","compile_receipt","object","replay_receipt","source"];
 const origins={...plan.shared_members};
 c("exact three shared members",eq(Object.keys(origins).sort(),["artifact_bindings","dependency_context","run_identity"]));
 const pathSet=new Set(),addressSet=new Set();let objectCount=0,total=H(I.descriptor).bytes;
 const safe=s=>typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.includes("\\")&&!s.includes("\0")&&s.split("/").every(x=>x!==""&&x!=="."&&x!=="..");
 for(const row of plan.providers){
  c("seven fixed member roles "+row.module,eq(Object.keys(row.members).sort(),roles)&&eq(Object.keys(row.member_paths).sort(),roles));
  c("expected source/object pins map to actual received members "+row.module,eq(pin(row.members.source),row.source)&&eq(pair(row.members.object),row.object)&&eq(pin(row.members.audit),row.audit));
  c("received authority and complete provider mapping "+row.module,row.accepted_key===null&&row.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&row.restoration==="received_git3"&&eq(descriptor.providers[row.module],{source:pair(row.source),object:row.object,imports:row.imports,restoration:row.restoration,accepted_key:null,acceptance_kind:row.acceptance_kind}));
  c("saved accepted record exact identity "+row.module,eq(descriptor.accepted_records.find(x=>x.module===row.module),row.accepted_record)&&row.accepted_record.status==="STANDALONE_ACCEPTED_MODULE"&&row.accepted_record.module===row.module&&row.accepted_record.source_bytes===row.source.bytes&&row.accepted_record.source_sha256===row.source.sha256&&eq(row.accepted_record.object,row.object)&&row.accepted_record.canonical_replay_key===null);
  for(const [role,origin]of Object.entries(row.members))origins[row.module+"/"+role]=origin;
 }
 c("descriptor exact24 member map",Object.keys(origins).length===24&&descriptor.selected_member_count===24&&eq(plan.carrier.members,origins));
 for(const[key,origin]of Object.entries(origins)){
  const isObject=key.endsWith("/object");if(isObject)objectCount++;
  const cap=isObject?2097152:1048576;total+=origin.bytes;
  c("actual member address/pin "+key,origin.commit===plan.carrier.commit&&safe(origin.path)&&safe(origin.original_member)&&Number.isInteger(origin.bytes)&&origin.bytes>0&&origin.bytes<=cap&&/^[0-9a-f]{40}$/.test(origin.git_blob)&&/^[0-9a-f]{64}$/.test(origin.sha256)&&!pathSet.has(origin.original_member)&&!addressSet.has(origin.commit+"\n"+origin.path)&&eq(pin(origin),validation.selected_members[origin.original_member]));
  pathSet.add(origin.original_member);addressSet.add(origin.commit+"\n"+origin.path);
 }
 c("exact three opaque member metadata and25 read addresses",objectCount===3&&addressSet.size===24&&!addressSet.has(plan.descriptor_origin.commit+"\n"+plan.descriptor_origin.path));
 c("descriptor-inclusive aggregate cap",total<=8388608);
 c("receiver validation records same94 and24",validation.base_provider_count===91&&validation.result_provider_count===94&&validation.selected_member_count===24&&validation.original_stage_receipts===9&&eq(validation.providers,descriptor.providers));
 return {checks,checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,qualification:"Metadata and exact inherited installer binding only. No object body, original endpoint, Python, Lean, native, or proof replay."};
}
