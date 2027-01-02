 const obs=values.observation,observedInput=values.observer_input,rawReadback=values.member_readback,physicalReadback=values.physical_stage_readback,companionReadback=values.companion_stage_readback,preentryReadback=values.observer_preentry_stage_readback;
 require(observedInput.schema===plan.input_contract.schema&&observedInput.documents,"actual observer input");
 const refs={},native={};for(const n of ["run","jobs","result","inventory","activation","custody"]){native[n]=read(observedInput.documents[n],"original "+n);refs[n]=observedInput.documents[n].pin;}
 exact(Object.keys(observedInput.documents).sort(),["activation","custody","inventory","jobs","result","run"],"six original roles");
 exact(obs.schema,"P196_FINITE196_NATIVE46_OBSERVATION_V1","observation schema");
 require(["VERIFIED_COMPLETE_PARTITION_WITH_ADMISSION_CANDIDATES","VERIFIED_INCOMPLETE_NATIVE_OUTPUT","VERIFIED_PRE_ENTRY_FAILURE_ZERO_SOURCE_ENTRY"].includes(obs.status),"verified observation status");
 exact(obs.findings,[],"actual observation findings");require(obs.checks.length>0&&obs.checks.every(r=>r.pass===true)&&obs.comparisons===obs.checks.length,"all actual observer predicates");
 exact(obs.plan,B.plan,"actual exact plan");exact(obs.documents,refs,"all observed document pins");
 exact([obs.run_id,obs.job_id,obs.head],[B.origin.run_id,B.origin.job_id,B.origin.head],"actual observation origin");
 exact([obs.actual_native_or_provider_execution_by_observer,obs.old_original_endpoint_requests],[0,0],"actual observer no replay");
 exact([native.run.id,native.run.head_sha,native.run.run_attempt,native.run.run_number,native.run.status],[B.origin.run_id,B.origin.head,1,1,"completed"],"terminal original run");
 require(native.jobs.jobs.length===1,"sole original job");exact([native.jobs.jobs[0].id,native.jobs.jobs[0].run_id,native.jobs.jobs[0].status],[B.origin.job_id,B.origin.run_id,"completed"],"terminal original job");
 exact(native.activation,plan.original_activation,"whole published activation");exact(refs.activation,plan.frozen.activation,"published activation bytes");
 const inv=native.inventory,custody=native.custody;
 exact([native.result.schema,native.result.run_id,native.result.head],["P196_FINITE196_NATIVE46_RESULT_V1",B.origin.run_id,B.origin.head],"result origin");exact(native.result.inventory,refs.inventory,"result inventory");
 exact([inv.schema,inv.status,inv.run_id,inv.head],["P196_FINITE196_NATIVE46_ORIGINAL_MEMBER_INVENTORY_V1","ALL_CURRENT_NATIVE_MEMBER_BYTES_PRESERVED",B.origin.run_id,B.origin.head],"current original inventory");
 require(inv.files.length===inv.file_count,"complete inventory");exact([obs.all_current_members_read,obs.current_member_count],[true,inv.file_count],"actual observer all members");
 exact(refs.custody,B.actual_evidence.custody,"raw custody identity");exact(custody,B.current_custody_record,"whole actual custody");
 exact([custody.schema,custody.status],["P196_ROOT_NATIVE46_ORIGINAL_CUSTODY_V1","COMPLETE_MIXED_PARTITION_ORIGINAL_CUSTODY_CLOSED_OBSERVER_PENDING"],"truthful pre-observation custody");
 exact(custody.origin,B.origin,"complete original custody origin");for(const k of ["run","jobs","result","inventory"])exact(custody[k],refs[k],"direct custody "+k);
 exact([custody.activation_published,custody.activation_values_equal],[refs.activation,true],"published activation equality");
 exact(custody.activation_saved,inv.files.find(r=>r.path==="ACTIVATE.json").pin,"saved activation exact member");require(!H.equal(custody.activation_saved,refs.activation),"distinct original serializations retained");
 exact([custody.member_readback,custody.physical_readback],[D.member_readback.pin,D.physical_stage_readback.pin],"whole current custody chain");
 exact(custody.physical_checkpoint,{commit:B.actual_physical_checkpoint.commit,tree:B.actual_physical_checkpoint.tree,parent:B.actual_physical_checkpoint.parent,prefix:plan.checkpoint_root+"/original"},"actual physical custody");
 exact([custody.raw_tree,custody.current_members,custody.current_bytes,custody.findings],[inv.raw_tree,inv.file_count,inv.total_bytes,[]],"whole custody cardinality");
 exact([custody.source_compiler_invocations,custody.imported_type_compiler_invocations,custody.prior_provider_compiler_invocations,custody.admissions_claimed],[6,4,0,0],"actual native entries without premature admission");
 exact(custody.current_authority,{...B.original_authority,providers_count:225,object_bytes:128749088,source_exclusions:1177},"custody exact actual225");
 exact([rawReadback.schema,rawReadback.status],["P196_ROOT_NATIVE46_WHOLE_MEMBER_READBACK_V1","ALL_ORIGINAL_MEMBER_BYTES_VERIFIED"],"whole81 actual-byte readback");
 exact(rawReadback.inventory,refs.inventory,"readback exact original inventory");
 exact(rawReadback.origin,{run:B.origin.run_id,job:B.origin.job_id,head:B.origin.head,raw_tree:inv.raw_tree},"readback exact original origin");
 exact([rawReadback.physical_checkpoint,rawReadback.physical_readback],[B.actual_physical_checkpoint.commit,D.physical_stage_readback.pin],"readback physical origin");
 exact([rawReadback.file_count,rawReadback.total_bytes,rawReadback.unique_blob_count,rawReadback.binary_members,rawReadback.findings,rawReadback.original_endpoint_requests,rawReadback.source_invocations,rawReadback.type_invocations],[81,4316107,72,8,[],0,0,0],"whole81 counts and no endpoint/compiler replay");
 require(rawReadback.checks.length===inv.file_count,"all whole-body readback rows");
 for(const row of rawReadback.checks){const binary=row.path.endsWith(".olean");exact([row.byte_verified,row.encoding],[true,binary?"base64":"utf-8"],"whole byte readback "+row.path);exact(row.pin,inv.files.find(r=>r.path===row.path)?.pin,"exact member readback "+row.path);}
 const binaryRows=rawReadback.checks.filter(r=>r.path.endsWith(".olean"));exact([binaryRows.length,binaryRows.reduce((n,r)=>n+r.pin.bytes,0)],[8,3408680],"all eight complete binary bodies");
 const rb={...rawReadback,members:rawReadback.checks.map(r=>({path:r.path,pin:r.pin,matched:r.byte_verified===true}))};
 exact(values.activation_saved,native.activation,"saved and published activation complete logical values");
 const physicalPaths=new Map(),companionPaths=new Map(),preentryPaths=new Map();
 for(const[record,bound,paths,label]of [[physicalReadback,B.actual_physical_checkpoint,physicalPaths,"original"],[companionReadback,B.actual_companion_checkpoint,companionPaths,"companion"],[preentryReadback,B.observer_preentry_checkpoint,preentryPaths,"preentry"]]){
  exact([record.schema,record.status,record.mismatches],["P196_ROOT_CHECKPOINT_FULL_PATH_READBACK_V1","ALL_PATHS_MATCH",0],"complete "+label+" placement");
  exact([record.commit,record.tree,record.parent,record.paths],[bound.commit,bound.tree,bound.parent,bound.paths],"exact "+label+" checkpoint");
  require(record.checks.length===record.paths,"all "+label+" paths");
  for(const row of record.checks){require(typeof row.path==="string"&&!paths.has(row.path)&&/^[0-9a-f]{40}$/.test(row.sha)&&row.matched===true,"unique matched "+label+" path");paths.set(row.path,row.sha);}
 }
 const rawPrefix=plan.checkpoint_root+"/original/",metadataPrefix=plan.checkpoint_root+"/";
 exact([rawPrefix,metadataPrefix],[B.actual_member_prefix,B.actual_metadata_prefix],"exact original prefixes");
 for(const row of inv.files)exact(physicalPaths.get(rawPrefix+row.path),row.pin.git_blob,"original physical member "+row.path);
 const rawTree=values.raw_tree_metadata;exact([rawTree.sha,rawTree.truncated],[inv.raw_tree,false],"complete original Git tree");
 exact(rawTree.tree.filter(r=>r.type==="blob").map(r=>[r.path,r.sha,r.size]).sort((a,b)=>a[0].localeCompare(b[0])),inv.files.map(r=>[r.path,r.pin.git_blob,r.pin.bytes]).sort((a,b)=>a[0].localeCompare(b[0])),"whole original tree equals inventory");
 exact(physicalPaths.get(rawPrefix+"ROOT_RAW_TREE.json"),D.raw_tree_metadata.pin.git_blob,"separate physical Root tree metadata");
 const physicalRootMetadata={"ROOT_RAW_TREE.json":D.raw_tree_metadata.pin,"RESULT.json":refs.result,"INVENTORY.json":refs.inventory,"ROOT_LOG_ENTRY.json":D.original_log_entry.pin,"ROOT_JOB_LOG.txt":custody.original_log,"ROOT_RUN.json":refs.run,"ROOT_JOBS.json":refs.jobs};
 for(const[path,pin]of Object.entries(physicalRootMetadata)){require(!inv.files.some(r=>r.path===path),"separate Root metadata is not a native member "+path);exact(physicalPaths.get(rawPrefix+path),pin.git_blob,"separate original Root metadata "+path);}
 exact([...physicalPaths.keys()].filter(p=>p.startsWith(rawPrefix)).sort(),[...inv.files.map(r=>rawPrefix+r.path),...Object.keys(physicalRootMetadata).map(path=>rawPrefix+path)].sort(),"exact81 native members plus seven explicit Root metadata paths");
 const companionRoles={custody:refs.custody,member_readback:D.member_readback.pin,observer_peer:B.observer_peer,observer_entry:D.observer_entry.pin,observation:D.observation.pin,observer_receipt:D.observer_receipt.pin,observer_source:B.observer,plan:B.plan,observer_interface:B.observer_interface,observer_input:D.observer_input.pin,observer_root_review:D.observer_root_review.pin};
 exact(Object.keys(B.companion_role_paths).sort(),Object.keys(companionRoles).sort(),"all current observer companion roles");
 exact(Object.keys(B.companion_role_placements).sort(),Object.keys(companionRoles).sort(),"all explicit observer placement roles");
 for(const[role,pin]of Object.entries(companionRoles)){const beforeEntry=["custody","member_readback"].includes(role),path=B.companion_role_paths[role],placement=B.companion_role_placements[role],record=beforeEntry?preentryReadback:companionReadback,paths=beforeEntry?preentryPaths:companionPaths,readback=beforeEntry?D.observer_preentry_stage_readback.pin:D.companion_stage_readback.pin;require(path.startsWith(metadataPrefix+"observer-bound/"),"same bound observer namespace");exact(placement,{readback,commit:record.commit,path},"exact separate checkpoint placement "+role);exact(paths.get(path),pin.git_blob,"complete physical companion "+role);}
 exact([B.observer_preentry_readback,values.observer_root_review.physical_readback],[D.observer_preentry_stage_readback.pin,D.observer_preentry_stage_readback.pin],"actual pre-entry review readback");
 exact(B.current_original_metadata_representation,{whole_six_documents_in_physical_observer_input:D.observer_input.pin,physical_original_members:81,separate_physical_raw_tree:D.raw_tree_metadata.pin,original_log_entry:D.original_log_entry.pin,original_log:custody.original_log},"complete original records without invented standalone paths");
 require(B.actual_companion_checkpoint.commit!==B.actual_physical_checkpoint.commit,"original and observer companion checkpoints retained separately");
 const logEntry=values.original_log_entry;
 exact([logEntry.schema,logEntry.run_id,logEntry.job_id,logEntry.head,logEntry.original_log_request_count,logEntry.replay],["P196_ROOT_NATIVE46_ORIGINAL_LOG_ENTRY_V1",B.origin.run_id,B.origin.job_id,B.origin.head,1,false],"actual sole original log entry");
 exact([logEntry.controller,logEntry.manifest,logEntry.completed_status,logEntry.preservation_step,logEntry.source_outcomes],[plan.frozen.controller,plan.frozen.manifest,"failure","success","UNKNOWN_UNTIL_ORIGINAL_LOG_AND_MEMBERS"],"truthful original log-request pre-observation scope");
 exact([custody.log_entry,custody.original_log,custody.original_log_requests],[D.original_log_entry.pin,B.actual_evidence.original_log,1],"exact original log pointer and single request");
