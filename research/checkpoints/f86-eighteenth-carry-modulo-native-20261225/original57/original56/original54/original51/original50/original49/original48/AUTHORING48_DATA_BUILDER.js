function buildTwelveFourteenData(input,H) {
  const F=input.files, result={}, json=x=>JSON.stringify(x,null,2)+"\n";
  const pin=s=>H.pins(s), parse=k=>JSON.parse(F[k]), check=(ok,m)=>{if(!ok)throw Error(m);};
  const oldPins=parse("baseline/gate_pins.json"), oldManifest=parse("baseline/accepted_imports.json");
  const acceptance=parse("authority/accepted_pair.json");
  const runKey="accepted_pair/selected_originals/r64-eight17-qfour-qonetwo-native/evidence/run.json";
  const run=parse(runKey), exportKey="accepted_pair/selected_originals/r64-eight17-qfour-qonetwo-native-export-manifest.json";
  const exported=parse(exportKey), custodyCommit="54cbfc42b6bf03cc7edccc9c7d8e14a1856db431";
  const custodyRoot="research/checkpoints/f86-qfour-qonetwo-retry1-original-archive-custody-20261225/actual_51960905267_1";
  const originalPrefix="selected_originals/r64-eight17-qfour-qonetwo-native/";
  const originalHead="beaf48ce6dd3a6a18bd5ada80135e8153851e3b1";
  const scope={accepted_inputs:48,new_modules:2,new_endpoints:2,native_stages:6};
  const admission={repository:"taco-jpg/p196-algorithm",commit:"d7d5eedaa42e183407a4db1be943cc044454e8b7",
    path:"research/checkpoints/f86-qfour-qonetwo-original-native-acceptance-20261225/ROOT_NATIVE_ACCEPTANCE.json",
    file:"admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json",...pin(F["authority/accepted_pair.json"]),mode:"100644"};
  result[admission.file]=F["authority/accepted_pair.json"];
  result["admitted_qfour_qonetwo/run.json"]=F[runKey];
  result["admitted_qfour_qonetwo/intake.json"]=F["accepted_pair/selected_originals/r64-eight17-qfour-qonetwo-native/evidence/imports/intake.json"];
  result["admitted_qfour_qonetwo/export-manifest.json"]=F[exportKey];
  result["admitted_qfour_qonetwo/runtime-hydration.json"]=F["accepted_pair/selected_originals/r64-eight17-qfour-qonetwo-runtime-hydration.json"];
  result["admitted_qfour_qonetwo/ORIGINAL_LOG_ACQUISITION_FAILURE.json"]=F["accepted_pair/ORIGINAL_LOG_ACQUISITION_FAILURE.json"];
  check(acceptance.status==="ACCEPTED_ORIGINAL_QFOUR_QONETWO_FULL_ENDPOINTS"&&acceptance.native_scope.accepted_inputs===46,"actual admission schema");
  const rows=oldPins.targets.map((target,i)=>{
    const a=acceptance.new_modules[i],name=target.module,short=name.split(".").pop(),label=i?"QOneTwo":"QFour";
    const pending=parse("current_sources/Twelve/INPUT_BINDINGS.json").pending_dependencies[i];
    const body=F["current_sources/Twelve/pending/"+label+"/Source.lean.txt"];
    const audit=F["current_sources/Twelve/pending/"+label+"/FullTypeAudit.lean.txt"];
    check(a.module===name&&pin(body).sha256===a.source_sha256&&pin(audit).sha256===a.audit_sha256,"admitted source identity");
    check(a.complete_literal_audit===audit,"original full literal audit");
    const provider=(role,bodyPin,path)=>({kind:"repository_file",repository:"taco-jpg/p196-algorithm",
      commit:custodyCommit,path:custodyRoot+"/"+path,git_blob:bodyPin.git_blob_sha1,
      bytes:bodyPin.bytes,sha256:bodyPin.sha256,original_mode:420});
    const sourcePath=originalPrefix+"lean/"+name.replaceAll(".","/")+".lean";
    const auditPath=originalPrefix+"lean/Audits/"+short+".lean";
    for(const [path,p] of [[sourcePath,pin(body)],[auditPath,pin(audit)],[a.object.path,a.object]]){
      const actual=input.custody_rows.find(x=>x.path===path);
      check(actual&&actual.sha===p.git_blob_sha1&&actual.size===p.bytes&&actual.mode==="100644","actual custody row "+path);
      const xp=path.replace(/^selected_originals\//,"");
      check(exported.members[xp].bytes===p.bytes&&exported.members[xp].sha256===p.sha256,"original exported bytes "+path);
    }
    result["admitted_qfour_qonetwo/"+short+".lean.txt"]=body;
    result["admitted_qfour_qonetwo/"+short+".FullTypeAudit.lean.txt"]=audit;
    for(const stage of ["compile","official_replay","imported_audit"]){
      const raw=stage==="official_replay"?"":F["accepted_pair/"+originalPrefix+"evidence/"+short+".compile.log"];
      const sr=run.stages[i*3+["compile","official_replay","imported_audit"].indexOf(stage)];
      check(sr.stage===stage&&sr.module===name&&pin(raw).sha256===sr.log_sha256&&sr.returncode===0&&sr.status==="passed","original stage");
      result["admitted_qfour_qonetwo/"+short+"."+stage+".log"]=raw;
    }
    const oldEndpoint=parse("baseline/ENDPOINTS.json").endpoints[i];
    return {module:name,imports:target.source_imports,
      source:provider("source",pin(body),sourcePath),object:provider("object",a.object,a.object.path),
      original_acceptance:{
        root_acceptance:admission,original_evidence_commit:custodyCommit,original_evidence_root:custodyRoot,
        original_run:acceptance.original,original_run_record:{file:"admitted_qfour_qonetwo/run.json",...pin(F[runKey])},
        original_target:run.targets[i],original_native_stages:run.stages.slice(i*3,i*3+3),
        full_declaration:oldEndpoint.full_declaration,literal_source_type:oldEndpoint.literal_type,
        literal_full_type:oldEndpoint.audit_literal_type,public_telescope:oldEndpoint.public_telescope,
        original_binders:17,original_premises:14,branch_implications:5,literal_support:oldEndpoint.literal_support,
        audit:provider("audit",pin(audit),auditPath),endpoint:a.endpoint,
        genuine_source_review:pending.genuine_source_review,
        original_source_mode:420,original_object_mode:420,original_trace_sha256:null,trace_provider:null,
        original_provider_replay_key:null,original_canonical_replay_key:null,
        original_compiler_binary_sha256:run.original_compiler_binary_sha256,
        original_full_std_inventory:run.original_full_std_inventory,
        original_unknown_runtime_fields_preserved:run.original_unknown_runtime_fields_preserved,
        new_ledger_membership:false,current_reuse_only:true,independently_admitted_original_same_object:true,
        mode_qualification:"Original selected archive source and object modes are 0644; hosted Git mode 100644 is separate. Restored 0444 is enforced by the unchanged restoration helper.",
        custody_qualification:acceptance.independent_review.qualification
      }};
  });
  check(rows.length===2&&rows[1].imports[0]===rows[0].module,"ordered pair");
  const extension={root_acceptance:admission,custody:{commit:custodyCommit,root:custodyRoot,tree:acceptance.custody.tree,subtree:acceptance.custody.subtree},
    original_head:originalHead,original_run:51960905267,original_job:160653707097,
    newly_reused_modules:rows.map(x=>x.module),old_inputs:46,added_inputs:2,total_inputs:48,
    admission_is_separate_from_historical_source_status:true,no_original_native_reexecution:true,
    unavailable_original_joblog_preserved:true,root_admission_basis:"The complete original sealed archive, successful six-stage receipts, exact sources/audits and same-object hashes; no reconstructed original job log."};
  const manifest={...oldManifest,purpose:"Restore exactly 48 genuinely accepted inputs for the ordered Twelve then Fourteen original17/14 consumers.",
    accepted_roots:[rows[1].module],imports:[...oldManifest.imports,...rows],qfour_qonetwo_extension_authority:extension};
  result["accepted_imports.json"]=json(manifest);
  result["QFOUR_QONETWO_REUSE_RECORDS.json"]=json({schema:1,status:"GENUINELY_ADMITTED_ORIGINAL_OBJECTS_RESTORE_ONLY",root_acceptance:admission,records:rows});
  const labels=["Twelve","Fourteen"], endpoints=[],targets=[],authorities={};
  const reviewCommits=["8709d839d4e5f60eb2c11b9ce2f2fa2984d489b6","625fef560acca8ffc57036b4f31fbfbdcdbbbfcf"];
  for(let i=0;i<labels.length;i++){
    const label=labels[i],pre="current_sources/"+label+"/",pub=parse(pre+"PUBLIC_TYPES.json"),
      review=F["authority/"+label.toLowerCase()+"_source_review.json"],
      bindings=F["authority/"+label.toLowerCase()+"_source_bindings.json"],r=JSON.parse(review),
      source=F[pre+pub.source.file],audit=F[pre+pub.audit.file],short=pub.module.split(".").pop();
    for(const [k,v] of Object.entries(F))if(k.startsWith(pre))result[k]=v;
    result["source_reviews/"+label+"/INDEPENDENT_SOURCE_REVIEW.json"]=review;
    result["source_reviews/"+label+"/INDEPENDENT_BINDINGS.json"]=bindings;
    result["sources/"+short+".lean.txt"]=source;result["audits/"+short+".lean.txt"]=audit;
    const imports=source.split("\n").filter(x=>x.startsWith("import ")).flatMap(x=>x.slice(7).trim().split(/\s+/));
    check(imports.length===1&&imports[0]===(i?targets[0].module:rows[1].module),"new target import order");
    targets.push({label,module:pub.module,source_file:"sources/"+short+".lean.txt",source_sha256:pin(source).sha256,source_bytes:pin(source).bytes,
      audit_file:"audits/"+short+".lean.txt",audit_sha256:pin(audit).sha256,audit_bytes:pin(audit).bytes,
      source_imports:imports,audit_imports:[pub.module],endpoints:[pub.endpoint],audit_print_names:{[pub.endpoint]:pub.endpoint}});
    const coordinate=["U10","Q9","Q10","carry Q(L-10)"];
    endpoints.push({module:pub.module,endpoint:pub.endpoint,source_sha256:pin(source).sha256,audit_sha256:pin(audit).sha256,
      literal_type:pub.literal_type,literal_type_sha256:pin(pub.literal_type).sha256,full_declaration:pub.full_declaration,
      audit_literal_type:pub.full_literal_type,audit_literal_type_sha256:pin(pub.full_literal_type).sha256,
      public_telescope:pub.public_telescope,original_binders:17,original_premises:14,conclusion_implications:5,
      tuple_coordinates:coordinate,literal_support:parse("current_sources/Twelve/PUBLIC_TYPES.json").literal_rows,
      retained_full_previous_conclusions:true,new_result:label==="Twelve"?"Exact twelve rows and two-sided SAME incoming bound":"Retains the entire Twelve result and adds the conditional SAME two-column plateau; no tuple deletion",
      native_acceptance:null});
    authorities[pub.module]={file:"source_reviews/"+label+"/INDEPENDENT_SOURCE_REVIEW.json",...pin(review),
      review_commit:reviewCommits[i],candidate_commit:r.candidate.commit,
      bindings_file:"source_reviews/"+label+"/INDEPENDENT_BINDINGS.json",bindings_bytes:pin(bindings).bytes,
      bindings_sha256:pin(bindings).sha256,bindings_git_blob_sha1:pin(bindings).git_blob_sha1,
      source_packet:pre.slice(0,-1),source_manifest_schema:"path-record-list",
      actual_schema_fields:{source_type:["complete_source_type"],literal_audit_type:["complete_literal_audit_type"],
        public_telescope:["public_telescope"],original_binders:["original_binders"],original_premises:["original_premises"],conclusion_implications:["conclusion_implications"]}};
  }
  const graph=Object.fromEntries(manifest.imports.map(x=>[x.module,x.imports])),targetGraph=Object.fromEntries(targets.map(x=>[x.module,x.source_imports]));
  const full={...graph,...targetGraph},topo=[],active=new Set(),done=new Set();
  function visit(n){if(n==="Std")return;check(full[n]&&!active.has(n),"closed acyclic graph");if(done.has(n))return;active.add(n);full[n].forEach(visit);active.delete(n);done.add(n);topo.push(n);}
  targets.forEach(x=>visit(x.module));check(done.size===50&&Object.keys(graph).length===48,"exact minimal graph");
  const projectEdges=Object.values(full).flat().filter(x=>x!=="Std").length,stdEdges=Object.values(full).flat().filter(x=>x==="Std").length;
  check(projectEdges===86&&stdEdges===5,"exact edges");
  result["EXACT_SOURCE_CLOSURE.json"]=json({schema:1,status:"EXACT_48_ACCEPTED_PLUS_TWO_NEW_SOURCE_GRAPH",
    accepted_inputs:48,pending_inputs:0,pending_admission_inputs:0,new_modules:2,endpoints:2,total_nodes:50,
    project_edges:86,standard_edges:5,accepted_graph:graph,target_graph:targetGraph,graph:full,topological_order:topo,
    source_history_unchanged:true,native_acceptance:null,new_object:null,admission_authority:admission});
  result["ENDPOINTS.json"]=json({schema:1,scope,status:"SOURCE_REVIEWED_UNCOMPILED_CURRENT_TARGETS",endpoints});
  result["ACCEPTED48_HANDOFF.json"]=json({schema:1,status:"GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY",
    old_inputs:46,newly_reused_inputs:2,total_accepted_inputs:48,all46_original_records_unchanged:true,all_old_provider_maps_unchanged:true,
    original46:{commit:originalHead,packet_tree:input.baseline_packet,manifest:pin(F["baseline/accepted_imports.json"])},
    current48_manifest:pin(result["accepted_imports.json"]),new_input_modules:rows.map(x=>x.module),admission_authority:extension,target_graph:targetGraph,
    all48_physical_restoration_performed:false,old_native_reexecutions:0,new_native_processes:0,original_archive_acquisitions_by_current_author:0,unknown_original_fields_preserved:true});
  const tp=parse("current_sources/Twelve/INPUT_BINDINGS.json").pending_dependencies,fp=parse("current_sources/Fourteen/INPUT_BINDINGS.json").pending_dependencies;
  result["CURRENT48_DEPENDENCY_RESOLUTION.json"]=json({schema:1,status:"GENUINE_CURRENT_INPUT_ADMISSION_AND_ORDERED_NEW_SOURCE_RESOLUTION",
    twelve_historical_pending_dependencies:tp,fourteen_historical_pending_dependencies:fp,
    accepted_resolution:rows.map((row,i)=>({historical_descriptor:tp[i],current_record:row,admission})),
    selected_new_dependency:{historical_descriptor:fp[2],current_source_review:authorities[targets[0].module],native_acceptance:null,object:null},
    selected_order:targets.map(x=>x.module),accepted_input_count:48,new_modules:2,new_endpoints:2,native_stages:6,
    old_native_processes:0,current_native_acceptance:null,historical_source_metadata_mutated:false,no_projection_only_admission:true});
  result["ACTUAL_NATIVE_CLAIM.json"]=json({task:input.claim});
  result["PREPARATION48_SCOPE.json"]=json(input.early_scope);
  result["ROOT_INPUT_ADMISSION_BINDING.json"]=json({schema:1,status:"GENUINE_ROOT_ACCEPTANCE_BOUND_NOT_REPEATED",
    authority:admission,original_native_head:originalHead,original_scope:acceptance.native_scope,original_custody:extension.custody,
    original_joblog:acceptance.original.original_joblog,collector:acceptance.collector,
    original_object_provider_records:rows.map(x=>({module:x.module,source:x.source,object:x.object,trace:x.original_acceptance.original_trace_sha256,canonical_replay_key:x.original_acceptance.original_canonical_replay_key})),
    current_author_original_endpoint_calls:0,current_author_native_executions:0,current_author_binary_rereads:0,
    binary_authority:"Exact root full binary acceptance and actual current immutable Git blob/mode/size records; no repeated original transfer or proof stage."});
  result["SOURCE_PACKET_PRESERVATION48.json"]=json({schema:1,status:"COMPLETE_EXACT_REVIEWED_SOURCE_PACKETS_COPIED",
    packets:input.source_config.map(([label,key,commit,root])=>({label,commit,root,destination:"current_sources/"+label,
      files:input.source_rows[label].length,packet_tree:input.source_trees[label],
      rows:input.source_rows[label]})),source_bytes_changed:0,audit_bytes_changed:0,historical_pending_labels_changed:0});
  return {files:result,targets,authorities,rows,manifest,graph,targetGraph,scope,limits:oldPins.limits,admission};
}
