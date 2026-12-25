function validate470Cloud(ctx,sha256,utf8) {
  const rows=[]; const check=(name,ok)=>{rows.push({name,passed:!!ok});if(!ok)throw Error(name);};
  const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
  const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
  const C=ctx.config,base=ctx.base_config,core=ctx.core470,oldcore=ctx.core461;
  const oldpairs=Array.isArray(oldcore)?oldcore:oldcore.pairs;
  const G=ctx.gate,M=ctx.manifest,R=ctx.registry.Completion32,T=ctx.source_tree,W=ctx.peer;
  const prior=ctx.metadata_prior,current=ctx.metadata_current,report=ctx.metadata_report;
  const pin=n=>C.cohort.files[n];
  check("config exact SHA",sha256(ctx.config_text)===ctx.config_sha256);
  check("adapter exact SHA",sha256(ctx.adapter_text)===ctx.adapter_sha256);
  check("core exact original bytes",sha256(ctx.core_text)===ctx.core_sha256);
  check("bindings exact original bytes",sha256(ctx.bindings_text)===ctx.bindings_sha256);
  check("actual artifact identity",eq(C.artifact,report.original_artifact)&&C.artifact.id===17844436344);
  check("actual original run identity",C.run===51774222974&&C.job===160058587514&&C.source_commit==="b24412d17647cc2ce976ab7d4db0f4e34e173f71");
  check("all actual metadata pins retained",eq(C.prior_history_members,prior)&&Object.keys(prior).length===4653);
  check("complete prior461 publication count",Object.keys(C.prior461_files).length===ctx.previous_publication.files.length&&ctx.previous_publication.files.length===794);
  for(const f of ctx.previous_publication.files){
    check("prior461 publication "+f.relative_path,eq(C.prior461_files[f.relative_path],{bytes:f.bytes,sha256:f.sha256}));
    check("prior461 actual archive "+f.relative_path,eq(current["published_intake/"+f.relative_path],{bytes:f.bytes,sha256:f.sha256}));
  }
  for(const [rel,p]of Object.entries(base.prior_history_members)){check("unchanged original older history "+rel,eq(prior[rel],p));}
  for(const [rel,p]of Object.entries(base.cohort.files)){check("unchanged prior30 alias "+rel,eq(prior["prior_completion31/"+rel],{bytes:p.bytes,sha256:p.sha256}));}
  const fullMembers=new Set();
  for(const [rel,p]of Object.entries(C.cohort.files)){
    check("current exact alias "+rel,eq(current[p.member],{bytes:p.bytes,sha256:p.sha256}));
    fullMembers.add(p.member);
  }
  check("actual alias count",Object.keys(C.cohort.files).length===217);
  const sourceAliases=Object.keys(C.cohort.files).filter(x=>x.startsWith("source_publication/"));
  const controlAliases=Object.keys(C.cohort.files).filter(x=>x.startsWith("control_publication/"));
  check("complete actual source/control publications",sourceAliases.length===176&&controlAliases.length===23);
  const currentSources=Object.keys(current).filter(x=>x.startsWith("published_sources/")).sort();
  const currentControls=Object.keys(current).filter(x=>x.startsWith("published_controls/")).sort();
  check("all source members aliased",eq(sourceAliases.map(x=>pin(x).member).sort(),currentSources));
  check("all control members aliased",eq(controlAliases.map(x=>pin(x).member).sort(),currentControls));
  check("no invented original ZIP activation records",currentControls.filter(x=>x.startsWith("published_controls/activation/")).length===0);
  check("no invented separate archive peer packet",currentControls.filter(x=>x.startsWith("published_controls/peer_review/")).length===0);
  check("source contract byte data unchanged",eq(C.source_tree_contract,T)&&eq(C.peer_review_contract,W));
  check("actual full source scope/context",eq(C.source_scope,M.scope)&&eq(C.accepted_context,M.accepted_context));
  check("prior461 independent review schema",ctx.intake_review.schema==="p196-accepted461-independent-intake-review/v1"&&ctx.intake_review.status==="PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA");
  check("prior461 independent review pins",ctx.intake_review.pins.config_sha256===ctx.base_config_sha256&&ctx.intake_review.pins.intake_adapter_sha256===C.prior461_adapter_sha256&&ctx.intake_review.pins.accepted461_core_sha256===C.core461_sha256);
  check("source manifest original scope",M.schema==="p196-completion32-source-manifest/v1"&&M.new_module_count===33&&M.endpoint_audit_count===63&&M.total_module_count===494);
  check("complete original target order",eq(R.modules,M.targets.map(x=>x.module))&&eq(G.requested_new_modules,R.modules));
  const endpoints=M.targets.flatMap(x=>x.endpoints),endpointModules=Object.fromEntries(M.targets.flatMap(x=>x.endpoints.map(e=>[e,x.module])));
  check("complete original endpoints",endpoints.length===63&&new Set(endpoints).size===63&&eq(R.endpoints,endpoints)&&eq(R.endpoint_modules,endpointModules));
  const imports=new Set(M.targets.flatMap(x=>x.imports)),roots=R.modules.filter(n=>!imports.has(n));
  check("derived four original registry roots",roots.length===4&&eq([...roots].sort(),[...C.new_registry_roots].sort())&&eq(C.new_registry_roots,T.new_registry_roots));
  const oldMap=new Map(oldpairs.map(x=>[x.module,x]));
  for(const d of T.accepted_direct_dependencies){check("exact accepted direct dependency "+d.module,eq(d,oldMap.get(d.module)));}
  check("twenty-five exact direct dependencies",T.accepted_direct_dependencies.length===25&&eq(T.accepted_direct_dependencies,M.accepted_direct_dependencies));
  for(const r of T.actual_tree_file_readbacks){
    const p=pin("source_publication/"+r.relative_path);
    check("exact source Git binding "+r.relative_path,p.sha256===r.sha256&&p.bytes===r.bytes&&r.exact===true&&r.git_blob_sha===r.git_blob&&r.path===T.source_prefix+"/"+r.relative_path);
  }
  check("full source tree176",T.actual_tree_file_readbacks.length===176&&T.source_packet_utf8_bytes===3077045);
  const expectedProjection=M.targets.map(r=>Object.fromEntries(["module","source_path","target_source_path","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,r[k]])));
  check("aggregate exact source projection",eq(ctx.aggregate.source_bindings,expectedProjection));
  const available=new Set(oldpairs.map(x=>x.module)),passed=[],failed=[],blocked=[];
  for(let i=0;i<M.targets.length;i++){
    const r=M.targets[i],g=G.targets[i],p=pin("source_publication/"+r.source_path);
    check("exact target source file "+r.module,p.sha256===r.source_sha256&&p.bytes===r.source_utf8_bytes);
    check("exact target contract "+r.module,g.module===r.module&&g.source_sha256===r.source_sha256&&eq(g.endpoints,r.endpoints));
    const missing=r.imports.filter(n=>n.startsWith("P196.")&&!available.has(n));
    if(g.status==="PASSED"){check("original pass dependency closure "+r.module,missing.length===0);available.add(r.module);passed.push({r,g});}
    else if(g.status==="FAILED_NOT_ACCEPTED"){check("original failure eligible "+r.module,missing.length===0);failed.push(r.module);}
    else if(g.status==="BLOCKED_MISSING_ACCEPTED_IMPORTS"){check("original blocked exact imports "+r.module,missing.length>0&&eq(missing,g.missing_imports));blocked.push(r.module);}
    else throw Error("Unexpected original target status");
  }
  check("exact original outcome partition",passed.length===9&&failed.length===3&&blocked.length===21&&passed.reduce((n,x)=>n+x.r.endpoints.length,0)===21);
  check("exact cohort outcome lists",eq(C.cohort.passed,passed.map(x=>x.r.module))&&eq(C.cohort.failed,failed)&&eq(C.cohort.blocked,blocked));
  const fields=["module","source_sha256","object_sha256","imports"];
  const expectedPairs=[...oldpairs,...passed.map(({r,g})=>({module:r.module,source_sha256:r.source_sha256,object_sha256:g.object_sha256,imports:r.imports}))];
  check("exact ordered Root470 tuple identity",eq(core.pairs,expectedPairs)&&core.pairs.length===470&&oldpairs.length===461);
  check("actual Root470 core schema",core.schema==="p196-exact470-accepted-source-object-pairs/v1"&&core.individual_passes===9&&core.individual_endpoint_audits===21&&core.previous_core_sha256===C.core461_sha256);
  for(const [i,{r,g}]of passed.entries()){
    const e=C.new_original_tuple_receipts[i];
    check("new tuple full receipt binding "+r.module,eq(e,{...Object.fromEntries(["module","source_sha256","source_utf8_bytes","imports","endpoints"].map(k=>[k,r[k]])),object_sha256:g.object_sha256,receipt_sha256:g.builder_receipt_sha256,imported_audit_log_sha256:g.imported_endpoint_audit.log_sha256}));
  }
  const byModule=new Set(core.pairs.map(r=>r.module));
  check("all failures and blocked excluded",failed.concat(blocked).every(n=>!byModule.has(n)));
  check("unchanged archived root/intake/plan hashes",pin("gate_receipt.json").sha256===ctx.bindings.gate_sha256&&pin("plan.json").sha256===report.plan.sha256&&pin("accepted461.json").sha256===report.accepted461_manifest.sha256);
  for(const [member,wanted]of Object.entries(ctx.original_receipt_pins)){check("retained original receipt "+member,current[member].sha256===(typeof wanted==="string"?wanted:wanted.sha256));}
  const names=[["runner","original_controller.py"],["validator","original_hosted_validator.py"],["control_manifest","original_control_manifest.json"],["workflow","original_workflow.yml"],["intake_review","intake_independent_review.json"]];
  const critical=new Map(W.critical_pins.map(p=>[p.key,p]));
  check("five complete peer executable bindings",critical.size===5&&W.critical_pins.length===5);
  for(const [key,name]of names){const p=critical.get(key);check("supplemental peer executable "+key,p.sha256===pin(name).sha256&&p.utf8_bytes===pin(name).bytes);}
  check("peer exact current schema",W.schema==="p196-completion32-complete-independent-root-controller-review/v1"&&W.status==="PASS_STATIC_ACTUAL_SOURCE_INTAKE_CONTROLLER_AND_WORKFLOW");
  check("peer actual scope",eq(W.scope,{accepted_pairs:461,new_modules:33,endpoint_audits:63,roots:4,direct_accepted_dependencies:25,source_files:176,intake_files:794,published_controller_history_files:23,existing_downloader_files:1,current_closure_files:994,execution_input_files:979}));
  check("peer actual validation provenance",W.validation.checks===3002&&W.validation.all_pass===true&&W.validation.fresh_content_readbacks===24);
  check("peer exact supplemental original activation",C.supplemental_origin_contract.original_activation_commit===C.source_commit&&C.supplemental_origin_contract.activation_record_count===6);
  check("narrow exact original peer schema",eq(C.narrow_peer_review_contract,ctx.narrow_peer)&&ctx.narrow_peer.schema==="p196-completion32-controller-narrow-final-review/v1"&&ctx.narrow_peer.check_count===59&&ctx.narrow_peer.checks.every(r=>r.pass===true));
  check("complete original controller publication",eq(C.controller_publication_contract,ctx.controller_publication)&&ctx.controller_publication.files.length===994&&ctx.controller_publication.execution_input_files===979);
  check("original static runtime pins",ctx.static.controller_sha256===pin("original_controller.py").sha256&&ctx.static.validator_sha256===pin("original_hosted_validator.py").sha256&&ctx.static.control_manifest_sha256===pin("original_control_manifest.json").sha256&&ctx.static.workflow_sha256===pin("original_workflow.yml").sha256);
  check("original static runtime actual scope",ctx.static.input_files===979&&ctx.static.intake_files===794&&ctx.static.source_files===176&&ctx.static.accepted_pairs===461&&ctx.static.new_modules===33&&ctx.static.endpoints===63&&ctx.static.accepted_direct_dependencies===25);
  check("historical static runtime proof boundary",ctx.static.proof_execution===false&&ctx.static.prepare_calls===0&&ctx.static.read_intake_calls===0&&ctx.static.subprocess_calls===0);
  for(const f of ctx.supplemental){check("supplemental exact text "+f.relative,sha256(f.text)===C.supplemental_git_files[f.relative].sha256&&utf8(f.text).length===C.supplemental_git_files[f.relative].bytes);}
  check("supplemental explicit later origin",C.supplemental_origin_contract.archive_members===false&&Object.keys(C.supplemental_origin_contract.files).length===9&&Object.keys(C.supplemental_git_files).length===10);
  check("current adapter frozen config pin",ctx.adapter_text.includes('CONFIG_SHA = "'+ctx.config_sha256+'"')&&!ctx.adapter_text.includes("__PENDING_"));
  check("parser full path exists in unchanged prior461",!!C.prior461_files[ctx.parser_relative.slice("prior461/".length)]&&!!C.prior461_files[ctx.builder_relative.slice("prior461/".length)]);
  check("protected reuse mechanisms unchanged",ctx.mechanism.status==="PASS_EXACT_NORMALIZED_MECHANISMS"&&ctx.mechanism.functions.length===12&&ctx.mechanism.functions.every(r=>r.exact_after_declared_identifier_normalization));
  check("actual metadata recovery provenance",C.metadata_recovery.run===51778085178&&C.metadata_recovery.job===160070885428&&C.metadata_recovery.report_sha256===ctx.metadata_report_sha256&&C.metadata_recovery.terminal_commit==="6c23681262804eee92f5fed6e6ad5908d1dcbb51");
  return {schema:"p196-accepted470-author-cloud-data-validation/v1",status:"PASS_EXACT_ORIGINAL_METADATA_AND_SOURCE_BINDINGS",context:"CLOUD_V8_DATA_AND_TEXT_ONLY",checks:rows.length,failed:rows.filter(r=>!r.passed),pins:{adapter_sha256:ctx.adapter_sha256,config_sha256:ctx.config_sha256,core470_sha256:ctx.core_sha256,original_bindings_sha256:ctx.bindings_sha256,metadata_report_sha256:ctx.metadata_report_sha256},counts:{prior461_controls:794,prior_history:4653,current_metadata:1098,current_aliases:217,current_source_files:176,current_controls:23,current_embedded_activation_files:0,supplemental_git_activation_records:6,supplemental_later_acceptance_records:3,accepted_prefix:461,original_new_passes:9,original_imported_endpoint_audits:21,accepted_union:470,original_failures:3,original_blocked:21},records:rows,python_AST_executed:false,adapter_imported:false,accepted_rows_called:false,prepare_calls:0,read_intake_calls:0,compiler_calls:0,checker_calls:0,numeric_queries:0,object_member_reads:0,additional_original_archive_transfers:0,first_current_runtime:"PENDING_BLOCKING_COMPLETION33_HOSTED_VALIDATION_THEN_FIRST_FULL_INTAKE"};
}