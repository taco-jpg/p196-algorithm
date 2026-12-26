function verifyOriginal18ActionsHost(input) {
  const checks = [];
  const check = (id, condition, evidence = null) => checks.push({id, pass: Boolean(condition), evidence});
  const stable = value => JSON.stringify(value, (key, x) => x && typeof x === "object" && !Array.isArray(x)
    ? Object.fromEntries(Object.keys(x).sort().map(k => [k, x[k]])) : x);
  const eq = (a,b) => stable(a) === stable(b);
  const inv = input.inverse, pool = inv.source_pool;
  const utility = pool[input.donors.byte_utility.computed_git_blob];
  const U = new Function(utility + ";return P196RawDataBytes;")();
  const identityCache = new Map();
  const identity = body => {
    if(!identityCache.has(body)) identityCache.set(body,U.rawIdentity(U.utf8Encode(body,U.LIMITS.logical_record_bytes)));
    return identityCache.get(body);
  };
  const source = role => pool[input.selected[role].computed_git_blob];
  const spec = JSON.parse(source("spec")), code = source("controller");
  const workflow = source("workflow"), activation = JSON.parse(source("activation"));
  const byPath = Object.fromEntries(inv.files.map(x => [x.path,x]));
  const childBody = suffix => pool[byPath[spec.child.publication_directory + "/" + suffix].after_ref];
  const scope = JSON.parse(childBody("standalone/scope.json"));
  const childSpec = JSON.parse(childBody("original295-spec.json"));
  const childBinding = JSON.parse(childBody("run-binding.template.json"));
  const wrapper = childBody("run_child295.py"), collector = childBody("collect_child295.py");
  const standalone = childBody("standalone/standalone_gate.py");
  const origin = JSON.parse(childBody("inputs/authority/runtime-origin.json"));
  const authorIndex = JSON.parse(pool[input.donors.child_author.computed_git_blob]);
  const peerIndex = JSON.parse(pool[input.donors.child_peer.computed_git_blob]);
  const bodyPart = (text, marker, next) => {
    const start = text.indexOf(marker), end = next ? text.indexOf(next,start+marker.length) : -1;
    if(start < 0 || (next && end < 0)) throw Error("Missing source block " + marker);
    return text.slice(start,end < 0 ? text.length : end);
  };
  const has = (id,text,needle) => check(id,text.includes(needle),needle);
  const order = (id,text,needles) => {
    const at = needles.map(x=>text.indexOf(x));
    check(id,at.every((x,i)=>x>=0 && (i===0 || x>at[i-1])),{needles,positions:at});
  };
  const get = (object,path) => {
    let value=object;
    for(const key of path) {
      if(value===null || typeof value!=="object" || !Object.prototype.hasOwnProperty.call(value,key))
        return {exists:false};
      value=value[key];
    }
    return {exists:true,value};
  };
  const lexical = text => {
    const stack=[],tokens=[]; let i=0,line=1;
    while(i<text.length){
      const c=text[i];
      if(c==="\n"){line++;i++;continue;}
      if(c==="#"){while(i<text.length&&text[i]!=="\n")i++;continue;}
      if(c==="'"||c==='"'){
        const triple=text.slice(i,i+3)===c.repeat(3), quote=triple?c.repeat(3):c;
        const at=i; i+=quote.length; let closed=false;
        while(i<text.length){
          if(text[i]==="\\"){i+=2;continue;}
          if(text.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;break;}
          if(text[i]==="\n"){if(!triple)return {ok:false,line,reason:"newline in simple string"};line++;}
          i++;
        }
        if(!closed)return {ok:false,line,reason:"unclosed string"};
        tokens.push({kind:"string",start:at,end:i,text:text.slice(at,i)});
        continue;
      }
      if("([{".includes(c)){stack.push({c,line});tokens.push({kind:c,start:i,end:i+1});}
      else if(")]}".includes(c)){
        const prior=stack.pop(), expected={")":"(","]":"[","}":"{"}[c];
        if(!prior||prior.c!==expected)return {ok:false,line,reason:"delimiter mismatch"};
        tokens.push({kind:c,start:i,end:i+1});
      } else if(c===":") tokens.push({kind:":",start:i,end:i+1});
      i++;
    }
    return {ok:stack.length===0,tokens,reason:stack.length?"unclosed delimiter":null};
  };
  const literalDictKeys = (text,marker) => {
    const at=text.indexOf(marker); if(at<0)throw Error("Missing dictionary "+marker);
    const start=text.indexOf("{",at);
    const lex=lexical(text.slice(start));
    if(!lex.ok)throw Error("Dictionary lexical source check failed");
    let depth=0; const keys=[];
    for(let i=0;i<lex.tokens.length;i++){
      const t=lex.tokens[i];
      if(t.kind==="{"){depth++;continue;}
      if(t.kind==="}"){if(--depth===0)break;continue;}
      if(t.kind==="string"&&depth===1&&lex.tokens[i+1]?.kind===":"){
        const value=t.text.slice(1,-1);
        if(/^[a-zA-Z0-9_]+$/.test(value))keys.push(value);
      }
    }
    return keys;
  };

  check("input.schema",input.schema==="p196-original18-r95-child295-host-author-input-v1");
  check("inverse.schema",inv.schema==="p196-original18-r95-child295-host-whole-inverse-v1");
  check("inverse.exact34",inv.files.length===34&&inv.file_count===34);
  check("inverse.exact4-creations",inv.stage_count===4&&inv.position_count===4);
  check("inverse.child30-literal",inv.unchanged_child_files===30&&inv.child_source_edits===0&&inv.scope_edits===0);
  for(const [pin,body] of Object.entries(pool)){
    check("pool."+pin,typeof body==="string"&&identity(body).computed_git_blob===pin,{bytes:identity(body).bytes});
  }
  let stages=0,positions=0;
  for(const file of inv.files){
    const after=pool[file.after_ref];
    check("file.identity."+file.filename,eq(identity(after),file.after));
    check("file.path."+file.filename,file.path.startsWith(input.publication_directory+"/")||
      file.path.startsWith(spec.child.publication_directory+"/"));
    if(file.role==="unchanged_frozen_child"){
      check("file.literal."+file.filename,file.before_ref===file.after_ref&&file.stages.length===0);
      check("file.reverse."+file.filename,pool[file.before_ref]===after);
    }else{
      let current="";
      for(const stage of file.stages){
        stages++;positions++;
        check("stage.creation."+file.filename,stage.kind==="whole_creation"&&stage.before_ref===null&&
          stage.position.offset_utf16===0&&stage.position.old===""&&stage.position.new_ref===file.after_ref);
        current=pool[stage.position.new_ref];
      }
      check("file.forward."+file.filename,current===after);
      check("file.inverse."+file.filename,current.slice(current.length)===""&&file.before_ref===null);
    }
  }
  check("inverse.positions-total",stages===4&&positions===4);
  check("selected.roles",eq(Object.keys(input.selected).sort(),["activation","controller","spec","workflow"]));
  for(const [role,pin] of Object.entries(input.selected))check("selected."+role,eq(identity(source(role)),pin));
  for(const [role,row] of Object.entries(input.donors))check("donor."+role,eq(identity(pool[row.computed_git_blob]),
    {bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));

  check("spec.schema",spec.schema==="p196-original18-r95-child295-actions-host-v1");
  check("spec.repository",spec.repository==="taco-jpg/p196-algorithm");
  check("spec.branch",spec.branch==="research/serotine90-zero-gap-predecessor-20261224");
  check("spec.child-index",spec.child.author_index===input.donors.child_author.computed_git_blob&&
    spec.child.reviewed_index===input.donors.child_peer.computed_git_blob);
  check("spec.child-peer-author-correspondence",peerIndex.selected_author_index===spec.child.author_index||
    stable(peerIndex.selected_author_index).includes(spec.child.author_index));
  check("spec.child30",spec.child.files.length===30);
  for(const row of spec.child.files){
    check("child.exact."+row.path,eq(identity(pool[row.computed_git_blob]),
      {bytes:row.bytes,computed_git_blob:row.computed_git_blob,sha256:row.sha256}));
    check("child.pair."+row.path,byPath[row.path]?.before_ref===row.computed_git_blob&&
      byPath[row.path]?.after_ref===row.computed_git_blob);
  }
  for(const [key,value] of Object.entries({new_targets:6,new_endpoints:8,new_arguments:110,
    reused_accepted_objects:15,infrastructure_modules:4,infrastructure_full_interface_statements:39,
    infrastructure_interface_arguments:199,total_fallback_native_stages:26})){
    check("frozen-scope."+key,scope.counts[key]===value);
  }
  check("frozen-scope.endpoints",scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===8);
  check("frozen-scope.full-callers",scope.targets.reduce((n,t)=>n+t.full_statements.reduce((a,b)=>a+b.explicit_arguments,0),0)===110);
  check("frozen-scope.graph",scope.source_nodes.length===25&&scope.counts.source_edges===37);
  check("frozen-scope.no-ledger",scope.ledger_written===false&&scope.trace_synthesized===false&&scope.canonical_verifier_invoked===false);
  check("frozen820-selected",scope.targets.some(x=>x.git_blob==="820f9161294eb2400dc804a1ec668f3666795492"));
  check("frozen-blockers-empty",eq(childSpec.source_activation_blockers,[]));
  check("frozen295-authority",childSpec.parent.artifact.id===17936872470&&
    childSpec.parent.artifact.bytes===2625312658&&childSpec.parent.artifact.sha256===spec.child.original295_sha256);
  check("frozen322-products",Object.keys(childSpec.all322_product_records).length===322);
  check("frozen46-keys",Object.keys(childSpec.all46_module_keys).length===46);
  check("frozen-ledger16516",childSpec.current_ledger.record.bytes===16516);
  check("frozen-child-template",childBinding.state==="UNBOUND_INACTIVE"&&childBinding.child295_intake.enabled===false);
  check("host-future-null",Object.values(spec.future).every(x=>x===null));
  check("host-activation-inactive",activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_input_review===null);
  check("host-input-future-null",["base_commit","source_commit","run_id","job_id","root_input_review"].every(x=>input.activation[x]===null));
  check("host-newscope",eq(input.source_scope,{new_modules:6,endpoints:8,arguments:110,
    infrastructure_modules:4,infrastructure_endpoints:39,infrastructure_arguments:199,new_credit_for_infrastructure:0,
    retained_current_modules:46,retained_current_products:322,whole_current_ledger_bytes:16516}));

  const provider=origin.providers.runtime;
  for(const [field,expected] of Object.entries({artifact_id:provider.artifact_id,run_id:provider.run_id,
    source_commit:provider.source_commit,zip_sha256:provider.sha256,zip_max_bytes:provider.download_limit_bytes,
    tar_member:origin.runtime.tar_member,tar_sha256:origin.runtime.tar_sha256,
    manifest_member:origin.runtime.manifest_member,manifest_sha256:origin.runtime.manifest_sha256,
    regular_file_count:origin.runtime.regular_file_count,checker_commit:origin.runtime.checker_commit})){
    check("runtime.origin."+field,spec.runtime[field]===expected);
  }
  for(const field of ["manifest_relative_path","manifest_sha256","regular_file_count","checker_commit",
    "lean_relative_path","checker_relative_path","lean_sha256","checker_sha256","standard_imports","expected_version"]){
    check("runtime.frozen."+field,eq(spec.runtime[field],scope.runtime[field]));
  }
  check("runtime.new-host-one-vs-frozen-zero",spec.runtime.host_runtime_provider_requests===1&&
    spec.runtime.unchanged_child_scope_provider_requests===0&&scope.runtime.provider_requests===0&&
    spec.child.child_component_runtime_provider_requests===0);
  check("runtime.no-exact-zip-length-invented",spec.runtime.zip_exact_bytes===null);
  check("runtime.no-tool-build-or-elan",spec.runtime.tool_builds===0&&spec.runtime.elan_installations===0);
  check("runtime.no-alternative",spec.runtime.compatibility_relabeling===false&&spec.runtime.alternative_runtime_allowed===false);
  check("runtime.manifest-unheld-qualified",input.runtime_schema_evidence.literal_runtime_manifest_held===false&&
    input.runtime_schema_evidence.complete_manifest_acquired_and_authenticated_only_in_future_host===true);
  check("metadata.one-current-attempt",spec.current_job_metadata.requests===1&&spec.current_job_metadata.expected_jobs===1&&
    spec.current_job_metadata.attempt_is_bound_by_endpoint===true&&spec.current_job_metadata.original_provider_metadata_calls===0);
  check("metadata.exact-route",spec.current_job_metadata.endpoint_template===
    "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/runs/{run_id}/attempts/1/jobs?per_page=100");
  check("metadata.actual-fields-documented",spec.current_job_metadata.fields.every(x=>input.current_jobs_api_evidence.fields.includes(x)));
  check("metadata.no-response-attempt-assumption",!code.includes('job["run_attempt"]')&&!code.includes('job["attempt"]'));
  check("limits.native-unchanged",spec.limits.child_wall_seconds===1800&&spec.limits.child_cpu_seconds===1800&&
    spec.limits.child_audit_seconds===60&&spec.limits.child_compiler_seconds===30&&spec.limits.child_cleanup_seconds===3&&
    spec.limits.virtual_memory_bytes===8589934592&&spec.limits.threads===1&&spec.limits.default_stack_unchanged===true);
  check("limits.separate-runtime-preparation",spec.limits.runtime_prepare_wall_seconds===600&&
    spec.limits.runtime_download_wall_seconds===300&&spec.limits.metadata_wall_seconds===30);
  check("limits.bounded-collections",spec.limits.child_collection_wall_seconds===300&&spec.limits.host_collection_wall_seconds===300);
  check("limits.full-host-custody-cap",spec.limits.host_collection_max_total_bytes>=
    spec.runtime.zip_max_bytes+childSpec.collection_contract.max_total_bytes);
  check("paths.runtime-child-disjoint",new Set([spec.paths.host_output_directory,spec.paths.runtime_directory,
    spec.paths.child_work_directory,spec.paths.child_inputs_directory]).size===4);
  check("paths.exact-child-work",spec.paths.child_work_directory===childSpec.paths.whole_output_work);
  check("paths.exact-child-inputs",spec.paths.child_inputs_directory===childSpec.paths.input_directory);
  check("paths.no-original291-call",spec.child.original291_provider_requests===0);
  for(const role of ["controller","spec","workflow"]){
    const field={controller:"host_controller_git_blob",spec:"host_spec_git_blob",workflow:"workflow_git_blob"}[role];
    check("activation.pin."+role,activation[field]===input.selected[role].computed_git_blob);
  }
  check("activation.exact2",eq(input.activation.paths,[spec.workflow.active_path,spec.workflow.activation_path])&&spec.workflow.activation_path_count===2);
  check("activation.actual-source-not-self-pinned",!("source_commit" in activation)&&!("run_id" in activation)&&!("job_id" in activation));
  has("controller.spec-pin",code,'SPEC_GIT = "'+input.selected.spec.computed_git_blob+'"');
  has("workflow.controller-pin",workflow,'"bootstrap_host.py": "'+input.selected.controller.computed_git_blob+'"');
  has("workflow.spec-pin",workflow,'"host-spec.json": "'+input.selected.spec.computed_git_blob+'"');
  check("workflow.only-push",workflow.includes("\non:\n  push:\n")&&!/^\s*(pull_request|workflow_dispatch|schedule):/m.test(workflow));
  const trigger=bodyPart(workflow,"on:\n","permissions:\n");
  check("workflow.exact-branch-and-ownpath",trigger.includes("branches: ["+spec.branch+"]")&&
    (trigger.match(/\.github\/workflows\/[^\s]+/g)||[]).length===1&&trigger.includes(spec.workflow.active_path));
  check("workflow.job-binding",workflow.includes("  "+spec.workflow.job_key+":\n    name: "+spec.workflow.job_name+"\n"));
  check("workflow.timeout60",workflow.includes("    timeout-minutes: 60\n"));
  check("workflow.no-elan-install",!/\belan\b|elan-init|curl --/.test(workflow));
  check("workflow.old-native295-untouched",input.donors.prior_workflow.computed_git_blob==="16d1f07d4788a731c7f2185839f4e4a94bad3f82"&&
    !inv.files.some(x=>x.path===".github/workflows/serotine90-source35-correlated-zero-prefix-nine-source-native.yml"));
  check("workflow.child-commands-literal",workflow.includes('"$P196_CHILD_PACKET/run_child295.py" run-bound')&&
    workflow.includes('"$P196_CHILD_PACKET/collect_child295.py" collect'));
  check("workflow.no-extra-native-command",!/\blake\b|\blean4checker\b|python3 -B tools\/verify/.test(workflow));
  check("workflow.resource-cap",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1800")&&
    workflow.includes("timeout --signal=TERM --kill-after=5s 1800s"));
  check("workflow.explicit-failure-status-continuation",(workflow.match(/set \+e/g)||[]).length===2&&
    workflow.includes('child_status=$?')&&workflow.includes('collection_status=$?'));
  check("workflow.token-only-two-steps",(workflow.match(/GH_TOKEN:/g)||[]).length===2);
  check("workflow.always-collection",(workflow.match(/if: always\(\)/g)||[]).length===3);
  check("workflow.fallback-upload-explicit",workflow.includes("steps.host_collection.outputs.child_fallback == 'true'")&&
    workflow.includes("serotine90-original18-child-fallback-"));
  order("workflow.complete-order",workflow,["Authenticate host bytes","Bind the current numeric job",
    "Run the unchanged fixed-six child","Preserve unchanged child evidence","Retain complete R95 and295 custody",
    "Upload full original runtime","Upload explicit child diagnostic fallback"]);

  const lex=lexical(code);
  check("python.lexical-strings-delimiters",lex.ok,{reason:lex.reason||null,qualification:"Pure-JS lexical check; not a Python AST execution"});
  check("python.no-local-execution-claim",input.qualifications.no_python_ast_controller_or_native_execution===true);
  check("python.no-original-intake-claim",input.qualifications.no_actual_github_current_metadata_or_original_acquisition===true);
  check("python.no-legacy-proof-rerun",input.qualifications.child_author_or_math_checks_not_repeated===true);
  check("python.no-shell-eval",!code.includes("shell=True")&&!code.includes("os.system(")&&!code.includes("eval("));
  check("python.no-top-level-main-call",code.endsWith('if __name__ == "__main__":\n    main()\n'));
  const reads=[];
  for(const m of code.matchAll(/\b(?:self\.)?spec((?:\["[^"]+"\])+)/g)){
    const path=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]), found=get(spec,path);
    check("spec-access."+m.index,found.exists,path);
    reads.push({offset_utf16:m.index,path,value_type:Array.isArray(found.value)?"array":
      found.value===null?"null":typeof found.value});
  }
  check("spec-access.complete-inventory",eq(reads,input.complete_spec_accesses));
  const aliases={rt:spec.runtime,w:spec.workflow,limits:spec.limits,contract:spec.current_job_metadata,
                 child_spec:childSpec,scope};
  for(const [alias,object] of Object.entries(aliases)){
    const regex=new RegExp("\\b"+alias+'((?:\\["[^"]+"\\])+)','g');
    for(const m of code.matchAll(regex)){
      const path=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);
      check("alias-access."+alias+"."+m.index,get(object,path).exists,path);
    }
  }
  const acceptanceKeys=literalDictKeys(wrapper,"return {\n        \"schema\": \"p196-original18-child295-scoped-acceptance-v1\"");
  const collectionKeys=literalDictKeys(collector,'result = {\n        "schema": contract["schema"]');
  check("child.acceptance-dictionary-extracted",acceptanceKeys.length>=40&&acceptanceKeys.includes("job_id"));
  check("child.collection-dictionary-extracted",collectionKeys.length>=30&&collectionKeys.includes("request_count_known"));
  for(const [name,keys] of [["child_acceptance",acceptanceKeys],["child_collection",collectionKeys]]){
    for(const m of code.matchAll(new RegExp("\\b"+name+'\\["([^"]+)"\\]','g'))){
      check("receipt-access."+name+"."+m.index,keys.includes(m[1]),m[1]);
    }
  }
  const gAPIs=["load_scope","runtime_inventory"];
  for(const name of gAPIs)check("standalone-api."+name,standalone.includes("def "+name+"("));
  for(const name of ["exact_scope","check_binding"])check("wrapper-api."+name,wrapper.includes("def "+name+"("));
  check("binding.schema-literal",childBinding.schema==="p196-original18-standalone-root-binding-v1");
  check("binding.host-template-retained",childBinding.source_commit===null&&childBinding.run_id===null&&
    childBinding.job_id===null&&childBinding.input_root===null&&childBinding.runtime_root===null);
  check("binding.sole295-template",childBinding.child295_intake.artifact_id===17936872470&&
    childBinding.child295_intake.authority_spec_git_blob===spec.child.files.find(x=>x.path.endsWith("/original295-spec.json")).computed_git_blob);
  const guards=[
    ["source.Git-exact-parent",'parents == [env["source_commit"], activation["base_commit"]]'],
    ["source.only-two-paths",'actual_changes == {w["active_path"]: "A", w["activation_path"]: "M"}'],
    ["source.clean-worktree",'["status", "--porcelain=v1", "--untracked-files=all"]'],
    ["source.inactive-workflow-exact",'active_raw == inactive_raw and active_rec == inactive_rec'],
    ["source.all30-before-intake",'require(len(selected) == 30'],
    ["source.base-child-pins",'tracked[name][1] == row["computed_git_blob"]'],
    ["source.no-prior-work",'An owned attempt directory already exists'],
    ["source.no-prior-binding",'A prior child run binding exists'],
    ["source.actual-env-attempt",'env.get("GITHUB_RUN_ATTEMPT") == "1"'],
    ["source.actual-workflow-sha",'env.get("GITHUB_WORKFLOW_SHA") == source'],
    ["source.actual-workflow-ref",'spec["repository"] + "/" + w["active_path"] + "@refs/heads/"'],
    ["metadata.actual-positive-job",'type(job.get("id")) is int and job["id"] > 0'],
    ["metadata.exact-run",'job["run_id"] == run_id'],
    ["metadata.in-progress-only",'"head_branch": self.spec["branch"], "status": "in_progress"'],
    ["metadata.full-raw-preserved",'partial.rename(final)'],
    ["metadata.no-secret-fields",'The signed URL is never written to a receipt'],
    ["download.no-automatic-redirect",'urllib.request.build_opener(NoRedirect())'],
    ["download.only302",'require(error.code == 302'],
    ["download.no-storage-token",'headers={"User-Agent": "p196-original18-exact-runtime-host"}'],
    ["download.pinned-whole-sha",'sha.hexdigest() == rt["zip_sha256"]'],
    ["download.no-exact-length-assumption",'length = response.headers.get("Content-Length")'],
    ["runtime.pinned-manifest",'rt["manifest_sha256"], limits["runtime_manifest_bytes"]'],
    ["runtime.pinned-tar",'rt["tar_sha256"], rt["zip_max_bytes"]'],
    ["runtime.no-math-provenance",'manifest["p196_compilations"] == 0'],
    ["runtime.no-replay-provenance",'manifest["p196_replays"] == 0'],
    ["runtime.all4672",'regular == rt["regular_file_count"] == 4672'],
    ["runtime.exact-leaf-closure",'seen_leaves == leaves and extracted_bytes == total_bytes'],
    ["runtime.no-hardlinks",'Runtime tar type differs or uses a hardlink/special member'],
    ["runtime.symlinks-contained",'resolved.is_relative_to(self.runtime)'],
    ["runtime.frozen-validator",'self.g.runtime_inventory(self.scope, self.runtime, True)'],
    ["runtime.manifest-raw-copy",'"receipts/runtime-manifest.original.json"'],
    ["binding.numeric-job",'job_id=self.job["job_id"]'],
    ["binding.actual-source",'source_commit=self.source_receipt["source_commit"]'],
    ["binding.actual-base",'base_commit=self.activation["base_commit"]'],
    ["binding.actual-run",'run_id=self.source_receipt["run_id"]'],
    ["binding.frozen-validation",'wrapper.check_binding(self.g, self.scope, raw, child_spec, self.tmp)'],
    ["binding.no-historical-object-substitution",'binding["historical_compatibility_record"] is None'],
    ["binding.no-child-intake-before-native",'"original295_request_attempts_before_child": 0'],
    ["collection.counter-unknown",'counts = None'],
    ["collection.child-counter-unknown",'child_count = None'],
    ["collection.raw-accounting-copy",'"receipts/host-acquisition-accounting.original.json"'],
    ["collection.atomic-move",'child_original.rename(child_destination)'],
    ["collection.same-device",'child_original.stat().st_dev == out.stat().st_dev'],
    ["collection.no-byte-rewrite",'"product_bytes_inode_stats_and_link_counts_not_rewritten": True'],
    ["collection.exact-child-map",'observed_child_paths == expected_child_paths'],
    ["collection.complete-child-ledger-context",'"whole_nested_original291_and_older_remain_inside295": child_complete'],
    ["collection.acceptance-not-inferred",'"native_acceptance_claimed_by_collector": False'],
    ["collection.no-provider",'"original_acquisitions_by_collector": 0'],
    ["collection.no-native",'"native_processes_by_collector": 0'],
    ["collection.deadline",'time.monotonic() - started >= spec["limits"]["host_collection_wall_seconds"]'],
    ["collection.partial-bytes-retained",'"bytes_retained_in_output": True'],
    ["collection.last-binding",'binding_record = new_json(binding_path, result, out)'],
  ];
  for(const [id,needle] of guards)has(id,code,needle);
  const sourceGate=bodyPart(code,"def source_preflight(", "\n\nclass NoRedirect");
  order("source-gate-before-all-metadata",code,["context = source_preflight(spec, raw)",
    "bootstrap = RuntimeBootstrap(spec, raw, *context)","bootstrap.execute()"]);
  order("metadata-count-before-request",bodyPart(code,"    def job_metadata(", "    def runtime_response("),
    ['self.counts["current_job_metadata_request_attempts"] = 1','self.event("CURRENT_JOB_METADATA_REQUEST_STARTED")',
      'urllib.request.build_opener(NoRedirect()).open(']);
  order("runtime-count-before-original",bodyPart(code,"    def runtime_response(", "    def acquire_runtime("),
    ['self.counts["runtime_archive_endpoint_request_attempts"] = 1','self.event("R95_RUNTIME_ORIGINAL_REQUEST_STARTED"',
      'urllib.request.build_opener(NoRedirect()).open(']);
  order("runtime-partial-before-response",bodyPart(code,"    def acquire_runtime(", "    def zip_member("),
    ["fd = os.open(partial","response = self.runtime_response(token)","sha.hexdigest() == rt",
      "partial.rename(final)"]);
  order("bootstrap-runtime-before-binding",bodyPart(code,"    def execute(", "\n\ndef record_child_exit("),
    ["self.job_metadata(token)","self.acquire_runtime(token)","self.extract_runtime(archive)","self.bind_child()"]);
  order("collection-accounting-before-large-read",bodyPart(code,"def collect_host(", "\n\ndef main("),
    ["early-host-request-accounting","child_original.rename(child_destination)","early-child-request-accounting",
      "for directory, dirs, names in os.walk"]);
  check("source-gate.no-http-or-native",!sourceGate.includes("urlopen")&&!sourceGate.includes(".open(request")&&
    !sourceGate.includes("run-bound")&&!sourceGate.includes("--version"));
  check("qualification.no-ready-before-review",spec.status==="SOURCE_ONLY_ROOT_ACTIVATION_REQUIRED"&&
    input.qualifications.independent_host_peer_pending===true);
  const failures=checks.filter(x=>!x.pass);
  return {schema:"p196-original18-r95-child295-host-author-checks-v1",
    status:failures.length?"FAIL_SOURCE_ONLY":"PASS_SOURCE_ONLY_NOT_ACTIVATED",
    total_checks:checks.length,passed:checks.length-failures.length,failed:failures.length,
    scope:{new_host_files:4,unchanged_child_files:30,inverse_files:34,inverse_stages:4,inverse_positions:4,
      direct_host_spec_accesses:reads.length,new_modules:6,new_endpoints:8,new_arguments:110,
      infrastructure_modules:4,infrastructure_new_mathematical_credit:0,
      retained_current_products:322,complete_runtime_files:4672,current_job_metadata_reads_budget:1,
      runtime_original_requests_budget:1,child295_original_requests_budget:1,original291_requests_budget:0},
    qualifications:input.qualifications,checks};
}
