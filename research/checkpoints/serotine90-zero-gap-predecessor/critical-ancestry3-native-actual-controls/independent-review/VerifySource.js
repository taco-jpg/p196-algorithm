/* Independent source/data gate only. It never invokes the actual verifier or any decoder. */
function checkCritical67IndependentSource(input, U) {
  const checks=[];
  const need=(p,label)=>{if(!p)throw Error(label);checks.push({name:label,status:"PASS"});};
  const eq=(a,b,label)=>need(U.equalLosslessValues(a,b),label);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const authenticate=(w,label,expected)=>{
    need(w&&typeof w.body==="string"&&w.record,label+" complete body");
    const r=U.rawIdentity(U.utf8Encode(w.body,U.LIMITS.logical_record_bytes));
    U.assertIdentity(r,pin(w.record),label+" whole bytes");
    if(expected)U.assertIdentity(r,pin(expected),label+" fixed identity");
    need(true,label+" authenticated byte/SHA/Git identity");
    return w.body;
  };
  const fixed={
  "native_verifier": {
    "bytes": 47660,
    "computed_git_blob": "66bcbd42ae96d944edc79f02e3f726e00729099d",
    "sha256": "39e4499d1a5a887cc87e06c31b1bcf03bdc7112c173074cb8f7d5218e517f8eb"
  },
  "NULL_template": {
    "bytes": 226032,
    "computed_git_blob": "777427411ddad6039cc3fd50e9f43d673c9bc80a",
    "sha256": "ef7dfc45d5c0307b59cb0b10dc45f065d23affa6a5f05514c7b7d0cf65d5cb0a"
  },
  "output_contract": {
    "bytes": 37779,
    "computed_git_blob": "f764f2bf14df279111af8bf1f0caf12195ea2a2a",
    "sha256": "9a9ddc6b2e67c20a86a0b09452876036a68bc007444ce0e7e159c8afd76ed594"
  },
  "input_recipe": {
    "bytes": 5121,
    "computed_git_blob": "f77d2e0f7f4e278b705c7845632fa71f6b80a42d",
    "sha256": "be4da1783df402771eec40089eb809b5192281b47094155359c51c95912f9e62"
  },
  "construction_inverse": {
    "bytes": 1411288,
    "computed_git_blob": "d446df7114e552567bb6f6b210da7656003a3879",
    "sha256": "23549db5c2a23c84f75a6c67c302c59f389509b48ca1d2452fb9b921ecbcbfff"
  },
  "ownership_amendment": {
    "bytes": 93945,
    "computed_git_blob": "bdc97435741474583b54030aa9533549e1f941a5",
    "sha256": "9e9ca5fee4b096181a53b4bbbba4f6cc354d4cf9243a4044a4cc6540cb6eef81"
  },
  "author_index": {
    "bytes": 19164,
    "computed_git_blob": "272a3c112edd8e4cda097689a0d3a69880b81a32",
    "sha256": "91d2d13152c146c554fce5eac4c656c25ef83b9277c928b898df35ee8b15b2ae"
  },
  "author_checks": {
    "bytes": 97164,
    "computed_git_blob": "5d7992138205a822c8ed3b80110317a3af70c1c5",
    "sha256": "b9737fd6e66a4f3a980e1a86f4e342f45ebd2863e34e8a255b9735b9d5c6079c"
  },
  "author_review": {
    "bytes": 8756,
    "computed_git_blob": "cb8eab571881b0f32b75fce36fa20d3684589437",
    "sha256": "72793d10825e0d1df9d76b47f58e5935a20ac4dead1b61d3833769341ba5f0fa"
  },
  "producer_controller": {
    "bytes": 31712,
    "computed_git_blob": "b9b2bc84d84000076dd5ae0182e6e7ce0e767464",
    "sha256": "ef9b2d2aa17ae34453dc0e8270fea0517b8cbaeadcc391aff16e4638fb1816bc"
  },
  "producer_scope": {
    "bytes": 41703,
    "computed_git_blob": "e0a1225ace0de40d1951a16058f9a1fc9fba61eb",
    "sha256": "c266626d0e426d63751b72437c4c2642cbf7bc2ea875284013513fdf158fb613"
  },
  "producer_inactive": {
    "bytes": 1255,
    "computed_git_blob": "d21657b1df0faacb9db44839eab82a5d9d1cbaa3",
    "sha256": "34c0ba4ba022d074bfb12982dffc6eee8bcb0e8716f7976124c4f203da2c3a29"
  },
  "native_engine": {
    "bytes": 47799,
    "computed_git_blob": "c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a",
    "sha256": "bc9ebea157b0263c56fbfacca2f4853e898ee469d3cf07aa11d98a98ddc46a4e"
  },
  "raw_exporter": {
    "bytes": 7128,
    "computed_git_blob": "690777b2d99c3ea6284581dbe5f4f1c423d58e91",
    "sha256": "2554ea900f5dba20e27b8a5f60ce6cc734545da98344c0b0fb92a72c4bc757a6"
  },
  "outer_controller": {
    "bytes": 75331,
    "computed_git_blob": "1d5cb8349ad8187de7fb8cef55fdcbb43fb2361b",
    "sha256": "4aef4b4f8d3eabc9296fbc46ce60a5c913aeaf25246d424eb4b8b3b3875bd86b"
  },
  "outer_spec": {
    "bytes": 38078,
    "computed_git_blob": "5b8826bf0e73eb23177db0ad2d0125c624c9f23f",
    "sha256": "5f24bbc044e9f6901cbddda5c7f6c200a8f5b80b7148f621735c3f37df84f5e6"
  },
  "outer_workflow": {
    "bytes": 3247,
    "computed_git_blob": "20d2f3f434f1f12d520885ff941d4381d1fbcec9",
    "sha256": "e4f2f50b11bde7e4c7580a3e1c296a1c8bb65b06d1767e3503be79a6cc185daf"
  },
  "outer_inactive": {
    "bytes": 809,
    "computed_git_blob": "2a0b20e69c261bbe18b16027a4c818cc9c34a06c",
    "sha256": "f879b9878a3c99166eaa10fcde0630380e6ac5d77bfe836e7a6725184148162e"
  },
  "established_native_source_review": {
    "bytes": 24948,
    "computed_git_blob": "7574541ee122498d70b12998d6aa011f3fb95c9c",
    "sha256": "cc01e65bd0f7faf57bcf79a5b9dc58937fa355236154bec69e80215ead1c59aa"
  }
};
  need(input.schema==="p196-currentgaps-critical67-independent-source-input-v1","Exact independent source input");
  eq(Object.keys(input.artifacts).sort(),Object.keys(fixed).sort(),"Complete nineteen-source inventory");
  const text={},data={};
  for(const[k,r]of Object.entries(fixed))text[k]=authenticate(input.artifacts[k],k,r);
  authenticate(input.byte_utility,"Established byte utility",{bytes:20373,computed_git_blob:"1d78ea55b85fed2cc301e3a398b0a5569ad07dfa",sha256:"c2c6b6131c542f09d33e4a0fa45ad6e6cbb05f2bc8ca60b2e0b937b5eb366425"});
  for(const k of ["NULL_template","output_contract","construction_inverse","ownership_amendment","author_index","author_checks","author_review","producer_scope","producer_inactive","outer_spec","outer_inactive"])
    data[k]=JSON.parse(text[k]);
  const v=text.native_verifier,n=text.producer_controller,g=text.native_engine,o=text.outer_controller;
  const T=data.NULL_template,C=data.output_contract,S=data.producer_scope,B=data.producer_inactive,A=data.author_index;
  const compact=s=>s.replace(/\s+/g,"");
  const has=(key,s,label)=>need(compact(text[key]).includes(compact(s)),label);
  new Function(v+"\nreturn verifyCriticalAncestry3Actual;");
  need(true,"Actual verifier syntax parsed without invoking its entry");
  need((v.match(/function verifyCriticalAncestry3Actual\(/g)||[]).length===1,"One declared actual entry");
  need(!/\b(?:fetch|XMLHttpRequest|WebSocket|require)\s*\(\s*["'](?:https?:|child_process|fs|net)/.test(v),"No actual-control provider/process import");
  eq(input.review_scope.full_arities,[6,6,5,5,0,5],"Review's exact six full arities");
  need(input.review_scope.source_only===true&&input.review_scope.author741_reexecuted===false,"Source-only independent scope");
  need(input.review_scope.reviewer_authorship.includes("authored the native b9b2/e0a/d216"),"Producer-authorship disclosure");

  const construction=data.construction_inverse,amend=data.ownership_amendment;
  const reconstructed=new Map();
  let stages=0,positions=0;
  function pair(p,label){
    authenticate(p.before,label+" before");authenticate(p.after,label+" after");
    let body=p.before.body;
    for(const[sno,s]of p.stages.entries()){
      need(Number.isSafeInteger(s.offset)&&s.offset>=0&&typeof s.removed==="string"&&typeof s.inserted==="string",label+" span "+sno+" shape");
      need(body.slice(s.offset,s.offset+s.removed.length)===s.removed,label+" span "+sno+" exact removal");
      body=body.slice(0,s.offset)+s.inserted+body.slice(s.offset+s.removed.length);
      stages++;positions++;
    }
    need(body===p.after.body,label+" complete forward reconstruction");
    for(let j=p.stages.length-1;j>=0;j--){
      const s=p.stages[j];
      need(body.slice(s.offset,s.offset+s.inserted.length)===s.inserted,label+" reverse "+j+" exact insertion");
      body=body.slice(0,s.offset)+s.removed+body.slice(s.offset+s.inserted.length);
    }
    need(body===p.before.body,label+" complete reverse reconstruction");
    reconstructed.set(p.path,p.after);
  }
  eq(construction.counts,{files:4,derivations:2,creations:2,stages:30,positions:30},"Exact four-file construction counts");
  need(construction.pairs.length===4,"Four whole construction pairs");
  for(const[pno,p]of construction.pairs.entries())pair(p,"Construction "+pno);
  eq(amend.counts,{files:2,stages:2,positions:2},"Exact two-file ownership amendment");
  for(const[pno,p]of amend.pairs.entries()){
    need(reconstructed.has(p.path)&&reconstructed.get(p.path).body===p.before.body,"Ownership amendment exact predecessor "+pno);
    pair(p,"Ownership "+pno);
  }
  need(stages===32&&positions===32,"Complete thirty-two positioned reversible source changes");
  const suffixes={"VerifyNativeActual.js":"native_verifier","NativeInput.template.json":"NULL_template","OutputContract.json":"output_contract","InputRecipe.md":"input_recipe"};
  for(const[path,w]of reconstructed){
    const k=suffixes[path.split("/").at(-1)];
    need(k&&w.body===text[k],"Final inverse joins selected "+k);
  }
  need(construction.pairs[0].before.record.computed_git_blob==="700a3565e532a00d2466a35fed6d2b1cc6043810","Explicit full93 actual-source donor retained");
  need(construction.literal_reuses.length===2,"Two literal decoder/byte dependencies");
  for(const r of construction.literal_reuses)authenticate(r.source,"Literal reused "+r.path);
  const generic=construction.literal_reuses.find(x=>x.path.endsWith("/DecodeNativeRaw.js")).source;
  need(generic.record.computed_git_blob==="f0b23dd08e96aaad9b3dd705396340ac211bfee1","Unchanged generic native decoder");
  eq(C.selected.generic_decoder.record,pin(generic.record),"Contract exact decoder identity");
  need(C.selected.generic_decoder.unchanged===true,"Generic decoder remains literal");

  for(const[k,field]of Object.entries({native_verifier:"native_verifier",NULL_template:"NULL_template",output_contract:"output_contract",input_recipe:"input_recipe"}))
    eq(pin(A.selected[field]),pin(input.artifacts[k].record),"Author index selected "+k);
  const AR=data.author_checks;
  need(AR.status==="PASS_SOURCE_ONLY_NATIVE_ACTUAL_READER_UNINVOKED"&&AR.check_count===741&&AR.checks.length===741,"Existing author741 result authenticated only");
  need(AR.checks.every(x=>x.status==="PASS"),"Existing author741 recorded PASS rows");
  const filenames={"native_verifier":"VerifyNativeActual.js","NULL_template":"NativeInput.template.json","output_contract":"OutputContract.json","input_recipe":"InputRecipe.md"};
  for(const[k,f]of Object.entries(filenames))eq(pin(AR.selected[f]),pin(input.artifacts[k].record),"Existing author result selected "+f);
  for(const k of ["actual_verifier_invocations","decoder_invocations","synthetic_fixture_invocations","old_source_gate_reruns","old_native_or_mathematical_suite_reruns","provider_requests","original_LOG_requests","archive_requests","native_processes","ref_mutations"])
    need(AR[k]===0,"Established author operation zero: "+k);

  const fixedTemplate={fixed_scope:"producer_scope",fixed_binding_template:"producer_inactive"};
  for(const[k,p]of Object.entries(fixedTemplate)){
    authenticate(T[k],"Template "+k,input.artifacts[p].record);
    need(T[k].body===text[p],"Literal template "+k+" body");
  }
  for(const[k,sha]of Object.entries({fixed_foundation_authority:"13e2d761d4eebec5942198e0fe67983e635ff06e",fixed_admitted25_root:"d06efefc91a98e9d7b1c8c749182c71212160a20",fixed_admitted25_peer:"83e03790f12e871829dafa96089164fc71929158"})){
    authenticate(T[k],"Template historic "+k);
    need(pin(T[k].record).computed_git_blob===sha,"Exact fixed historical "+k);
  }
  const ext=["host_controller_record","host_run_binding_record","original_job_log_record","decoder_record","binding_decoder_record","host_source_review","host_actual_output_review","source_commit","base_commit","run_id","job_id","attempt","terminal_outcome","workflow_name","job_name","os_defpath","runner_temp","component_binding_original","foundation_copy_original","current_carrier_expected","materialization_paths","raw_file_records"];
  eq(Object.keys(T.external_expected).sort(),ext.sort(),"All twenty-two external field names");
  for(const k of ext)need(T.external_expected[k]===null,"No fabricated current external "+k);
  eq(T.raw_files,{},"No actual or synthetic originals in template");
  for(const[k,x]of Object.entries(C.current))need(x===null,"Contract current observation remains NULL: "+k);
  need(T.qualification.partial_output_cannot_enter_full_acceptance===true&&T.qualification.current_execution_unobserved===true,"Template honest absent-output qualification");
  has("native_verifier",'const authored=(w,expected,label)=>',"Separate pinned authored-report reader");
  has("native_verifier","const value=JSON.parse(w.body);","Historical authored reports preserve embedded lossless tags");
  has("native_verifier","return U.parseLosslessJSON(body);","Genuine current JSON parsed losslessly");
  has("native_verifier","Number.isSafeInteger(x) && !Object.is(x, -0)","Unsafe rounded untagged numeric values rejected");
  has("native_verifier","BigInt(","Exact decimal comparisons use integers");
  has("native_verifier","U.NUMBER_TAG","Original numeric token tags retained");
  has("native_verifier","device","Whole filesystem epoch includes device");
  for(const k of ["inode","mode","size","mtime_ns","ctime_ns","links"])
    has("native_verifier",k,"Whole filesystem epoch includes "+k);

  eq(S.counts.fresh_modules,3,"Exactly three fresh modules");
  eq(S.counts.new_full_endpoints,6,"Exactly six endpoints");
  eq(S.counts.explicit_arguments,27,"Exactly twenty-seven arguments");
  eq(S.counts.native_stages,9,"Exactly nine native stages");
  eq(S.infrastructure,[],"No infrastructure compile scope");
  eq([S.counts.retained_parent_objects,S.counts.retained_parent_context_files,S.counts.initial_context_objects,S.counts.initial_context_files,S.counts.final_context_objects,S.counts.final_context_files],[1,2,1,8,4,11],"Strict one-Foundation context progression");
  const arities=S.targets.flatMap(x=>x.full_statements.map(y=>y.explicit_arguments));
  eq(arities,[6,6,5,5,0,5],"All six complete argument arities, including zero");
  eq(S.targets.map(x=>x.module),["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor","P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction","P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"],"Exact three-module topological order");
  need(C.full_interfaces.length===3,"Contract contains complete three-module interfaces");
  for(const[i,row]of S.targets.entries()){
    const contract=C.full_interfaces[i];
    for(const k of ["module","source","audit","imports","endpoints","full_statements","source_axiom_endpoints","source_print_names","audit_axiom_endpoints","audit_example_arities"])
      eq(contract[k],row[k],"Complete contract interface "+i+" "+k);
    eq(row.imports,[i===0?"P196.Foundations.LychrelDigitSums":S.targets[i-1].module],"Minimal admitted/new dependency "+i);
    need(row.classification==="NEW_SOURCE"&&row.prior_native_attempts===0&&row.source_native_acceptance===null,"No prior current native acceptance "+i);
    eq(row.supplemental_statements,[],"No supplemental scope "+i);
    eq(row.source_axiom_endpoints,row.endpoints,"All source endpoints queried "+i);
    eq(row.audit_axiom_endpoints,row.endpoints,"All imported audit endpoints queried "+i);
    for(const f of row.full_statements){
      need(f.full_header.length>0&&f.public_header.length>0&&f.full_block.includes(f.full_call),"Whole typed call retained "+f.endpoint);
      need(f.explicit_arguments===f.argument_names.length&&f.arguments.length===f.explicit_arguments,"Full binder count "+f.endpoint);
      eq(f.argument_names,f.arguments.map(x=>x.name),"Argument order/type records "+f.endpoint);
      need(f.audit_git_blob===(row.audit.git_blob||row.audit.computed_git_blob),"Exact full audit binding "+f.endpoint);
    }
  }
  const foundationPaths=Object.keys(S.foundation_context).sort();
  eq(foundationPaths,["P196/Foundations/LychrelDigitSums.lean","P196/Foundations/LychrelDigitSums.olean"],"Only the two Foundation project paths");
  need(pin(S.foundation_context[foundationPaths[0]]).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2","Exact accepted Foundation source");
  need(pin(S.foundation_context[foundationPaths[1]]).computed_git_blob==="63f80c5d3211e3835241337b7622593246519fb3","Exact accepted R95 Foundation object");
  has("native_verifier",'keys(baseEpoch,Object.keys(scope.foundation_context)',"Actual restored Foundation has exact two keys");
  has("native_verifier",'keys(parent.parent_object_epoch,[f.module]',"Only one actual restored object module");
  has("native_verifier",'keys(parent.initial_context_records,[...Object.keys(baseEpoch),...targets.flatMap(r=>[r.context_source,r.context_audit])]',"Initial current epoch has only Foundation and six new inputs");
  has("native_verifier",'Object.keys(finalEpoch).length===11',"Final context exact eleven files");
  has("native_verifier",'Object.keys(finalEpoch).filter(p=>p.endsWith(".olean")).length===4',"Final context exact four objects");
  has("native_verifier",'same(a.parent_context_epoch,baseEpoch',"Acceptance retains complete original Foundation epoch");
  has("native_verifier",'same(a.final_context_records,finalEpoch',"Acceptance joins complete final epoch");
  has("native_verifier",'same(a.whole_current_carrier,parent.current_carrier_record',"Protected current carrier epoch joins acceptance");

  const stageNames=[];
  for(let i=0;i<3;i++)for(let k=0;k<3;k++)stageNames.push(String(3*i+k+1).padStart(2,"0")+"-"+["compile","replay","audit"][k]);
  eq(stageNames,S.output_contract.native_stage_prefixes,"All nine ordered compile/replay/audit names");
  const names=["compiler-before-native",...stageNames,"compiler-after-native"],members=[];
  for(const name of names){
    for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])members.push("stages/"+name+"/"+tail);
    if(name.startsWith("compiler-"))members.push(name+".json");
    else members.push("stage-inputs/"+name+".json","stage-results/"+name+".json");
  }
  members.push("critical-ancestry3-foundation-validation.json","critical-ancestry3-acceptance.json","attempt-result.json");
  need(members.length===67&&new Set(members).size===67,"Independent exact success-member derivation");
  eq(members.sort(),C.native_raw.success_members,"Literal sixty-seven complete member names");
  need(S.output_contract.success_raw_members===67&&C.native_raw.complete_success_files===67,"Both native contracts retain67");
  need(C.native_raw.chunk_raw_bytes===32768&&C.native_raw.generic_decoder_per_file_recovery_cap===8388608,"Native chunk and decoder bounds unchanged");
  has("native_verifier",'expectedSuccess.length===67&&new Set(expectedSuccess).size===67',"Actual verifier enforces67 identity set");
  has("native_verifier",'keys(input.raw_files,Object.keys(e.raw_file_records)',"Actual raw map exactly external decoded map");
  has("native_verifier",'expectedSuccess.includes(name)',"Unknown native members rejected");
  has("native_verifier",'part.offset===offset',"Part ordering/gaps rejected");
  has("native_verifier",'U.decodeCanonicalBase64',"Canonical byte transport required");
  has("native_verifier",'U.rawIdentity(bytes)',"Whole raw identity authenticated");
  has("native_verifier",'missingSuccess.length===0',"Successful output requires all67 originals");
  has("native_verifier",'same(attempted,stageNames.slice(0,attempted.length)',"Only serial contiguous native stages");
  has("native_verifier",'attempted.length===9',"All nine stages required for full success");
  has("native_verifier",'keys(observedCompilers,["before-native","after-native"]',"Both complete compiler observations required");

  eq(C.separate_host_originals.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"One binding plus genuine Foundation copy");
  for(const[k,x]of Object.entries(data.outer_spec.host_binding_export))
    eq(C.separate_host_originals[k],x,"Separate actual export contract "+k);
  eq(C.separate_host_originals.transfer_ids,[9100000000,9100000001],"Exact two separate transfer IDs");
  need(C.separate_host_originals.native_raw_members_added===0,"Separate original exports add no native files");
  has("native_verifier",'hashText(e.component_binding_original.body,e.component_binding_original.record',"Whole current original binding bytes authenticated");
  has("native_verifier",'hashText(e.foundation_copy_original.body,e.foundation_copy_original.record',"Whole genuine copy receipt authenticated");
  has("native_verifier",'keys(binding,Object.keys(inactive)',"No extra materialized binding fields");
  has("native_verifier",'const dynamic=new Set(Object.keys(inactive).filter(k=>inactive[k]===null));dynamic.add("state");',"Only inactive NULL fields/state may materialize");
  has("native_verifier",'keys(e.materialization_paths,["input_root","runtime_root","whole_current_carrier_custody"]',"Exact three genuine outer materialization paths");
  has("native_verifier",'binding[k].startsWith(e.runner_temp+"/")',"Materialization remains within owned runner root");
  has("native_verifier",'new Set(Object.values(e.materialization_paths)).size===3',"Distinct materialization roots");
  has("native_verifier",'pinned(binding.current_carrier_record,e.current_carrier_expected',"Exact external current carrier join");
  has("native_verifier",'pinned(e.foundation_copy_original.record,binding.foundation_copy_receipt_record',"Binding/copy whole-byte join");
  has("native_verifier",'same(copy.copied_files,scope.foundation_context',"Exact copied Foundation pair");
  has("native_verifier",'same(copy.foundation_authority,fa.record',"Copied pair original admission authority");
  has("native_verifier",'pinned(copy.compact_record,fa.compact_record',"Copied pair exact compact320 provenance");
  for(const k of ["accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts"]){
    has("outer_controller",'"'+k+'":0',"Producer copy records zero "+k);
    has("native_verifier",'"'+k+'"',"Reader checks copy zero "+k);
  }
  has("outer_controller",'"root_input_review":self.source["root_host_review"]',"Literal producer binds Root input review");
  has("outer_controller",'"current_host_source_review":self.source["root_host_review"]',"Literal producer binds same current host review");
  has("native_verifier",'same(binding.root_input_review,e.host_source_review',"Reader joins Root source review");
  has("native_verifier",'same(binding.current_host_source_review,e.host_source_review',"Reader joins current source review");

  const schemas=["p196-original18-owned-stage-start-v1","p196-original18-owned-stage-result-v1","p196-original18-exact-compiler-observation-v1"];
  for(const schema of schemas){has("native_engine",schema,"Literal inherited producer schema "+schema);has("native_verifier",schema,"Actual reader schema "+schema);}
  const fields=["overall_remaining_seconds","cpu_remaining_seconds","cpu_affinity","virtual_memory_bytes","default_stack_unchanged","source_commit","elapsed_seconds","aggregate_wall_seconds","raw_streams_complete","residual_group_after_leader_exit","cleanup_error","warning_seen"];
  for(const field of fields){has("native_engine",'"'+field+'"',"Producer original process field "+field);has("native_verifier",field,"Reader original process join "+field);}
  const flags=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"];
  for(const flag of flags){has("native_engine",flag,"Unchanged inherited native flag "+flag);has("native_verifier",flag,"Actual strict native flag "+flag);}
  has("native_verifier",'[checker,"-v",s.row.module]',"Official same-object replay command");
  has("native_verifier",'same(start.command,commands[name]',"Exact original command matching");
  has("native_verifier",'same(c.process,p',"Compiler observation same original process");
  has("native_verifier",'stderr_used_for_version===false',"No stderr version substitution");
  has("native_verifier",'c.lean_identity.sha256===scope.runtime.lean_sha256',"Exact current R95 executable");
  has("native_verifier",'same(env,environment',"Environment remains identical across stages");
  has("native_verifier",'Duplicate axiom endpoint',"Duplicate axiom reports rejected");
  has("native_verifier",'keys(out,row.endpoints',"All exact qualified axiom endpoints");
  has("native_verifier",'scope.allowed_axioms.includes(x)',"Only selected standard axioms accepted");
  has("native_verifier",'same(fresh.full_statements,row.full_statements',"Full typed statements retained in actual acceptance");
  has("native_verifier",'same(fresh.source_observed_axioms,stages[',"Accepted source axiom map matches original");
  has("native_verifier",'same(fresh.observed_axioms,stages[auditName].observed_axioms',"Accepted audit axiom map matches original");

  eq(S.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Cumulative1200 group");
  eq(S.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No prior native debit");
  eq(C.resources.group,S.native_group_caps,"Contract group matches producer");
  eq(C.resources.prior,S.prior_native_costs,"Contract prior matches producer");
  eq(C.resources.limits,S.limits,"All complete resource caps unchanged");
  need(S.limits.overall_wall_seconds===1800&&S.limits.overall_cpu_seconds===1800&&S.limits.virtual_memory_bytes===8589934592&&S.limits.one_cpu===true&&S.limits.per_audit_wall_seconds===60&&S.limits.compiler_version_wall_seconds===30&&S.limits.cleanup_wall_seconds===3,"Nominal limits and exact finite stage controls");
  has("producer_controller",'caps["wall_seconds"] - (self.limits["overall_wall_seconds"] - wall)',"Producer clamps cumulative wall to1200");
  has("producer_controller",'caps["cpu_seconds"] - (self.limits["overall_cpu_seconds"] - cpu)',"Producer clamps measured CPU to1200");
  for(const field of ["prior_wall_seconds","prior_cpu_seconds","current_wall_seconds","current_measured_child_cpu_seconds","wall_cap_seconds","cpu_cap_seconds"]){
    has("producer_controller",'"'+field+'"',"Genuine native cost producer field "+field);
    has("native_verifier",'"'+field+'"',"Native cost reader field "+field);
  }
  has("native_verifier",'r.prior_wall_seconds===0&&r.prior_cpu_seconds===0&&r.wall_cap_seconds===1200&&r.cpu_cap_seconds===1200',"Exact zero prior and1200 observed budget");
  has("native_verifier",'checkCosts(a.native_costs,"Acceptance",true)',"Successful acceptance is within cumulative cap");
  has("native_verifier",'cmp(attempt.native_costs.current_wall_seconds,a.native_costs.current_wall_seconds)>=0',"Close wall observation follows acceptance");
  has("native_verifier",'cmp(attempt.native_costs.current_measured_child_cpu_seconds,a.native_costs.current_measured_child_cpu_seconds)>=0',"Close measured CPU follows acceptance");
  has("native_verifier",'final_cpu_measurement:a.native_costs.current_measured_child_cpu_seconds',"Final CPU from genuine measured receipt");

  has("native_verifier",'status:"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ADMISSION"',"Partial failure never full acceptance");
  has("native_verifier",'full_component_admission:false',"Failure retains no batch admission");
  has("native_verifier",'diagnostic_accepted_fresh_modules:attempt.accepted_fresh_modules',"Completed prefix retained only as diagnostic");
  has("native_verifier",'host_custody_or_archive_authenticated_by_this_verifier:false',"No inferred outer/archive authentication");
  has("native_verifier",'binary_payloads_acquired_or_authenticated_by_this_verifier:false',"No invented binary payload verification");
  has("native_verifier",'status:"MATCHED_CRITICAL_ANCESTRY3_COMPONENT_ORIGINALS_PENDING_ROOT_HOST_ADMISSION"',"Native original matching remains pending Root host admission");
  has("native_verifier",'attempt.raw_export_errors.length===0',"No successful native export errors accepted");
  need(v.indexOf('if(e.terminal_outcome==="FAILURE")')<v.indexOf('const a=needJSON("critical-ancestry3-acceptance.json")'),"Failure branch precedes full acceptance");
  eq(C.semantics.allowed_axioms,["Classical.choice","Quot.sound","propext"],"Allowed standard axiom set");
  need(C.semantics.completed_prefix_only_diagnostic_without_separate_root_and_peer===true,"Contract preserves separate scoped-admission obligation");

  need(C.producer.outer_actual_control_owner==="ZeroGapReview","Current outer actual owner assigned correctly");
  need(A.source_roles.outer_actual_controls_and_two_original_decoder==="/root/zero_gap_review","Index current decoder ownership");
  need(text.input_recipe.includes("separately reviewed outer decoder owned by ZeroGapReview"),"Recipe current decoder ownership");
  need(C.separate_host_originals.outer_decoder_ownership==="CurrentGaps"&&input.ownership_label_qualification.runtime_defect===false,"Isolated historical ownership label explicitly qualified");
  need(C.producer.selected_outer_successor.native_interface_unchanged===true,"Corrected outer lookup did not alter native interface");
  for(const[k,p]of Object.entries({controller:"outer_controller",spec:"outer_spec",workflow:"outer_workflow",inactive:"outer_inactive"}))
    eq(pin(C.producer.selected_outer_successor.selected[k]),pin(input.artifacts[p].record),"Exact corrected outer successor "+k);
  for(const[k,x]of Object.entries(input.operations))need(x===0,"Independent forbidden operation remains zero: "+k);
  return {
    schema:"p196-currentgaps-critical67-independent-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NO_RUNTIME_CORRECTION",
    check_count:checks.length,checks,
    selected_author_index:input.artifacts.author_index.record,
    selected_native_verifier:input.artifacts.native_verifier.record,
    selected_NULL_template:input.artifacts.NULL_template.record,
    construction_inverse:input.artifacts.construction_inverse.record,
    ownership_amendment:input.artifacts.ownership_amendment.record,
    full_inverse_counts:{unique_files:4,construction_stages:30,ownership_stages:2,combined_stages:32,positions:32},
    scope:{modules:3,endpoints:6,arguments:27,arities:[6,6,5,5,0,5],stages:9,native_originals:67,separate_originals:2,parent_context:[1,2],initial_context:[1,8],final_context:[4,11]},
    author741_result_reused_without_invocation:input.artifacts.author_checks.record,
    ownership_label_qualification:input.ownership_label_qualification,
    actual_entry_syntax_parsed_only:true,
    operations:input.operations,
    authorship:input.review_scope.reviewer_authorship,
    qualification:"Complete source reading, exact source-data joins and reversible construction only. No actual or synthetic output verifier/decoder was invoked; no mathematical, native or archive acceptance is conferred."
  };
}
