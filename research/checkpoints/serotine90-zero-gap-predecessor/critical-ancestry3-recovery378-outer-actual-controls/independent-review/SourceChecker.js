function verifyCriticalRecovery378OuterActualSourceIndependent(input,U){
 const checks=[];
 const ok=(v,label)=>{if(!v)throw Error("Recovery378 outer source: "+label);checks.push({label,pass:true});};
 const canon=v=>Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);
 const same=(a,b,label)=>ok(canon(a)===canon(b),label);
 function norm(r){if(!r||typeof r!=="object")throw Error("Missing identity");const ss=["bytes","size"].filter(k=>Object.hasOwn(r,k)).map(k=>r[k]),gg=["computed_git_blob","git_blob"].filter(k=>Object.hasOwn(r,k)).map(k=>r[k]);if(!ss.length||!gg.length||!ss.every(x=>Number.isSafeInteger(x)&&x>=0&&x===ss[0])||!gg.every(x=>x===gg[0]&&/^[0-9a-f]{40}$/.test(x))||!/^[0-9a-f]{64}$/.test(r.sha256))throw Error("Ambiguous identity");return{bytes:ss[0],computed_git_blob:gg[0],sha256:r.sha256};}
 function whole(w,label,pin){ok(w&&typeof w.body==="string",label+" whole body");const id=U.rawIdentity(U.utf8Encode(w.body,33554432));U.assertIdentity(id,norm(w.record),label);ok(!pin||id.computed_git_blob===pin,label+" exact identity");return w.body;}
 const parse=(w,label,pin)=>JSON.parse(whole(w,label,pin));
 const has=(body,s,label)=>ok(body.includes(s),label);
 function once(body,a,b,label){const at=body.indexOf(a);ok(at>=0&&body.indexOf(a,at+a.length)<0,label);return body.slice(0,at)+b+body.slice(at+a.length);}
 ok(input.schema==="p196-critical-recovery378-outer-actual-independent-input-v1","Exact complete source input");
 const A=parse(input.author_input,"Author input","3305db7cc79d69806e9bf85df5b77d473004eeb5");
 const C=parse(input.construction,"Saved construction","6bb9be2b947721fb313cccb648a590d0f65d4af8");
 const IX=parse(input.author_index,"Sole author index","c36e4c9a90f8e331880ea82b903d6b388c657223");
 const contract=parse(input.contract,"Output contract","974a5b1dce886555d5028d3b0c852fda105a25d9");
 const recipe=whole(input.recipe,"Recipe","cff4b363d5f1be11c0ea97f06c55dcfedc6311c7");
 const hostReview=parse(input.host_source_peer,"Sealed host508 review","665518e7ed7e6831539624551879436aa307f17a");
 const hostIndex=parse(input.host_source_peer_index,"Sealed host508 index","112aae353abefa950b042c11c6e8fa06f4c890a1");
 const donor=whole(A.donor_verifier,"Historical outer reader","cf8b6ad263f7a81d6b9e291d178c2c591dd3f9ba");
 const oldTemplate=whole(A.donor_template,"Historical NULL template","ab463e06ee15cc0f3c8127dbc1d4bc53d5f3b899");
 whole(A.native_verifier,"Literal native reader","dcdcfc102917176e3b22eea17efac0a24e820350");
 const nativeTemplate=parse(A.native_template,"Literal native template","bab8c5782820ea039b83d0f27a0df644ca271116");
 whole(A.binding_decoder,"Literal separate decoder","065a09909b05da35a0b5f8e36ac347858bde07e8");
 whole(A.generic_decoder,"Literal generic decoder","f0b23dd08e96aaad9b3dd705396340ac211bfee1");
 whole(A.builder,"Saved uninvoked construction source","aea478cb2e46639224677de56b623637a74cc4f2");
 whole(A.utility,"Original byte utility","1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 whole({body:A.prefix_body,record:A.prefix_record},"Whole authority prefix","2300179e3ce10b419581f2c789a2ac1d00c049d8");
 const expectedPins={
 host_source:"b41fb1d3885b58ea5642a230ca7b8829f599f9bd",host_spec:"a94ba51e8fc3bcdce28e92d2d0fcb9ff0beb36e2",
 host_workflow:"0b01c920f04a6a7a331dcb2f94f5bc560b80531b",inactive_activation:"3599163c1e634247776a6717fc12ae8134dd07b0",
 component_source:"23171a2b62bc9615f18fd5247d7c6cab1a32bf49",component_scope:"2954c40d8094ef00e4cf3baa2aaef87c3f2f3039",
 component_binding_template:"0def1b6c561bbd86a81fb493fc534d6f5deb6f38",foundation_authority:"13e2d761d4eebec5942198e0fe67983e635ff06e",
 prior_failure_authority:"b901a450ee3c69af6663bf69816abe8f1a882f0f",prior_failure_root:"c662b3cccf87f877080ff78a0b4c9fcaa10ee962",
 prior_failure_peer:"4a6b1c8829efc53f38fe5251bb3c200544932b1b",runtime_companion_authority:"88233106440bb30bff9fa38678509b641c10c665"};
 same(Object.keys(A.selected).sort(),Object.keys(expectedPins).sort(),"Exactly twelve fixed roles");
 for(const[k,pin]of Object.entries(expectedPins))whole(A.selected[k],"Selected "+k,pin);
 const H=A.selected.host_source.body,S=JSON.parse(A.selected.host_spec.body),W=A.selected.host_workflow.body,N=A.selected.component_source.body,scope=JSON.parse(A.selected.component_scope.body),inactive=JSON.parse(A.selected.inactive_activation.body);
 const failure=JSON.parse(A.selected.prior_failure_authority.body),failureRoot=JSON.parse(A.selected.prior_failure_root.body),failurePeer=JSON.parse(A.selected.prior_failure_peer.body);
 for(const[role,field]of[["host_source","host"],["host_spec","spec"],["host_workflow","workflow"],["inactive_activation","inactive"]])same(norm(A.selected[role].record),norm(hostReview.selected[field]),"Existing host508 selects "+role);
 ok(JSON.stringify(hostIndex).includes("665518e7ed7e6831539624551879436aa307f17a"),"Prior host authority referenced without rerun");
 ok(C.status==="PASS_SOURCE_ONLY_ACTUAL_UNINVOKED"&&C.check_count===57&&C.checks.length===57,"Saved construction57 retained, not re-executed");
 ok(C.pairs.length===2&&C.tail_changes.length===20,"Two whole pairs and twenty tail changes");
 for(const p of C.pairs){whole(p.before,p.label+" before");whole(p.after,p.label+" after");}
 same(C.pairs[0].before,A.donor_verifier,"Reader whole before is literal donor");
 same(C.pairs[1].before,A.donor_template,"Template whole before is literal donor");
 const R=whole(C.pairs[0].after,"Selected reader","4ec1576c5a5cd2885f1a337934ea539ddd0b77cb");
 const T=JSON.parse(whole(C.pairs[1].after,"Selected template","05df98dcef47ee325938d434d3250458b8ff4e3a"));
 ok(C.source===R&&C.template===C.pairs[1].after.body,"Construction and whole after bytes agree");
 const a=donor.indexOf("const same=(a,b,m)=>"),b=donor.indexOf("\n\nconst SELECTED_BOUND="),c=donor.indexOf("const runtimeAuthority=authored("),d=donor.indexOf("\n\nconst e=I.execution;");
 ok(a>0&&b>a&&c>b&&d>c,"Exact helper/authority/current-tail boundaries");
 const helper=donor.slice(a,b),retained=donor.slice(c,d),oldTail=donor.slice(d);
 ok(C.retained_provenance_block.body===retained,"Retained376 provenance is byte-identical");
 whole(C.retained_provenance_block,"Whole retained376 block");
 let tail=oldTail;
 for(const[i,x]of C.tail_changes.entries()){ok(typeof x.before==="string"&&typeof x.after==="string"&&x.before!==x.after,"Complete tail pair "+i);tail=once(tail,x.before,x.after,"Unique forward span "+i);}
 const beforeCountFix=tail;
 ok(/\};\n\}\n?$/.test(tail),"Exact final return boundary");
 tail=tail.replace(/\};\n\}\n?$/,"};\nresult.check_count=checks.length;\nreturn result;\n}\n");
 const pins=Object.fromEntries(Object.entries(A.selected).map(([k,v])=>[k,norm(v.record)]));
 const reconstructed='function verifyCriticalAncestry3Recovery378ActualHostBoundary(I,U){\nconst checks=[];const req=(v,m)=>{if(!v)throw Error("Critical ancestry3 recovery378 host: "+m);checks.push(m);};\nreq(I&&I.schema==="p196-critical-ancestry3-recovery378-actual-host-input-v1","Exact recovery378 actual host input schema");\nconst FIXED='+JSON.stringify(pins)+';\n'+helper+'\n'+A.prefix_body+'\n{\nconst p=spec.retained_companion;\n'+retained+'\n}\n'+tail;
 ok(reconstructed===R,"Entire selected source reconstructs exactly without invoking author builder");
 let reverse=beforeCountFix;for(let i=C.tail_changes.length-1;i>=0;i--){const x=C.tail_changes[i];reverse=once(reverse,x.after,x.before,"Unique reverse span "+i);}
 ok(reverse===oldTail,"Twenty spans reverse to exact entire old tail");
 same(JSON.parse(/const FIXED=(\{[^\n]+\});/.exec(R)[1]),pins,"Twelve embedded pins match whole sources");
 ok(R.includes("\n{\nconst p=spec.retained_companion;\n"+retained+"\n}\n"),"Historical companion alias is block-scoped");
 has(R,"const p=spec.parent,producer=spec.producer,rp=spec.retained_companion;","Physical current parent remains outside historical block");
 Function(R+";return verifyCriticalAncestry3Recovery378ActualHostBoundary;");
 ok(true,"Reader syntax parsed without invocation");
 ok(!R.includes("tools.")&&!/\bfetch\s*\(/.test(R)&&!R.includes("child_process"),"No provider/native execution interface in reader");
 same(Object.keys(T.fixed).sort(),Object.keys(expectedPins).sort(),"Template exact twelve fixed roles");
 for(const[k,pin]of Object.entries(expectedPins)){whole(T.fixed[k],"Template "+k,pin);ok(T.fixed[k].body===A.selected[k].body,"Template complete selected body "+k);}
 for(const k of["host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority"])same(T[k],T.fixed[k],"Template alias identical "+k);
 const external=["execution","runner_temp","os_defpath","terminal_jobs","original_log","activation","activation_delta","root_source_review","fresh_clearance","native_decoder","binding_decoder","artifacts_metadata_original","original_log_acquisition_requests","current_output_archive_body_requests","current_output_archive_bodies_held"];
 same(T.qualification.current_fields,external,"Exactly fifteen mandatory current slots");
 for(const k of external)ok(T[k]===null,"Current external NULL: "+k);
 same(norm(T.source_verifier),norm(C.pairs[0].after.record),"Template exact reader identity");
 ok(T.schema==="p196-critical-ancestry3-recovery378-actual-host-input-v1"&&T.source_entry==="verifyCriticalAncestry3Recovery378ActualHostBoundary(input,U)","Current template schema and entry");
 same(T.qualification.physical_current_carrier,S.parent.artifact,"Template physical current378");
 same(T.qualification.closed_retained_companion,S.retained_companion.artifact,"Template virtual retained376");
 for(const k of["actual_verifier_invocations","decoder_invocations","synthetic_fixtures","provider_requests","native_actions"])ok(T.qualification[k]===0,"Template source-only count "+k);
 for(const k of["current_execution_observed","parent_archive_payloads_held"])ok(T.qualification[k]===false,"Template unobserved authority "+k);

 const prior={attempts:1,wall_seconds:154,cpu_seconds:141};
 for(const[v,label]of[[scope.prior_native_costs,"scope"],[S.native_prior_debits,"host"],[scope.retry_history.charged_prior_native_costs,"history"],[failure.charged_prior_native_costs,"authority"],[T.qualification.charged_prior,"template"]])same(v,prior,"Same conservative prior "+label);
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"Original1200/1200 group");
 same(failure.measured_cost_lexemes,{wall_seconds:"153.95206555099998",measured_child_cpu_seconds:"140.23218999999997"},"Exact original measured lexemes");
 same(failure.remaining_native_budget,{wall_seconds:1046,cpu_seconds:1059},"Exact remaining finite budget");
 ok(failure.charged_cost_derivation.charged_integers_are_measurements===false&&T.qualification.charged_integers_are_measurements===false,"Ceilings are not measurements");
 same(scope.targets.map(r=>r.prior_native_attempts),[1,0,0],"Logical target attempt history1/0/0");
 same(S.native_limits,scope.limits,"Literal native limits");
 same(S.runtime,scope.runtime,"Literal R95 runtime");
 same(S.foundation.context,scope.foundation_context,"Only the exact Foundation pair");
 ok(Object.keys(scope.foundation_context).length===2&&scope.counts.retained_parent_objects===1&&scope.counts.initial_context_files===8&&scope.counts.final_context_objects===4&&scope.counts.final_context_files===11,"Strict one Foundation to1/8 then4/11");
 same(Object.fromEntries(["fresh_modules","new_full_endpoints","explicit_arguments","native_stages"].map(k=>[k,scope.counts[k]])),{fresh_modules:3,new_full_endpoints:6,explicit_arguments:27,native_stages:9},"Same3/6/27/9 scope");
 ok(S.source_files.length===23&&S.source_preflight_count===26,"Exact23 supplied plus three host roles");
 ok(S.parent.artifact.id===17982840804&&S.parent.artifact.bytes===1221232920&&S.parent.payload_files===106&&S.parent.regular_files===107,"Exact current378 primary107 files");
 ok(S.retained_companion.artifact.id===17981385223&&S.retained_companion.artifact.id!==S.parent.artifact.id&&S.retained_companion.regular_files===3,"Distinct virtual376 three-file companion");
 ok(S.paths.archive==="original/current378-primary.zip"&&S.current_parent_producer.whole_companion_member==="original/current-runtime-companion.zip","Physical and virtual paths distinct");
 same(failure.native_original_records,S.current_parent_producer.native_original_records,"All13 genuine old native pins");
 same(failure.separate_original_records,S.current_parent_producer.separate_original_records,"Both genuine old separate pins");
 ok(Object.keys(failure.native_original_records).length===13&&Object.keys(failure.separate_original_records).length===2,"Historical13+2 is separate from current67+2");
 for(const[name,w]of Object.entries(failure.originals)){const raw=whole(w,"Past original "+name);U.parseLosslessJSON(raw);ok(true,"Past original lossless JSON "+name);}
 same(failureRoot.execution,failure.execution,"Whole Root prior execution");
 same(failurePeer.execution,failure.execution,"Whole peer prior execution");
 ok(failureRoot.fresh_objects===0&&failureRoot.fresh_endpoints===0&&failurePeer.mathematical_admission===false,"Historical failure grants no acceptance");
 const cfg=S.host_binding_export;
 same(cfg.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Exact two binding/copy member roles");
 ok(cfg.schema==="p196-critical-ancestry3-host-original-binding-copy-export-v1"&&cfg.prefix==="ANCESTRY3_HOST_BINDING"&&cfg.first_transfer_id===9100000000,"Exact separate schema/prefix/transfer base");
 same([cfg.maximum_files,cfg.per_file_bytes,cfg.total_original_bytes,cfg.console_bytes,cfg.chunk_raw_bytes,cfg.chunk_base64_bytes,cfg.wall_seconds],[2,1048576,2097152,4194304,12288,16384,20],"All finite separate-export caps");
 ok(cfg.native_raw_members_added===0&&cfg.missing_originals_synthesized===0&&cfg.original_bytes_rewritten===0,"Separate export cannot add native or invented originals");
 const expectedNative=[...scope.output_contract.extra_native_members];
 for(const phase of["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const x of["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+x);}
 for(const stage of scope.output_contract.native_stage_prefixes){for(const x of["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+stage+"/"+x);for(const d of["stage-inputs","stage-results"])expectedNative.push(d+"/"+stage+".json");}
 ok(expectedNative.length===67&&new Set(expectedNative).size===67,"Exact67 success originals derived from literal producer contract");
 same(scope.output_contract.native_stage_prefixes,Array.from({length:9},(_,i)=>String(i+1).padStart(2,"0")+"-"+["compile","replay","audit"][i%3]),"Nine serial compile/replay/audit stages");
 ok(scope.output_contract.partial_failure_preserves_completed_prefix===true&&scope.output_contract.partial_batch_success===false,"Failed prefix is diagnostic only");
 const copyStart=H.indexOf('        copy = {"schema":'),copyEnd=H.indexOf("        raw = h.json_bytes(copy)",copyStart);
 ok(copyStart>=0&&copyEnd>copyStart,"Whole actual copy constructor located");
 const copyBlock=H.slice(copyStart,copyEnd);
 const producerKeys=[...copyBlock.matchAll(/"([^"]+)"\s*:/g)].map(m=>m[1]).concat(["source_commit","base_commit","run_id","job_id","attempt"]).sort();
 const readerKeys=JSON.parse(/const keys=(\[[^\n]+\]);/.exec(R)[1]).sort();
 same(readerKeys,producerKeys,"Exact producer-written copy-key bijection");
 const copyJoins=[
 ["current_recovery_authority_record",'self.spec["parent"]["root_recovery_authority_record"]','norm(I.fixed.prior_failure_authority.record)'],
 ["current_primary_binding_record","self.current_primary_binding_record","norm(p.primary_binding_record)"],
 ["retained_companion_record","self.retained_companion_record","norm(spec.current_parent_producer.whole_companion_record)"],
 ["retained_companion_virtual","True","r.retained_companion_virtual===true"],
 ["current_native_prior_attempts","1","r.current_native_prior_attempts===1"],
 ["companion_manifest_record","self.manifest_record","norm(spec.retained_companion.manifest_record)"],
 ["original_producer_primary_binding_record","self.primary_binding_record","norm(spec.retained_companion.primary_binding_record)"]];
 for(const[field,writer,reader]of copyJoins){has(copyBlock,'"'+field+'":'+writer,"Copy writer role "+field);has(R,reader,"Copy reader role "+field);}
 has(R,'foundation_copy_receipt_record:b.foundation_copy_receipt_record,current_native_prior_attempts:1}',"Current binding exact prior1");
 has(H,'current_native_prior_attempts=1)',"Producer current binding same prior1");
 has(R,'same(b,expected,"Whole current component binding has only literal producer substitutions")',"Whole current-binding equality");
 const titleMatch=/const titles=(\{[^\n]+\});/.exec(R);ok(!!titleMatch,"Literal workflow role map");
 const titles=Function("return ("+titleMatch[1]+");")();
 for(const[role,title]of Object.entries(titles))has(W,"- name: "+title,"Exact actual step title "+role);
 for(const m of["ANCESTRY3_RECOVERY378_SOURCE","ANCESTRY3_RECOVERY378_CUSTODY","ANCESTRY3_RECOVERY378_HOST_FAILURE"]){has(H,'print("'+m+' ',"Producer marker "+m);has(R,'marker("'+m+'")',"Reader marker "+m);}
 has(W,"name: critical-ancestry3-recovery378-"+"$"+"{{ github.run_id }}-"+"$"+"{{ github.run_attempt }}","Literal output artifact name");
 const requirements=[
 ['primary.name==="critical-ancestry3-recovery378-"+e.run_id+"-"+e.attempt',"Exact current artifact name"],
 ["primary.id!==p.artifact.id&&primary.id!==spec.retained_companion.artifact.id&&primary.id!==spec.retained_companion.primary_artifact.id","No historical artifact relabelling"],
 ["artifacts.total_count<=1","Primary-only output descriptor"],
 ["delta.length===2","Exactly two activation paths"],
 ["same(I.activation_delta.parents,[e.base_commit]","One clean-base parent"],
 ['state:"ROOT_BOUND_FAILED378_PRIMARY_FOR_ANCESTRY3_RETRY"',"Exact activation state"],
 ["activeRow.before===null","Reviewed active workflow added"],
 ["activationRow.before.sha===norm(I.inactive_activation.record).computed_git_blob","Exact inactive activation before identity"],
 ['v[U.NUMBER_TAG]==="decimal-or-exponent"&&v.source===token',"Original decimal source lexemes"],
 ["return U.parseLosslessJSON(p.body).value","Lossless raw original JSON"],
 ["const value=JSON.parse(p.body)","Authenticated authored wrappers preserve reserved tags"],
 ["sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])","Byte alias conflict rejection"],
 ['hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])',"Git alias conflict rejection"],
 ["native.files.length<=67","Bounded native file count"],
 ["new Set(native.files.map(f=>f.member)).size===native.files.length","Native unique index"],
 ["native.raw_bytes<=25165824","Native total byte cap"],
 ["raw.length<=8388608","Native per-file cap"],
 ["begin.chunk_bytes===32768","Native exact chunk size"],
 ["same(begin,complete","Whole BEGIN/COMPLETE header equality"],
 ["U.assertIdentity(norm(begin.record),norm(file.record)","Recovered native bytes join original LOG identity"],
 ["bindings.frame_count<=180","Separate frame cap"],
 ["U.equalBytes(reconstructed,bytes)","Separate bytes join canonical console chunks"],
 ["same(bindings.reports,actualReports","Separate saved report joins whole LOG"],
 ["r.native_raw_members_added===0","Strict genuine report field"],
 ["r.missing_originals.every","Missing files explicit"],
 ["same(Object.keys(r.files).sort(),bindings.files.map(f=>f.member).sort()","Report/file membership bijection"],
 ["r.raw_frame_console_bytes===bindingFrames.filter","Pre-EXPORT byte accounting"],
 ["haveBoth&&empty(bindings.incomplete)&&empty(r.missing_originals)&&empty(r.export_errors)","Both originals required for complete export"],
 ['whole_current_carrier_custody:I.runner_temp+"/"+spec.paths.output_directory+"/"+spec.paths.archive',"Physical new378 native carrier path"],
 ["currentCarrier.bytes===p.artifact.bytes&&currentCarrier.sha256===p.artifact.sha256","Physical current artifact bytes checked"],
 ["same(attempt.prior_native_history,scope.retry_history","Attempt full prior failure history"],
 ["same(acceptance.prior_native_history,scope.retry_history","Acceptance full prior failure history"],
 ["same(attempt.prior_native_costs,scope.prior_native_costs","Attempt charged154/141"],
 ["same(acceptance.prior_native_costs,scope.prior_native_costs","Acceptance charged154/141"],
 ["attempt.completed_prefix_requires_separate_root_and_peer_admission===true","Failed prefix requires separate review"],
 ['const fullHostCandidate=e.terminal_outcome==="SUCCESS"',"Candidate depends on genuine terminal outcome"],
 ["source!==null&&hostFailure===null&&completeCustody&&primary!==null","Success requires complete source/custody/output"],
 ["c.whole_current378_verified===true&&c.exact_runtime_archive_verified===true","Success complete current378/runtime"],
 ["nativeReady&&completeNative67&&parentNative!==null&&acceptance!==null&&attempt!==null&&attemptMarker!==null","Success requires all native67 originals"],
 ["same(attempt.accepted_fresh_modules,acceptance.fresh_modules","Same attempt/acceptance module map"],
 ["same(attempt.completed_stage_records,acceptance.current_stage_records","Same attempt/acceptance stage map"],
 ["final_context_objects===4&&acceptance.final_context_files===11","Final exact4/11 context"],
 ["compilerStart.environment.TMPDIR===I.runner_temp","Actual compiler TMPDIR joins external"],
 ['compilerStart.environment.PATH===materialization.runtime_root+"/runtime/toolchain/bin:"+I.os_defpath',"Actual compiler PATH joins exact runtime"],
 ["mathematical_admission:false,current_project_object_admission:false","Outer grants no proof/object admission"],
 ['native_full_originals_require_separate_verifier:"dcdcfc102917176e3b22eea17efac0a24e820350"',"Exact independent native gate"],
 ["canonical_replay_key:null,canonical_ledger_entries_added:0,trace_synthesized:false","No synthetic ledger/key/trace"],
 ["current_output_archive_bodies_held:false","No current archive possession claim"],
 ['artifact_only_records:["artifact-bindings.json","receipts/host-result.json","complete archive and binary object payloads"]',"Unavailable output originals remain artifact-only"]
 ];
 for(const[s,label]of requirements)has(R,s,label);

 const bridgeAt=R.indexOf("const bridge=nativeReady?{"),bridgeEnd=R.indexOf("}:null;",bridgeAt);
 ok(bridgeAt>0&&bridgeEnd>bridgeAt,"Conditional native bridge boundaries");
 const bridge=R.slice(bridgeAt,bridgeEnd);
 const bridgeKeys=[...bridge.matchAll(/(?:^|[,{\n])\s*([a-z][a-z0-9_]+)\s*:/g)].map(m=>m[1]).filter(k=>k!=="record"&&k!=="body").sort();
 same(bridgeKeys,Object.keys(nativeTemplate.external_expected).sort(),"Bridge exact22 native external fields");
 for(const[k,v]of Object.entries(nativeTemplate.external_expected))ok(v===null,"Native external remains NULL: "+k);
 has(bridge,"host_actual_output_review:null","Future saved outer review not invented");
 has(bridge,"current_carrier_expected:currentCarrier","Native bridge uses physical current carrier");
 has(bridge,"component_binding_original:{record:currentBinding.record,body:currentBinding.body}","Whole genuine binding forwarded");
 has(bridge,"foundation_copy_original:{record:copyOriginal.record,body:copyOriginal.body}","Whole genuine copy forwarded");
 has(bridge,"raw_file_records:Object.fromEntries","Only actual original-file identity map forwarded");
 const rs=R.indexOf("const result = {"),fc=R.lastIndexOf("result.check_count=checks.length;"),ret=R.lastIndexOf("return result;");
 ok(rs>0&&fc>rs&&ret>fc,"Check count assigned after all returned identity normalizations");
 ok(!R.slice(fc+"result.check_count=checks.length;".length,ret).includes("norm("),"No new normalization check after final count");
 const oldT=JSON.parse(oldTemplate);
 const changedTemplateKeys=["schema","status","fixed","host_source","host_spec","host_workflow","inactive_activation","runtime_companion_authority","source_verifier","source_entry","qualification"];
 same(Object.keys(T).sort(),Object.keys(oldT).sort(),"Template top-level schema has no unlisted new slots");
 for(const k of Object.keys(T))if(!changedTemplateKeys.includes(k))same(T[k],oldT[k],"Unchanged template field "+k);
 same(T.qualification.native_scope,{modules:3,endpoints:6,arguments:27,stages:9,success_native_originals:67,separate_host_originals:2},"Template exact mathematical/current-output scope");
 same(norm(T.qualification.native_verifier),norm(A.native_verifier.record),"Template exact native reader");
 same(norm(T.qualification.native_template),norm(A.native_template.record),"Template exact native NULL template");
 same(norm(T.qualification.binding_decoder),norm(A.binding_decoder.record),"Template unchanged separate decoder");
 same(norm(T.qualification.generic_decoder),norm(A.generic_decoder.record),"Template unchanged generic decoder");
 ok(T.qualification.fixed_full_statement_audit_interfaces_unchanged===true&&T.qualification.selected_repaired_sources_unattempted===true,"No public interface or selected-source execution claim");
 ok(T.qualification.closed_retained_companion_virtual_only===true,"Template closed companion remains virtual");
 ok(contract.actual_invocations===0&&contract.decoder_invocations===0&&contract.native_invocations===0&&contract.mathematical_admission===false,"Contract source-only");
 same(norm(contract.reader),norm(C.pairs[0].after.record),"Contract exact reader");
 same(norm(contract.template),norm(C.pairs[1].after.record),"Contract exact NULL template");
 same(contract.charged_prior,prior,"Contract exact conservative prior");
 same(contract.group_caps,scope.native_group_caps,"Contract original group caps");
 ok(contract.success_scope.native_originals===67&&contract.success_scope.separate_originals===2,"Contract67+2 original boundary");
 same(norm(contract.native_reader),norm(A.native_verifier.record),"Contract exact native reader pin");
 same(norm(contract.native_template),norm(A.native_template.record),"Contract exact native template pin");
 for(const id of["4ec1576c5a5cd2885f1a337934ea539ddd0b77cb","dcdcfc102917176e3b22eea17efac0a24e820350","065a09909b05da35a0b5f8e36ac347858bde07e8","f0b23dd08e96aaad9b3dd705396340ac211bfee1"])has(recipe,id,"Recipe exact selected control "+id);
 ok(IX.publication.files.length===9&&IX.publication.count_including_index===10,"Nine author records plus sole Index");
 const known=[A.builder,{record:A.prefix_record,body:A.prefix_body},input.author_input,input.construction,C.pairs[0].after,C.pairs[1].after,input.contract,input.recipe];
 for(const w of known){const rows=IX.publication.files.filter(x=>norm(x.record).computed_git_blob===norm(w.record).computed_git_blob);ok(rows.length===1,"Unique author publication "+norm(w.record).computed_git_blob);same(norm(rows[0].record),norm(w.record),"Complete publication identity "+norm(w.record).computed_git_blob);}
 same(norm(IX.reader),norm(contract.reader),"Index/contract reader pin");
 same(norm(IX.template),norm(contract.template),"Index/contract template pin");
 ok(C.actual_verifier_invocations===0&&C.decoder_invocations===0&&C.native_invocations===0&&C.provider_requests===0,"Saved construction performs no actual actions");
 for(const[k,v]of Object.entries(input.operation_policy))ok(v===0,"Independent source-only operation count "+k);
 return{schema:"p196-critical-recovery378-outer-actual-independent-checks-v1",status:"PASS_SOURCE_ONLY_CURRENT_OUTPUT_UNOBSERVED",checks,check_count:checks.length,selected_reader:norm(C.pairs[0].after.record),selected_template:norm(C.pairs[1].after.record),complete_pairs:2,forward_tail_spans:20,reverse_tail_spans:20,mandatory_outer_current_slots:15,native_bridge_slots:22,expected_native_originals:67,separate_binding_copy_originals:2,charged_prior:prior,current_execution:null,actual_reader_invocations:0,decoder_invocations:0,native_invocations:0,synthetic_fixtures:0,provider_requests:0,builder_invocations:0,older_source_gate_invocations:0,mathematical_admission:false,source_correction_required:false};
}
