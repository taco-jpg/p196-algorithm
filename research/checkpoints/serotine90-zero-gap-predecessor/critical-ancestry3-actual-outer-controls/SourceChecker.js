function checkCriticalAncestry3ActualOuterSource(I,U){
 const checks=[];const need=(v,m)=>{if(!v)throw Error("Ancestry outer source: "+m);checks.push(m);};
 const same=(a,b,m)=>need(U.equalLosslessValues(a,b),m);
 const id=body=>U.rawIdentity(U.utf8Encode(body,33554432));
 const whole=(p,label)=>{need(p&&typeof p.body==="string",label+" complete body");U.assertIdentity(id(p.body),p.record,label);checks.push(label+" full UTF8 identity");return p.body;};
 const has=(s,t,label)=>need(s.includes(t),label);
 const once=(s,oldText,newText,label)=>{const n=s.indexOf(oldText);need(n>=0&&s.indexOf(oldText,n+oldText.length)<0,label+" exact one span");return s.slice(0,n)+newText+s.slice(n+oldText.length);};
 need(I.schema==="p196-critical-ancestry3-actual-outer-complete-source-input-v1"&&I.status==="SOURCE_ONLY_NO_CURRENT_EXECUTION_OR_FIXTURE","Source-only complete input schema");
 whole(I.utility,"Byte utility");
 need(I.utility.record.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa","Literal lossless utility");
 const inv=JSON.parse(whole(I.construction_inverse,"Whole positioned construction inverse"));
 need(inv.schema==="p196-critical-ancestry3-actual-outer-complete-inverse-v1"&&inv.counts.pairs===6&&inv.counts.stages===19&&inv.counts.positions===19,"Exact six source pairs and19 positioned stages");
 for(const [sha,p]of Object.entries(inv.pool)){whole(p,"Inverse pool "+sha);need(p.record.computed_git_blob===sha,"Inverse pool key identity "+sha);}
 for(const [sha,p]of Object.entries(I.pool)){whole(p,"Context pool "+sha);need(p.record.computed_git_blob===sha,"Context pool key identity "+sha);}
 const get=row=>{need(row&&row.record&&typeof row.body_ref==="string","Complete source reference");const p=inv.pool[row.body_ref]||I.pool[row.body_ref];need(!!p,"Referenced complete source body");U.assertIdentity(p.record,row.record,"source reference");return p.body;};
 need(new Set(inv.pairs.map(p=>p.role)).size===6,"Exact distinct source pair roles");
 let stages=0,positions=0;
 for(const pair of inv.pairs){
  let current=get(pair.before);const original=current;
  for(const stage of pair.stages){
   need(current===get(stage.before),pair.role+" stage starts at full previous body");
   let result=current;
   for(const e of stage.edits){
    need(Number.isSafeInteger(e.offset_utf16)&&e.offset_utf16>=0&&typeof e.removed==="string"&&typeof e.inserted==="string",pair.role+" positioned edit shape");
    need(result.slice(e.offset_utf16,e.offset_utf16+e.removed.length)===e.removed,pair.role+" removed bytes exact");
    result=result.slice(0,e.offset_utf16)+e.inserted+result.slice(e.offset_utf16+e.removed.length);positions++;
   }
   need(result===get(stage.after),pair.role+" whole forward reconstruction");current=result;stages++;
  }
  need(current===get(pair.after),pair.role+" selected complete output");
  for(const stage of [...pair.stages].reverse()){
   for(const e of [...stage.edits].reverse()){
    need(current.slice(e.offset_utf16,e.offset_utf16+e.inserted.length)===e.inserted,pair.role+" inserted bytes exact");
    current=current.slice(0,e.offset_utf16)+e.removed+current.slice(e.offset_utf16+e.inserted.length);
   }
   need(current===get(stage.before),pair.role+" whole reverse reconstruction");
  }
  need(current===original,pair.role+" original complete input recovered");
 }
 same({stages,positions},{stages:19,positions:19},"All positioned inverse stages traversed once each direction");
 const S=Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,get(v)]));
 const C=Object.fromEntries(Object.entries(I.context).map(([k,v])=>[k,get(v)]));
 need(Object.keys(S).length===6&&Object.keys(C).length===22,"Complete selected six and22 context bodies");
 const V=S.actual_host_verifier,D=S.separate_decoder,T=JSON.parse(S.input_template),DT=JSON.parse(S.decoder_template),contract=JSON.parse(S.output_contract),recipe=JSON.parse(S.review_recipe);
 const H=C.bound_host_source,P=JSON.parse(C.bound_host_spec),B=JSON.parse(C.bound_inactive_activation),A=JSON.parse(C.bound_runtime_companion_authority),scope=JSON.parse(C.component_scope),nt=JSON.parse(C.native_template);
 const oldP=JSON.parse(C.host_spec),oldB=JSON.parse(C.inactive_activation);
 new Function(V+";return verifyCriticalAncestry3ActualHostBoundary;");
 new Function(D+";return decodeCriticalAncestry3BindingCopyOriginals;");
 checks.push("Both new functions parse without invoking their entry points");
 need(!/\b(?:eval|fetch|require|import)\s*\(/.test(V),"Actual outer reader has no I/O or dynamic invocation");
 need(!V.includes("decodeOriginal18NativeRaw(")&&!V.includes("decodeCriticalAncestry3BindingCopyOriginals(")&&!V.includes("verifyCriticalAncestry3Actual("),"Outer reader invokes neither decoder nor native verifier");
 const LITERAL_HELPERS="const same=(a,b,m)=>req(U.equalLosslessValues(a,b),m);\nfunction norm(r){\n req(r&&typeof r===\"object\",\"Complete byte record\");\n const sizes=[\"bytes\",\"size\"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);\n const hashes=[\"computed_git_blob\",\"git_blob\"].filter(k=>Object.prototype.hasOwnProperty.call(r,k)).map(k=>r[k]);\n req(sizes.length>0&&sizes.every(x=>Number.isSafeInteger(x)&&x>=0&&x===sizes[0])&&hashes.length>0&&hashes.every(x=>/^[0-9a-f]{40}$/.test(x)&&x===hashes[0])&&/^[0-9a-f]{64}$/.test(r.sha256),\"Unambiguous full byte identity\");\n return{bytes:sizes[0],computed_git_blob:hashes[0],sha256:r.sha256};\n}\nfunction text(p,label){\n req(p&&typeof p.body===\"string\",label+\" complete text\");\n const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);\n checks.push(label+\" exact whole bytes\");return U.parseLosslessJSON(p.body).value;\n}\nfunction code(p,pin,label){\n req(p&&typeof p.body===\"string\",label+\" complete source\");\n const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);\n req(id.computed_git_blob===pin,label+\" exact selected identity\");return p.body;\n}\n\nfunction authored(p,label){\n req(p&&typeof p.body===\"string\",label+\" complete authored text\");\n const id=U.rawIdentity(U.utf8Encode(p.body,33554432));U.assertIdentity(id,norm(p.record),label);\n const value=JSON.parse(p.body);req(value&&typeof value===\"object\"&&!Array.isArray(value),label+\" retained authored object\");return value;\n}\nfunction replaceOnce(body,oldValue,newValue,label){\n const at=body.indexOf(oldValue);req(at>=0&&body.indexOf(oldValue,at+oldValue.length)<0,label+\" exact single source span\");\n return body.slice(0,at)+newValue+body.slice(at+oldValue.length);\n}\n";
 need(V.includes(LITERAL_HELPERS),"Whole retained byte/lossless helper block remains literal");


 const boundPins={host_source:"6c1a5e4e3e27b37e6afd9c981267adbc866980be",host_spec:"acfd6a9f62dc65e6a29bded72f945ec82d1992a3",host_workflow:"5958f4028e35c1040731592155cba341d24f36dc",inactive_activation:"67f247804f464ea96c08122f2c529f927df1c5d5",runtime_companion_authority:"88233106440bb30bff9fa38678509b641c10c665"};
 for(const [role,sha]of Object.entries(boundPins)){
  need(I.context["bound_"+role].record.computed_git_blob===sha,"Fixed genuine parent source "+role);
  need(T[role].body===C["bound_"+role],"Template includes complete selected parent role "+role);
  same(T[role].record,I.context["bound_"+role].record,"Template selected whole pin "+role);
  has(V,sha,"Reader explicitly pins bound "+role);
 }
 need(P.state==="ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3","Selected parent metadata is bound while current execution stays inactive");
 same(Object.keys(P).sort(),Object.keys(oldP).sort(),"No extra selected host spec fields");
 for(const k of Object.keys(P))if(!["state","parent"].includes(k))same(P[k],oldP[k],"Literal source spec field "+k);
 same(H,once(C.host_source,'SPEC_GIT = "'+I.context.host_spec.record.computed_git_blob+'"','SPEC_GIT = "'+I.context.bound_host_spec.record.computed_git_blob+'"',"Bound host one-pin substitution"),"Reviewed host runtime logic unchanged");
 let wf=once(C.host_workflow,I.context.host_source.record.computed_git_blob,I.context.bound_host_source.record.computed_git_blob,"Workflow host pin");
 wf=once(wf,I.context.host_spec.record.computed_git_blob,I.context.bound_host_spec.record.computed_git_blob,"Workflow spec pin");
 need(wf===C.bound_host_workflow,"Only two workflow binding pins changed");
 same(B,{...oldB,controller_git_blob:I.context.bound_host_source.record.computed_git_blob,spec_git_blob:I.context.bound_host_spec.record.computed_git_blob,workflow_git_blob:I.context.bound_host_workflow.record.computed_git_blob,parent_artifact_id:P.parent.artifact.id},"Inactive current activation exact documented parent transition");
 for(const k of ["base_commit","root_host_review","fresh_carrier_clearance"])need(B[k]===null,"Current inactive field remains NULL "+k);
 need(P.parent.artifact.id===17981385223&&P.parent.primary_artifact.id===17980569407&&P.parent.artifact.id!==P.parent.primary_artifact.id,"Exact genuine376 runtime companion distinguished from primary");
 need(P.parent.project_objects_to_install===1&&P.parent.native_admission_required===false&&P.parent.regular_files===3,"Past runtime authority permits exactly one existing Foundation copy");
 need(A.native_admission_claimed===false&&A.project_objects_to_install===1&&A.primary_upload_success===true&&A.companion_upload_success===true,"Genuine runtime custody authority is not proof admission");
 same(A.companion_artifact,{...P.parent.artifact,name:P.parent.artifact_name},"Authority and descriptor companion identity");
 same(A.primary_artifact,P.parent.primary_artifact,"Authority and descriptor primary identity");
 same(A.producer_source,Object.fromEntries(["host","spec","workflow","selector"].map(k=>[k,P.producer[k]])),"Authority exact producer source closure");
 same(Object.keys(A.originals).sort(),["artifacts","primary_custody_marker","selector_marker","terminal_jobs"],"Four genuine complete parent observations");
 for(const [k,p]of Object.entries(A.originals))whole(p,"Retained parent original "+k);


 need(P.source_files.length===18&&Object.keys(P.producer.source_records).length===21,"Reviewed18 supplied sources and21 parent source paths");
 has(H,'require(len(records) == 22',"Literal source gate22 including current authority");
 has(V,"s.selected_files===22","Actual reader source-gate count matches producer22");
 has(H,'member = "source/"+relative',"Parent producer path-preserving source reader retained");
 has(H,'relative.replace("/","__")',"Distinct current source writer unchanged");
 same(T.qualification.current_fields,I.selected_external_nulls,"Exact template current external field list");
 need(I.selected_external_nulls.length===15&&new Set(I.selected_external_nulls).size===15,"Fifteen distinct current original inputs");
 for(const k of I.selected_external_nulls)need(T[k]===null,"No invented current authority "+k);
 for(const k of Object.keys(P.future))need(P.future[k]===null,"Frozen host current future field NULL "+k);
 need(DT.original_log===null&&DT.expected.source_commit===null&&DT.expected.run_id===null&&DT.expected.attempt===null&&DT.expected.log_record===null&&DT.expected.require_both===false,"Diagnostic decoder template is NULL and does not invent success");
 need(T.qualification.parent_runtime_companion_metadata_observed===true&&T.qualification.parent_archive_payloads_held===false&&T.qualification.current_execution_observed===false,"Metadata-only genuine parent and no future observations");
 same(contract.current_external_inputs,I.selected_external_nulls,"Contract NULL-current slots");
 need(contract.parent_runtime.whole_archive_and_member_bodies_held===false&&contract.parent_runtime.native_mathematical_admission_required===false,"Contract preserves unheld carrier and runtime-only authority");
 for(const [k,v]of Object.entries(contract.current_output_authority))need(v===null,"Contract unbound output "+k);
 const scopePins={component_source:"b9b2bc84d84000076dd5ae0182e6e7ce0e767464",component_scope:"e0a1225ace0de40d1951a16058f9a1fc9fba61eb",component_binding_template:"d21657b1df0faacb9db44839eab82a5d9d1cbaa3",foundation_authority:"13e2d761d4eebec5942198e0fe67983e635ff06e",native_verifier:"66bcbd42ae96d944edc79f02e3f726e00729099d",native_template:"777427411ddad6039cc3fd50e9f43d673c9bc80a",generic_decoder:"f0b23dd08e96aaad9b3dd705396340ac211bfee1",native_exporter:"690777b2d99c3ea6284581dbe5f4f1c423d58e91"};
 for(const [role,sha]of Object.entries(scopePins))need(I.context[role].record.computed_git_blob===sha,"Unchanged literal native/helper "+role);
 same(scope.native_group_caps,{wall_seconds:1200,cpu_seconds:1200},"One1200 native group");
 same(scope.prior_native_costs,{attempts:0,wall_seconds:0,cpu_seconds:0},"No inherited unrelated native debit");
 same(contract.native_scope,{modules:3,endpoints:6,explicit_arguments:27,native_stages:9,compiler_observations:2,parent_objects:1,parent_context_files:2,initial_objects:1,initial_context_files:8,final_objects:4,final_context_files:11,accepted_dependency_native_reruns:0,group_caps:scope.native_group_caps,prior_costs:scope.prior_native_costs},"Complete literal ancestry native scope");


 const expectedNative=[...scope.output_contract.extra_native_members];
 for(const phase of ["before-native","after-native"]){const n="compiler-"+phase;expectedNative.push(n+".json");for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);}
 for(const n of scope.output_contract.native_stage_prefixes){for(const tail of ["started.json","process-result.json","stdout.bin","stderr.bin"])expectedNative.push("stages/"+n+"/"+tail);for(const dir of ["stage-inputs","stage-results"])expectedNative.push(dir+"/"+n+".json");}
 need(expectedNative.length===67&&new Set(expectedNative).size===67,"Literal67 native member derivation");
 same(contract.native_export.members,expectedNative.sort(),"Every prospective native original named exactly once");
 need(contract.native_export.count===67&&contract.native_export.raw_chunk_bytes===32768&&contract.native_export.empty_files_preserved===true,"Literal native export protocol preserves empty originals");
 same(contract.separate_export.members,["receipts/current-component-binding.json","receipts/foundation-copy.original.json"],"Exactly two separate whole original roles");
 need(contract.separate_export.members.every(n=>!expectedNative.includes(n)),"Separate bindings never inflate native67");
 same(P.host_binding_export.members,contract.separate_export.members,"Outer producer and reader original paths match");
 for(const [k,v]of Object.entries(P.host_binding_export))same(contract.separate_export[k],v,"Exact producer binding export cap/field "+k);
 for(const [token,label]of [
 ["ANCESTRY3_HOST_BINDING","Exact ancestry exporter marker"],
 ["BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED","Exact producer complete report state"],
 ["native_raw_members_added===0","Strict report uses the genuine zero-native-member field"],
 
 ["BOTH_BINDING_AND_FOUNDATION_COPY_ORIGINALS_COMPLETE","Separate decoder complete status"],
 ["receipts/current-component-binding.json","Literal current binding member"],["receipts/foundation-copy.original.json","Literal current copy member"]
 ]){has(V,token,"Reader "+label);has(D,token,"Decoder "+label);}
 has(D,"9100000000","Exact separate transfer base");
 for(const token of ["raw_original_bytes_read","raw_frame_console_bytes","PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"])has(V,token,"Outer-only original report field "+token);
 need(!D.includes("native31_members_added")&&!V.includes("native31_members_added"),"No stale strict native31 report alias");
 for(const token of ["U.decodeCanonicalBase64","U.rawIdentity","U.utf8Decode","U.parseLosslessJSON","frameBytes<=4194304","frameCount<=180","r.bytes<=1048576","total<=2097152","expected.require_both===true"])has(D,token,"Bounded decoder source retains "+token);
 for(const token of ["f.member","f.transfer_id===exportCfg.first_transfer_id+slot","U.equalBytes(reconstructed,bytes)","same(bindings.reports,actualReports","bindings.raw_bytes===bindings.files.reduce","Math.ceil(bytes.length/exportCfg.chunk_raw_bytes)"])has(V,token,"Original binding/copy equality check "+token);
 for(const token of ["U.parseLosslessJSON(U.utf8Decode(raw)).value","file.begin_line-1","file.complete_line-1","begin.chunk_bytes===32768","expectedNative.includes(file.member)","new Set(native.files.map(f=>f.member))","native.raw_bytes<=25165824","native.summary_checks.every"])has(V,token,"Whole native decoding interface "+token);
 for(const token of ["norm(b.current_carrier_record)","foundation_copy_receipt_record:b.foundation_copy_receipt_record","same(b,expected","spec.workflow.job_key","I.runner_temp+\"/\"+spec.paths.inputs_directory","I.runner_temp+\"/\"+spec.paths.runtime_directory","I.runner_temp+\"/\"+spec.paths.output_directory+\"/\"+spec.paths.archive"])has(V,token,"Literal current binding/path join "+token);


 for(const token of ["runtime_manifest_sha256","runtime_manifest_record","runtime_archive_record","runtime_companion_authority_record","companion_manifest_record","original_producer_primary_binding_record","current_carrier_fully_authenticated","compact_fully_authenticated","project_objects_installed","project_files_installed","other_parent_project_objects_installed","accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits","native_processes_by_reader","historical_archive_endpoint_requests","current_native_prior_attempts","native_acceptance_claimed"]){has(H,'"'+token+'"',"Producer emits copy field "+token);has(V,token,"Reader checks copy field "+token);}
 has(V,"spec.limits.runtime_manifest_bytes","Manifest byte cap uses the real producer limits field");
 need(!V.includes("spec.runtime.manifest_bytes"),"No undefined runtime manifest cap field");
 has(V,'same(r.copied_files,scope.foundation_context',"Complete exact one-pair Foundation byte table");
 has(V,'same(r.foundation_authority,scope.foundation_authority.record',"Original proof authority unchanged");
 for(const member of ["critical-ancestry3-foundation-validation.json","critical-ancestry3-acceptance.json","attempt-result.json"]){has(C.component_source,'"'+member+'"',"Native producer emits "+member);has(V,'"'+member+'"',"Outer bridges "+member);}
 for(const token of ["current_copy_receipt_record","current_carrier_record","parent_context_epoch","parent_object_epoch","initial_context_records","retained_objects","retained_context_files","new_source_audit_files"]){has(C.component_source,'"'+token+'"',"Native validation emits "+token);has(V,"parentNative."+token,"Outer parent validation joins "+token);}
 for(const token of ["fresh_module_count","fresh_full_endpoint_count","fresh_explicit_arguments","fresh_primary_explicit_arguments","fresh_supplemental_explicit_arguments","fresh_full_audit_examples","fresh_source_compilations","fresh_same_object_replays","fresh_full_imported_audits","current_stage_records","retained_parent_objects","retained_parent_context_files","final_context_objects","final_context_files","final_context_records"]){has(C.component_source,'"'+token+'"',"Native acceptance emits "+token);has(V,"acceptance."+token,"Outer candidate scope checks "+token);}
 for(const token of ["partial_object_presence_is_not_acceptance","completed_prefix_requires_separate_root_and_peer_admission","accepted_fresh_modules","completed_stage_records","raw_export_errors","native_group_caps","prior_native_costs"]){has(C.component_source,'"'+token+'"',"Native attempt emits "+token);has(V,"attempt."+token,"Outer attempt checks "+token);}
 const bridgeKeys=Object.keys(nt.external_expected);
 need(bridgeKeys.length===22,"Unchanged native template requires22 external roles");
 const bridge=V.slice(V.indexOf("const bridge=nativeReady?{"),V.indexOf("}:null;",V.indexOf("const bridge=nativeReady?{"))+7);
 for(const k of bridgeKeys)has(bridge,k+":","Outer bridge supplies explicit native external "+k);
 has(bridge,"host_actual_output_review:null","Own future saved review authority is not invented");


 for(const token of ["compilerStart.environment.TMPDIR===I.runner_temp","compilerStart.environment.PATH===materialization.runtime_root","native_verifier_ready:nativeReady","native_input_bridge:bridge","mathematical_admission:false","current_project_object_admission:false","artifact_only_records:","completeCustody","completeBindingExport","completeNative67","attempt.status===successState&&attempt.failure===null","I.current_output_archive_body_requests===0&&I.current_output_archive_bodies_held===false"])has(V,token,"Explicit final boundary "+token);
 need(V.indexOf("if(fullHostCandidate){")<V.indexOf("const bridge=nativeReady?{"),"Full successful terminal classification requires complete checks first");
 has(V,'"OBSERVED_PARTIAL_OR_FAILED_NO_NEW_ANCESTRY_ADMISSION"',"Partial classification cannot claim full admission");
 has(V,'"receipts/host-result.json"',"Unexported actual host-result stays artifact-only");
 has(V,"host_actual_output_review must be the exact saved result identity","No circular self-authentication of an unsaved reader result");
 same(Object.keys(recipe.future_result_fields).sort(),["current_host_result","current_native_result","independent_review","root_admission"],"Recipe names only genuine future result slots");
 for(const v of Object.values(recipe.future_result_fields))need(v===null,"Recipe has no invented current result");
 need(recipe.steps.length===7&&recipe.steps[1].separate_entry.includes("require_both:false"),"Recipe decodes partial outputs before deciding success");
 has(recipe.steps[5].exact_assignments.join("\n"),"exactSavedAndAdoptedOuterResult.computed_git_blob","Native bridge authority filled only after saved outer review");
 has(recipe.steps[5].exact_assignments.join("\n"),"{record:f.record,base64:f.base64}","Native input preserves exact original bytes");
 need(contract.separate_export.native_raw_members_added===0&&contract.zero_claims.actual_verifier_invocations===0&&contract.zero_claims.decoder_invocations===0&&contract.zero_claims.synthetic_fixtures===0,"Source package makes no current original or execution claim");
 for(const [k,v]of Object.entries(I.operations))need(v===0,"Input source-only operation "+k);
 for(const [k,v]of Object.entries(recipe.authoring_operations))need(v===0,"Recipe source-only operation "+k);
 for(const [role,row]of Object.entries(I.selected)){need(inv.pairs.some(p=>p.after.record.computed_git_blob===row.record.computed_git_blob),"Selected file has complete reversible provenance "+role);}
 same(T.source_verifier,I.selected.actual_host_verifier.record,"Template selected reader identity");
 same(DT.decoder,I.selected.separate_decoder.record,"Decoder template selected identity");
 same(contract.selected.actual_host_verifier,I.selected.actual_host_verifier.record,"Contract reader identity");
 same(contract.selected.input_template,I.selected.input_template.record,"Contract template identity");
 same(contract.selected.separate_decoder,I.selected.separate_decoder.record,"Contract decoder identity");
 same(contract.selected.decoder_template,I.selected.decoder_template.record,"Contract decoder-input identity");
 same(recipe.selected_contract,I.selected.output_contract.record,"Recipe contract identity");
 need(I.disclosure.includes("previously independently reviewed")&&contract.authorship_disclosure.includes("Strip")&&recipe.authorship.includes("inherited infrastructure"),"Authorship and separate reviewer lanes are explicit");
 return{schema:"p196-critical-ancestry3-actual-outer-source-checks-v1",status:"PASS_SOURCE_ONLY_NO_ACTUAL_OR_FIXTURE_INVOCATION",check_count:checks.length,checks,
  selected:Object.fromEntries(Object.entries(I.selected).map(([k,v])=>[k,v.record])),
  complete_input_sources:{selected:6,context:22,inverse_pairs:6,inverse_stages:19,inverse_positions:19},
  current_external_nulls:15,native_originals:67,separate_host_originals:2,
  source_syntax_only:true,source_checker_invocations:1,actual_verifier_invocations:0,decoder_invocations:0,synthetic_fixtures:0,native_actions:0,provider_original_requests:0,old_source_gate_reruns:0,
  qualification:"Exact source construction and concrete producer-interface checks only. No current actual input, success fixture, proof replay, native process or provider original was invoked. The distinct native67 and independent review gates remain separate."
 };
}
