"use strict";
function canonical(x){if(Array.isArray(x))return x.map(canonical);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])]));return x;}
function eq(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function pythonBlocks(s,indent=""){const ms=[...s.matchAll(new RegExp("^"+indent+"(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]","gm"))];return Object.fromEntries(ms.map((m,i)=>[m[1],s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)]));}
function checkCurrent(I,H){
 const rows=[],check=(name,pass)=>rows.push({name,pass:pass===true});
 const T=Object.fromEntries(Object.entries(I.references).map(([k,v])=>[k,v.content])),J=k=>JSON.parse(T[k]);
 const P=T["native_transcript_parser.cjs"],B=T.baseline_parser,S=J("STATIC_INPUTS.json"),O=J("baseline_static"),A=J("PARSER_ADAPTATION.json"),C=J("PARSER_CONTRACT.json"),N=J("native_scope"),F=J("native_full_types"),U=J("provider_union"),R=T["run_parser.mjs"],M=J("ACTUAL_INPUT_TEMPLATE.json");
 const generic=P.slice(0,25151),wrapper=P.slice(25151),control=JSON.parse(I.runtime_control.content);
 check("actual parser source identity",I.source_core==="13be71e6c269c65d54860bab351c53ee4d8b65f7"&&I.metadata.coreCommit.sha===I.source_core&&I.metadata.coreCommit.tree.sha==="10ee46e321647b13493a44416a89d28580d72bce");
 check("exact author-final identity",I.metadata.authorCommit.sha===I.author_final&&I.author_final==="b1885288431dc8afdc228f93d9d9488331d856b0");
 check("documentary final leaves source literal",I.metadata.authorDelta.length===4&&I.metadata.authorDelta.every(d=>d.status==="ADD"&&!["native_transcript_parser.cjs","STATIC_INPUTS.json","run_parser.mjs","PARSER_CONTRACT.json"].some(n=>d.path.endsWith("/"+n))));
 for(const [name,r]of Object.entries(I.references))check("whole ordinary input "+name,pinEq(H(r.content),r.hash));
 for(const name of ["hash_runtime","baseline_runner","baseline_hash","author_report","author_returned_result","runtime_control","checker_binding"])check("whole supporting input "+name,pinEq(H(I[name].content),I[name].hash));
 check("whole parser contract pin",pinEq(H(P),C.parser_pin)&&pinEq(H(P),A.current_pin));
 check("whole static contract pin",pinEq(H(T["STATIC_INPUTS.json"]),C.static_packet_pin));
 check("whole literal baseline pin",pinEq(H(B),A.baseline_pin)&&I.references.baseline_parser.ref===A.baseline_commit&&I.references.baseline_parser.path===A.baseline_path);
 check("whole 25151-byte generic literal",generic===B.slice(0,25151)&&pinEq(H(generic),A.generic_prefix_pin)&&pinEq(H(generic),C.generic_prefix_pin));
 let f=B,v=P;
 for(const frame of A.frames){check("exact forward frame "+frame.id,f.split(frame.before).length-1===frame.count);f=f.split(frame.before).join(frame.after);}
 for(const frame of [...A.frames].reverse()){check("exact inverse frame "+frame.id,v.split(frame.after).length-1===frame.count);v=v.split(frame.after).join(frame.before);}
 check("complete nine-frame inverse",A.frames.length===9&&f===P&&v===B);
 check("generic remains sole parser implementation",(P.match(/function verifyNativeTranscript\(/g)||[]).length===1&&(P.match(/function verifyNextFourNativeTranscript\(/g)||[]).length===1);
 check("runner changes only export name",R===I.baseline_runner.content.split("verifyTask42NativeTranscript").join("verifyNextFourNativeTranscript"));
 check("portable hash helper literal",I.hash_runtime.content===I.baseline_hash.content&&pinEq(H(I.hash_runtime.content),C.hash_runtime_pin));
 check("current static schema",S.schema==="p196-next-four-union126-parser-static-v1");
 check("current parser input schema",M.schema==="p196-next-four-union126-original-input-v1"&&wrapper.includes('input.schema !== "p196-next-four-union126-original-input-v1"'));
 check("current result schemas",wrapper.includes('schema:"p196-next-four-union126-original-result-v1"')&&wrapper.includes('parser_schema:"p196-next-four-union126-pinned-transcript-wrapper-v1"'));
 check("exact fixed current counts",eq(S.fixed_counts,{modules:4,endpoints:9,native_stages:12,retained_providers:126,prospective_modules:130})&&eq(C.fixed_counts,S.fixed_counts));
 check("current native source identity",S.source_core==="9d803febb3cec0ece9cabbc2f5b2d4952626a74b"&&C.current_native_source===S.source_core&&C.current_native_source_tree==="97bc8f16265882e0e5b7871868f7fd07c4a49b29");
 check("current native controller pin",pinEq(H(T.native_controller),S.controller_pin)&&pinEq(S.controller_pin,control.controller));
 check("current runtime control authority",control.reviewed_commit===S.source_core&&control.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&control.new_module_count===4&&control.new_endpoint_count===9&&control.new_native_stages===12&&control.old_module_count===126);
 check("exact complete source scope",eq(S.scope_template,N));
 check("exact complete type inventory",eq(S.fullTypes,F)&&F.modules.length===4&&F.new_module_count===4&&F.new_endpoint_count===9);
 check("exact target order",eq(F.modules.map(x=>x.module),N.targets.map(x=>x.module)));
 for(let i=0;i<F.modules.length;i++){
  const t=N.targets[i],m=F.modules[i],tag="target"+(i+1);
  check(tag+" endpoint vector",eq(t.endpoints,m.endpoints)&&m.endpoints.length===t.explicit_imported_types);
  for(const name of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
   check(tag+" complete map "+name,eq(Object.keys(m[name]).sort(),[...m.endpoints].sort()));
  check(tag+" literal full imported types",m.endpoints.every(e=>m.raw_public_types[e].trim()===m.raw_expanded_types[e].trim()&&m.full_public_types[e]===m.raw_public_types[e].trim()&&m.full_expanded_types[e]===m.raw_expanded_types[e].trim()));
  check(tag+" complete caller vectors",m.endpoints.every(e=>m.argument_order[e].length===m.explicit_argument_counts[e]));
  check(tag+" source authority",t.source_origin_commit===control.source_api_authority[i].source.commit&&t.source_origin_path===control.source_api_authority[i].source.path&&t.source_sha256===control.source_api_authority[i].source.sha256);
  check(tag+" original audit authority",t.audit_origin_commit===control.source_api_authority[i].audit.commit&&t.audit_origin_path===control.source_api_authority[i].audit.path&&t.audit_sha256===control.source_api_authority[i].audit.sha256);
 }
 const expected=Object.fromEntries(U.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
 check("exact126 old-object map",eq(S.expectedOldObjects,expected)&&Object.keys(expected).length===126&&U.provider_count===126);
 check("old-object map remains literal",eq(S.expectedOldObjects,O.expectedOldObjects));
 check("retained union whole pin",pinEq(H(T.provider_union),S.provider_union_pin)&&eq(S.provider_union_pin,O.provider_union_pin));
 check("excluded separate accepted modules",!N.targets.some(t=>/OneSixFourteenEightReturnObstruction|OneFiveThirteenNineReturnFrontier/.test(t.module))&&N.task33_selected_or_imported===false&&N.task42_selected_or_imported===false);
 check("five freeze fields exact",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 check("unfrozen fields must all match",wrapper.includes('.filter(([key]) => !fixed.freeze_fields.includes(key))')&&wrapper.includes("H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))"));
 check("frozen source and base enforced",wrapper.includes('scope.status === "FROZEN"')&&wrapper.includes("scope.source_commit === fixed.source_core && H.hex(scope.activation_base,40)"));
 check("both current control origins enforced",wrapper.includes("origin(scope.root_control_review)")&&wrapper.includes("origin(scope.independent_control_review)")&&wrapper.includes("scope.root_control_review.path !== scope.independent_control_review.path"));
 const stage=pythonBlocks(pythonBlocks(T.native_controller).NativeGate,"    ").stage;
 check("actual strict stage5290 pin",pinEq(H(stage),S.native_stage_pin)&&S.native_stage_pin.bytes===5290&&eq(S.native_stage_pin,O.native_stage_pin));
 check("official checker and standard root unchanged",S.expectedCheckerSha256===O.expectedCheckerSha256&&JSON.parse(I.checker_binding.content).toolchain.checker.sha256===S.expectedCheckerSha256);
 check("current workflow name",T.native_workflow.startsWith("name: "+S.expected_workflow_name+"\n"));
 for(const [role,name]of Object.entries(S.expected_step_names))check("current workflow step "+role,T.native_workflow.includes("- name: "+name+"\n"));
 check("workflow path and job unchanged",S.expected_workflow_path===O.expected_workflow_path&&S.expected_job_name===O.expected_job_name);
 check("wrapper requires exact step ordering",wrapper.includes("preflight.number < prepare.number && prepare.number < native.number")&&wrapper.includes("native.number < collect.number"));
 check("static packet compiled full pin",wrapper.includes("const NEXT_FOUR_STATIC_PIN = "+JSON.stringify(C.static_packet_pin)+";")&&wrapper.includes("!H.eq(pin(staticText), NEXT_FOUR_STATIC_PIN)"));
 check("exact two-field terminal pin",eq(M.terminalPin,{bytes:null,sha256:null})&&wrapper.includes('check("actual_terminal_pin", H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256}));'));
 check("saved original full Git identity",Object.keys(M.terminalOrigin).sort().join(",")==="bytes,commit,git_blob,path,sha256,tree"&&wrapper.includes("suppliedOrigin.git_blob === terminal.git_blob")&&wrapper.includes("suppliedCommit.sha === suppliedOrigin?.commit")&&wrapper.includes("suppliedCommit.tree.sha === suppliedOrigin?.tree"));
 check("one generic call after all wrapper guards",wrapper.split("base = verifyNativeTranscript({").length===2&&wrapper.indexOf('if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed");')<wrapper.indexOf("base = verifyNativeTranscript({"));
 check("exact input and metadata forwarded",wrapper.includes("log:input.log, scope, fullTypes:fixed.fullTypes, identity:id,")&&wrapper.includes("originalMetadata:M, terminalPin:input.terminalPin,")&&wrapper.includes("expectedOldObjects:fixed.expectedOldObjects,")&&wrapper.includes("expectedCheckerSha256:fixed.expectedCheckerSha256"));
 check("all original identity fields required",generic.includes('C("original_run_identity",M.run?.id===id.run_id&&M.run?.head_sha===id.head&&M.run?.run_attempt===id.run_attempt&&M.run?.head_branch===scope.activation_branch)')&&generic.includes('C("original_job_identity",M.job?.id===id.job_id&&M.job?.run_id===id.run_id)'));
 check("exact twelve planned stages",generic.includes('for(const kind of["compile","replay","audit"])')&&generic.includes('S.planned.push({name:String(i+1).padStart(2,"0")+"-"+kind'));
 check("multi-module direct dependencies topological",generic.includes("modules.slice(0,i).includes(m)")&&generic.includes("S.acceptedMap[dep]?.object||null"));
 check("stage order and acceptance prefix preserved",generic.includes('C(tag+"_prior_module_accepted",!!S.acceptedMap[S.targets[expected.index-2].module])')&&generic.includes('S.check("accepted_modules_form_prefix",S.accepted.every((a,i)=>a.module===S.targets[i]?.module))'));
 check("exact strict compile replay and audit commands",generic.includes('["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&generic.includes('[checker,"-v",expected.module]')&&generic.includes('"ImportedAudit"+expected.index+".lean"'));
 check("same object and complete type gates preserved",generic.includes('C(tag+"_same_accepted_object"')&&generic.includes('C(tag+"_three_original_receipt_hashes"')&&generic.includes('C(tag+"_compile_audit_axioms_agree"')&&generic.includes('C(tag+"_only_standard_axioms",ax.allowed)'));
 check("original numeric receipt serialization preserved",generic.includes("pythonRecord(receipt,event.decoded.numbers)")&&generic.includes('Object.entries(s).filter(([key])=>key!=="name")'));
 check("failed-stage axioms are diagnostic only",generic.includes("S.failedAxiomDiagnostics.push")&&generic.includes("contains_unapproved_axioms:!ax.allowed,accepted:false"));
 check("current full success requires four twelve",wrapper.includes("base.verified_accepted_modules.length === 4 && base.native_stage_count === 12")&&wrapper.includes("all_selected_modules_admitted:valid && accepted.length === 4"));
 check("all input and transcript errors clear accepted authority",wrapper.includes("const valid = failures.length === 0 && base?.transcript_valid === true;")&&wrapper.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&wrapper.includes("const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];"));
 check("reported and authoritative partitions separated",wrapper.includes("partition:valid ? base.partition : null")&&wrapper.includes("reported_partition:base?.partition || null")&&wrapper.includes("reported_accepted_markers:base?.accepted || []"));
 check("new authority carries complete current provenance",wrapper.includes("source_packet_commit:fixed.source_core")&&wrapper.includes("source_controller_pin:fixed.controller_pin")&&wrapper.includes("retained_provider_union_pin:fixed.provider_union_pin")&&wrapper.includes("terminal_origin:suppliedOrigin, received_carrier:null"));
 check("bounded log and marker limits unchanged",eq(S.parser_limits,O.parser_limits)&&S.parser_limits.max_log_bytes===33554432&&S.parser_limits.max_marker_bytes===1048576);
 check("at most one complete bundle marker",wrapper.includes('check("at_most_one_original_bundle_marker", bundleLines.length <= 1)')&&wrapper.includes('H.eq(H.keys(value), ["bytes","mode","sha256"])')&&S.transport_member===O.transport_member);
 check("native markers require completed restoration",wrapper.includes("nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))"));
 check("success requires bundle and completed collection",wrapper.includes("cleanStep(collect) && bundle !== null"));
 check("pure parser source",!/\b(?:fetch|require|import|execSync|spawnSync)\s*\(/.test(P));
 check("runner separates saved original and exclusive output",R.includes('if (input.log !== null && input.log !== undefined) throw Error')&&R.includes("input.log = decode(args[1]);")&&R.includes('flag:"wx"')&&R.includes('new TextDecoder("utf-8",{fatal:true})'));
 check("no current actual invocation claimed",C.current_actual_original_invocations===0&&C.current_synthetic_parser_invocations===0&&C.acceptance_claimed===false&&C.activation_ready===false);
 check("external latch qualification explicit",C.one_shot_owner==="Root"&&C.qualifications.some(s=>s.includes("cannot independently enforce an external one-shot latch")));
 check("earlier Task42 wrapper count honest",C.prior_originals_closed.some(r=>r.run_id===52305013482&&r.original===1&&r.wrapper_entries===2&&r.rejected_pre_generic_entries===1&&r.generic_validator_entries===1&&r.all_closed===true));
 check("review performed only source operations",Object.values(I.operations).every(v=>v===0));
 check("author evidence attributed not executed",JSON.parse(I.author_report.content).checks_passed===50&&JSON.parse(I.author_report.content).checks_failed===0&&I.operations.old_suite_executions===0);
 return {passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,checks:rows,parser_invocations:0,synthetic_parser_invocations:0,original_reads:0,native_executions:0};
}
module.exports={checkCurrent};
