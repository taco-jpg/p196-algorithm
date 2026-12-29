module.exports = function checkParserSource(I,H){
 const rows=[],C=(name,pass,detail)=>{rows.push({name,pass:pass===true,...(detail===undefined?{}:{detail})});return pass===true;};
 const same=(a,b)=>{if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,i)=>same(v,b[i]));const ka=Object.keys(a).sort(),kb=Object.keys(b).sort();return same(ka,kb)&&ka.every(k=>same(a[k],b[k]));};
 const J=JSON.parse,F=I.current,S=J(F["STATIC_INPUTS.json"]),K=J(F["PARSER_CONTRACT.json"]),A=J(F["API_BINDINGS.json"]),D=J(F["PROGRAM_DELTA.json"]),U=J(I.union),O=J(I.oldUnion),Q=J(I.scope),T=J(I.types),N=J(I.runtimeBinding),G=J(I.baselineGenuine),P=J(I.descriptor),R=J(I.admission),X=J(F["SOURCE_AUTHORITY.json"]),B=J(I.baselineStatic),tpl=J(F["ORIGINAL_INPUT_TEMPLATE.json"]);
 const pin=v=>({bytes:v.bytes,sha256:v.sha256,git_blob:v.git_blob});
 const core="3522995eb1e6e83402eb7e692ba7d050cfd4e673",counts={modules:6,endpoints:15,native_stages:18,retained_providers:141,prospective_modules:147};
 const generic={bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"};
 const parser=F["native_transcript_parser.cjs"],fp={bytes:39425,sha256:"abf4978a2d3446c2a1ce971400608d42cd6e17cc5c82022952560738496b1689",git_blob:"ddd431431c49317a83e7ee5c952b4a0436a29b82"};
 C("baseline_whole_parser",same(H(I.baselineParser),{bytes:39443,sha256:"e01017122cf9a78191c34a6efa6c6c6ddc7914562a61a556e8ec1bf1dc524629",git_blob:"7c3d3cb369b735436334e79709e07c1afec48263"}));
 C("baseline_distinct_review",G.reviewed_commit==="c973059c703489fc288e659173c49053b051e98e"&&G.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&G.checks_failed===0&&G.reviewer_agent!==G.source_author_agent);
 C("current_whole_parser_pin",same(H(parser),fp));C("literal_generic_whole_prefix",parser.slice(0,25151)===I.baselineParser.slice(0,25151)&&same(H(parser.slice(0,25151)),generic));
 C("ten_declared_frame_records",new Set(D.frames.map(f=>f.label)).size===10&&D.frame_records===10&&D.frames.length===20&&D.occurrences===20);
 let forward=I.baselineParser;for(let i=0;i<D.frames.length;i++){const f=D.frames[i];C("frame_"+i+"_before",Number.isInteger(f.at)&&f.at>=25151&&forward.slice(f.at,f.at+f.before.length)===f.before);forward=forward.slice(0,f.at)+f.after+forward.slice(f.at+f.before.length);}
 C("whole_forward_equals_current",forward===parser);let inverse=parser;for(const f of [...D.frames].reverse()){if(inverse.slice(f.at,f.at+f.after.length)!==f.after)throw Error("Invalid inverse frame");inverse=inverse.slice(0,f.at)+f.before+inverse.slice(f.at+f.after.length);}C("whole_inverse_equals_baseline",inverse===I.baselineParser);
 C("only_eleven_static_properties",D.static_pairs.length===11&&same(D.static_pairs.map(x=>x.property).sort(),["schema","source_core","source_prefix","controller_pin","scope_template","fullTypes","provider_union_pin","expectedOldObjects","fixed_counts","expected_step_names","expected_workflow_name"].sort()));
 const after={...B},before={...S};for(const f of D.static_pairs){C("static_"+f.property+"_forward_inverse",same(B[f.property],f.before)&&same(S[f.property],f.after));after[f.property]=f.after;before[f.property]=f.before;}
 C("whole_static_forward_inverse",same(after,S)&&same(before,B)&&same(Object.keys(S),Object.keys(B)));
 C("current_static_compiled_pin",parser.includes("const NEXT_SIX_LOW_HIGH_RETURN_STATIC_PIN = "+JSON.stringify(H(F["STATIC_INPUTS.json"]))+";")&&same(K.current_static_pin,H(F["STATIC_INPUTS.json"]))&&same(A.complete_static_pin,H(F["STATIC_INPUTS.json"])));
 C("current_parser_declared_pins",same(K.current_parser_pin,fp)&&same(A.parser_pin,fp)&&same(D.current_parser_pin,fp));
 C("all_current_counts",same(S.fixed_counts,counts)&&same(K.scope,counts)&&same(A.scope,counts));
 C("runtime_source_binding",S.source_core===core&&K.runtime_core===core&&K.runtime_binding==="b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c"&&N.source_commit===core&&N.reviewed_commit===core&&N.source_tree==="f3668bdbf36ff7f31423b2c5fe4ba6a8e794de26");
 C("controller_and_union_pin",same(S.controller_pin,H(I.controller))&&same(S.provider_union_pin,H(I.union))&&same(pin(N.controller),H(I.controller)));
 C("complete_scope_literal",same(S.scope_template,Q)&&same(X.targets,Q.targets)&&same(N.targets,Q.targets));
 C("full_types_literal",F["FULL_TYPE_INVENTORY.json"]===I.types&&same(S.fullTypes,T)&&same(A.full_type_inventory,T));
 C("scope_counts_and_old_work",Q.new_module_count===6&&Q.new_endpoint_count===15&&Q.new_native_stages===18&&Q.old_module_count===141&&Q.old_builds===0&&Q.old_replays===0&&Q.new_tool_builds===0&&Q.canonical_verifier_invoked===false);
 C("five_freeze_fields_literal",same(S.freeze_fields,B.freeze_fields)&&same(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("scope_future_identity_unresolved",Q.status==="PREPARED"&&Q.source_commit===null&&Q.activation_base===null&&Q.root_control_review===null&&Q.independent_control_review===null&&tpl.identity.head===null&&tpl.identity.run_id===null&&tpl.identity.job_id===null&&tpl.identity.run_attempt===null&&K.actual_future_identity===null&&A.actual_future_identity===null);
 C("exact_terminal_pin_contract",same(K.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&K.input_fields.terminalPin.git_blob_permitted===false&&parser.includes('{bytes:terminal.bytes,sha256:terminal.sha256}'));
 C("saved_original_gate_precedes_generic",parser.indexOf('throw Error("Current static/original binding checks failed")')<parser.indexOf("base = verifyNativeTranscript({")&&parser.indexOf('check("saved_original_complete_origin"')<parser.indexOf("base = verifyNativeTranscript({"));
 C("zero_authority_on_failure_literal",parser.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&parser.includes("const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];"));
 C("stage_and_checker_literal",same(S.native_stage_pin,B.native_stage_pin)&&same(S.native_stage_pin,N.strict_native_stage)&&S.native_stage_pin.bytes===5290&&S.expectedCheckerSha256===B.expectedCheckerSha256&&P.accepted_records.length===2&&P.accepted_records.every(r=>r.checker.sha256===S.expectedCheckerSha256));
 C("limits_not_weakened",same(S.parser_limits,B.parser_limits)&&S.parser_limits.max_log_bytes===33554432&&S.parser_limits.max_marker_bytes===1048576);
 C("workflow_identity",I.workflow.split("\n")[0]==="name: "+S.expected_workflow_name&&S.expected_workflow_path===B.expected_workflow_path&&S.expected_job_name==="standalone");
 for(const [role,name]of Object.entries(S.expected_step_names))C("workflow_step_"+role,I.workflow.split("      - name: "+name+"\n").length===2);
 C("union141_complete",U.provider_count===141&&U.ready_provider_count===141&&U.providers.length===141&&U.order.length===141&&U.source_object_files===282);
 C("old139_rows_literal",O.provider_count===139&&same(U.providers.slice(0,139),O.providers)&&same(U.order.slice(0,139),O.order));
 C("old_object_context_exact",same(S.expectedOldObjects,Object.fromEntries(U.providers.map(r=>[r.module,{bytes:r.object.bytes,sha256:r.object.sha256}]))));
 const names=Q.targets.map(t=>t.module),pair=U.providers.slice(-2);C("two_accepted_targets_import_only",pair.length===2&&same(pair.map(r=>r.module),["P196.Actual196NongrowthAdjacency.FourThirteenElevenOneIncoming","P196.Actual196NongrowthAdjacency.FourteenTwoElevenReturnObstruction"])&&pair.every(r=>!names.includes(r.module)&&r.accepted_proof_replay_allowed===false));
 C("current_custody_139_to141",P.historical_context_provider_count===139&&R.retained_old_provider_count===139&&R.selected_available_provider_count===141&&R.accepted_endpoint_count===4&&R.selected_member_count===17&&R.checks_failed===0);
 C("complete_descriptor_admission_pins",same(pin(K.current_custody_descriptor),H(I.descriptor))&&same(pin(K.current_root_custody_admission),H(I.admission))&&same(K.current_custody_descriptor,Q.received_task51_high_family_descriptor)&&same(K.current_root_custody_admission,Q.task51_high_family_root_custody_admission));
 for(let i=0;i<U.providers.length;i++){const r=U.providers[i],o=S.expectedOldObjects[r.module];C("old_provider_"+i+"_object",Number.isSafeInteger(o.bytes)&&o.bytes>0&&/^[0-9a-f]{64}$/.test(o.sha256)&&U.order[i]===r.module&&!names.includes(r.module));}
 C("exact_imported_numeric_counts",same(Q.targets.map(t=>t.explicit_imported_types),[1,3,1,2,7,1])&&T.new_module_count===6&&T.new_endpoint_count===15);
 const available=new Set(U.order);
 for(let i=0;i<Q.targets.length;i++){
  const t=Q.targets[i],m=T.modules[i],e=I.targets[i],r=J(e.review),sp=H(e.source),ap=H(e.audit),rp=H(e.review);
  C("target_"+i+"_module_and_endpoints",m.module===t.module&&same(m.endpoints,t.endpoints)&&r.module===t.module&&same(r.endpoints,t.endpoints)&&t.explicit_imported_types===t.endpoints.length);
  C("target_"+i+"_source_audit_review_pins",same(sp,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob})&&same(ap,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob})&&same(rp,pin(t.original_source_review)));
  C("target_"+i+"_strict_current_origins",r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.source_origin===t.source_origin_commit&&r.audit_origin===t.audit_origin_commit&&r.source.path===t.source_origin_path&&r.audit.path===t.audit_origin_path&&r.checks_failed===0);
  C("target_"+i+"_direct_dependency_order",t.imports.every(n=>n==="Std"||available.has(n))&&!available.has(t.module));
  const maps=["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"];
  for(const field of maps)C("target_"+i+"_"+field,same(m[field],r[field]));
  for(const end of t.endpoints){
   C("endpoint_"+end+"_raw_complete",typeof m.raw_public_types[end]==="string"&&m.raw_public_types[end].length>0&&m.full_public_types[end]===m.raw_public_types[end].trim()&&m.full_expanded_types[end]===m.raw_expanded_types[end].trim());
   C("endpoint_"+end+"_callers",m.argument_order[end].length===m.explicit_argument_counts[end]&&same(m.argument_order[end],t.argument_order[end])&&m.explicit_argument_counts[end]===t.explicit_argument_counts[end]);
  }
  const printNames=text=>[...text.matchAll(/^\s*#print axioms\s+([^\s]+)\s*$/gm)].map(z=>z[1]);const strip=names=>names.map(n=>n.replace(/^#print axioms\s+/,""));const resolve=names=>strip(names).map(n=>n.includes(".")?n:t.source_axiom_namespace+"."+n);
  C("target_"+i+"_original_axiom_inventory",same(resolve(r.source_axiom_commands),t.source_axiom_resolved_endpoints)&&same(strip(r.audit_axiom_commands),t.audit_axiom_commands)&&same(resolve(printNames(e.source)),t.source_axiom_resolved_endpoints)&&same(printNames(e.audit),t.audit_axiom_commands)&&same(t.audit_axiom_commands,t.endpoints));
  available.add(t.module);
 }
 C("new_project_closure147",available.size===147);
 C("authority_all_current_bindings",same(A.source_authorities,X)&&X.current_runtime_core===core&&same(X.current_union,K.current_received_provider_union)&&X.all139_rows_literal===true&&X.accepted_provider_rebuilds===0&&X.accepted_provider_replays===0);
 C("guard_and_input_contract_literal",same(K.expected_guards,J(I.baselineContract).expected_guards)&&same(K.input_fields,J(I.baselineContract).input_fields));
 C("current_wrapper_export",K.wrapper_export==="verifyNextSixLowHighReturnNativeTranscript"&&A.exported_function===K.wrapper_export&&parser.endsWith("  NEXT_SIX_LOW_HIGH_RETURN_BASELINE_PIN\n};\n"));
 C("all_four_schema_bindings",S.schema===K.static_schema&&tpl.schema===K.input_schema&&parser.includes('schema:"'+K.result_schema+'"')&&parser.includes('parser_schema:"'+K.wrapper_schema+'"'));
 C("review_required_author_excluded",K.required_distinct_current_parser_review===true&&K.excluded_current_reviewer.includes("/root/v1_minimal_review")&&K.boundary.independent_parser_review===false);
 C("source_only_operations_zero",["actual_parser_invocations","synthetic_parser_invocations","old_suite_invocations","original_requests","archive_requests","opaque_body_reads","native_invocations","ref_mutations"].every(k=>K.boundary[k]===0)&&A.parser_function_evaluations===0&&K.boundary.native_acceptance===false);
 const bad=rows.filter(r=>!r.pass);return{schema:"p196-six-parser-current-source-checks-v1",checks:rows,checks_passed:rows.length-bad.length,checks_failed:bad.length,failures:bad,parser_invocations:0,native_invocations:0,original_requests:0};
};
