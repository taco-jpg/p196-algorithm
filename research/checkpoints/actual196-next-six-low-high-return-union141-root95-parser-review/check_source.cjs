"use strict";
function verify(X,H) {
 const checks=[], check=(name,pass,detail)=>{const q={name,pass:pass===true};if(detail!==undefined)q.detail=detail;checks.push(q);return q.pass;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=s=>H(s), slim=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const F=X.files,R=X.refs,M=X.metadata,B=JSON.parse(F["ACTUAL_PARSER_BINDING.json"]),C=JSON.parse(F["binding/PARSER_CONTRACT.json"]),A=JSON.parse(F["binding/API_BINDINGS.json"]);
 const S=JSON.parse(F["STATIC_INPUTS.json"]),D=JSON.parse(F["PROGRAM_DELTA.json"]),old=JSON.parse(R.oldStatic),V=JSON.parse(R.oldReview),scope=JSON.parse(R.runtimeScope),types=JSON.parse(R.runtimeTypes),union=JSON.parse(R.runtimeUnion);
 const source=F["native_transcript_parser.cjs"],tree=M.source_tree.tree,bt=M.binding_tree.tree;
 const counts={modules:6,endpoints:15,native_stages:18,retained_providers:141,prospective_modules:147};
 check("actual_source_commit",M.source.sha==="ad7f3a26cda5b98a3369206731d98cb30cf89999");
 check("actual_source_parent",eq(M.source.parents.map(x=>x.sha),["2bd678cba72f74bfbd70bd51bac12636152c296a"]));
 check("actual_source_tree",M.source.tree.sha==="8108d97a4a2a6a8696021c72f1ff6eadddfcf253"&&M.source.tree.sha===B.parser_tree);
 check("actual_source_subtree",M.source_path.leaf.sha===B.parser_subtree&&M.source_tree.sha===B.parser_subtree);
 check("source_tree_complete",M.source_tree.truncated===false&&tree.length===14&&tree.every(q=>q.type==="blob"));
 check("actual_binding_commit",M.binding.sha==="e78da8436d24df1bc4991505355a132523052629");
 check("actual_binding_parent",eq(M.binding.parents.map(q=>q.sha),[M.source.sha]));
 check("actual_binding_tree",M.binding.tree.sha==="3870ec2df26348b3cfec0d6bdc33bdfc46807b5b"&&M.binding_path.leaf.sha===M.binding_tree.sha&&M.binding_tree.truncated===false);
 check("actual_author_final",M.author_final.sha==="e4c441316c0b35b4ee724d80c957e011d0f479d1"&&M.author_final.tree.sha==="23e69ff320525e5af979a1f272e03f63060517f4"&&M.author_final_path.leaf.sha==="ceb439c8929c469a713c36fcff78879eadb12789");
 for(const [name,ref]of Object.entries(B.files)){
  check("whole_source_pin:"+name,eq(pin(F[name]),slim(ref)));
  const q=tree.find(t=>t.path===name);check("actual_source_leaf:"+name,!!q&&q.sha===ref.git_blob&&q.size===ref.bytes&&q.mode==="100644");
  const qb=bt.find(t=>t.path===name);check("binding_preserves_source:"+name,!!qb&&qb.sha===ref.git_blob&&qb.size===ref.bytes);
 }
 for(const name of ["ACTUAL_PARSER_BINDING.json","binding/PARSER_CONTRACT.json","binding/API_BINDINGS.json"]){
  const p=pin(F[name]),q=bt.find(t=>t.path===name);check("actual_bound_leaf:"+name,!!q&&q.sha===p.git_blob&&q.size===p.bytes);
 }
 check("binding_contract_pin",eq(pin(F["binding/PARSER_CONTRACT.json"]),slim(B.bound_contract_pin)));
 check("binding_api_pin",eq(pin(F["binding/API_BINDINGS.json"]),slim(B.bound_api_pin)));
 check("baseline_source_whole",eq(pin(R.oldSource),D.baseline.source_pin));
 check("baseline_review_whole",eq(pin(R.oldReview),slim(D.baseline.genuine_snapshot)));
 check("baseline_genuine_status",V.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&V.reviewed_commit===D.baseline.source_commit&&V.checks_failed===0);
 check("baseline_genuine_distinct",V.reviewer_agent!==V.source_author_agent);
 check("baseline_generic_whole",eq(pin(R.oldSource.slice(0,25151)),D.generic_pin));
 check("current_generic_whole",eq(pin(source.slice(0,25151)),D.generic_pin));
 check("generic_literal",source.slice(0,25151)===R.oldSource.slice(0,25151));
 check("delta20_occurrences10_groups",D.frames.length===20&&new Set(D.frames.map(f=>f.label)).size===10&&D.frame_records===10&&D.occurrences===20);
 let forward=R.oldSource;
 for(let i=0;i<D.frames.length;i++){const f=D.frames[i];check("forward_frame:"+i,forward.slice(f.at,f.at+f.before.length)===f.before);forward=forward.slice(0,f.at)+f.after+forward.slice(f.at+f.before.length);}
 check("complete_forward_delta",forward===source);
 let reverse=source;
 for(let i=D.frames.length-1;i>=0;i--){const f=D.frames[i];check("reverse_frame:"+i,reverse.slice(f.at,f.at+f.after.length)===f.after);reverse=reverse.slice(0,f.at)+f.before+reverse.slice(f.at+f.after.length);}
 check("complete_reverse_delta",reverse===R.oldSource);
 check("delta_static_complete",eq(pin(F["STATIC_INPUTS.json"]),D.current_static_pin));
 check("delta_parser_complete",eq(pin(source),D.current_parser_pin));
 check("exact_static_property_partition",eq(Object.keys(old).sort(),Object.keys(S).sort())&&D.static_pairs.length===11&&D.unchanged_static_properties.length===7);
 for(const x of D.static_pairs){check("static_old:"+x.property,eq(old[x.property],x.before));check("static_current:"+x.property,eq(S[x.property],x.after));}
 for(const k of D.unchanged_static_properties)check("static_literal:"+k,eq(old[k],S[k]));
 check("static_declared_pin",source.includes("const NEXT_SIX_LOW_HIGH_RETURN_STATIC_PIN = "+JSON.stringify(pin(F["STATIC_INPUTS.json"]))+";"));
 check("static_counts",eq(S.fixed_counts,counts)&&eq(C.scope,counts)&&eq(A.scope,counts)&&eq(B.scope,counts));
 check("runtime_source_binding",S.source_core===M.runtime.sha&&M.runtime.sha==="3522995eb1e6e83402eb7e692ba7d050cfd4e673"&&C.runtime_core===M.runtime.sha&&A.native_core===M.runtime.sha&&B.runtime_core===M.runtime.sha);
 check("runtime_actual_binding",M.runtime_binding.sha==="b0b2a0beea31c5a1f9f0a64d65b22b1e6621421c"&&C.runtime_binding===M.runtime_binding.sha&&A.native_binding===M.runtime_binding.sha&&B.runtime_binding===M.runtime_binding.sha);
 check("runtime_scope_literal",eq(S.scope_template,scope));
 check("runtime_full_types_literal",eq(S.fullTypes,types)&&eq(A.full_type_inventory,types)&&F["FULL_TYPE_INVENTORY.json"]===R.runtimeTypes);
 check("runtime_controller_pin",eq(S.controller_pin,slim(pin(R.runtimeController)))&&eq(B.runtime_controller_pin,slim(pin(R.runtimeController))));
 check("runtime_union_pin",eq(S.provider_union_pin,slim(pin(R.runtimeUnion)))&&eq(B.current141_union_pin,slim(pin(R.runtimeUnion))));
 check("current141_union",union.provider_count===141&&union.ready_provider_count===141&&union.providers.length===141&&Object.keys(S.expectedOldObjects).length===141);
 for(const p of union.providers)check("expected_old_object:"+p.module,eq(S.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
 check("six_target_order",eq(scope.targets.map(t=>t.module),types.modules.map(t=>t.module))&&scope.targets.length===6);
 check("fifteen_endpoints",scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===15);
 const expected=["NineFifteenOneTenIncoming","NineSevenTwelveSmallFourthObstruction","NineFifteenOneTenGrowingSelection","NineSevenSixteenLargeFourthReturnFrontier","OneSixFourteenNineReturnFrontier","TwoEightHighThirdIncoming"];
 check("exact_fixed_six",eq(scope.targets.map(t=>t.module.split(".").pop()),expected));
 check("accepted_pair_import_only",["FourThirteenElevenOneIncoming","FourteenTwoElevenReturnObstruction"].every(n=>union.providers.some(p=>p.module.endsWith("."+n))&&!scope.targets.some(t=>t.module.endsWith("."+n))));
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],f=types.modules[i];check("target_endpoints:"+i,eq(t.endpoints,f.endpoints));check("target_callers:"+i,eq(t.argument_order,f.argument_order)&&eq(t.explicit_argument_counts,f.explicit_argument_counts));}
 check("five_only_freeze_fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(C.freeze_fields,S.freeze_fields));
 check("current_workflow_name",R.runtimeWorkflow.includes("name: "+S.expected_workflow_name));
 check("current_workflow_path",S.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml");
 for(const [role,name]of Object.entries(S.expected_step_names))check("current_step:"+role,R.runtimeWorkflow.includes("name: "+name));
 check("export_contract",C.wrapper_export===A.exported_function&&A.exported_function==="verifyNextSixLowHighReturnNativeTranscript"&&eq(A.arguments,["input","staticText","U"]));
 check("current_contract_identity",C.parser_core===M.source.sha&&C.parser_tree===M.source.tree.sha&&A.source_core===M.source.sha&&A.source_tree===M.source.tree.sha);
 check("contract_static_parser_pin",eq(C.current_static_pin,pin(F["STATIC_INPUTS.json"]))&&eq(C.current_parser_pin,pin(source))&&eq(A.complete_static_pin,pin(F["STATIC_INPUTS.json"]))&&eq(A.parser_pin,pin(source)));
 for(const k of ["input_schema","result_schema","wrapper_schema","static_schema"])check("schema:"+k,source.includes('"'+C[k]+'"'));
 check("null_future_identity",A.actual_future_identity===null&&B.actual_future_identity===null&&C.actual_future_identity===null);
 const T=JSON.parse(F["ORIGINAL_INPUT_TEMPLATE.json"]);check("template_exact_keys",eq(Object.keys(T),["schema","log","terminalPin","terminalOrigin","terminalCommit","identity","originalMetadata","scope"]));
 check("template_unspent",T.schema===C.input_schema&&["log","terminalPin","terminalOrigin","terminalCommit","originalMetadata","scope"].every(k=>T[k]===null)&&eq(T.identity,{head:null,run_id:null,job_id:null,run_attempt:null}));
 check("terminalPin_exact_contract",eq(C.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&C.input_fields.terminalPin.git_blob_permitted===false);
 const suffix=source.slice(25151);
 const fragments=[
 "H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256})",
 "suppliedCommit.sha === suppliedOrigin?.commit",
 "suppliedCommit.tree.sha === suppliedOrigin?.tree",
 "H.eq(stripFreeze(scope), stripFreeze(fixed.scope_template))",
 "scope.status === \"FROZEN\"",
 "preflight.number < prepare.number && prepare.number < native.number",
 "nativeLines.length === 0 || (cleanStep(preflight) && cleanStep(prepare))",
 "bundleLines.length <= 1",
 "if (checks.some(row => !row.pass)) throw Error",
 "const valid = failures.length === 0 && base?.transcript_valid === true;",
 "const verifiedNames = valid ? base.verified_accepted_modules : [];",
 "const accepted = valid ? base.accepted.filter",
 "received_carrier:null",
 "retained_provider_count:141, provider_retention_performed:false"
 ];
 fragments.forEach((f,i)=>check("preserved_wrapper_guard:"+i,suffix.includes(f)));
 check("single_generic_call_in_wrapper",(suffix.match(/base = verifyNativeTranscript\(/g)||[]).length===1);
 check("pure_wrapper_no_io",!/(?:require\(|fetch\(|execFile|spawn\(|readFile|writeFile|https?:\/\/)/.test(suffix));
 check("declared_limits",eq(S.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
 const root=JSON.parse(R.rootControl),peer=JSON.parse(R.peerControl);
 for(const [who,r]of [["root",root],["peer",peer]])check("current_control:"+who,r.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&r.reviewed_commit===M.runtime.sha&&r.checks_failed===0&&Array.isArray(r.blockers)&&r.blockers.length===0);
 check("distinct_current_runtime_controls",root.reviewer_agent!==peer.reviewer_agent);
 check("peer_sealed_identity",M.peer_final.sha==="3b19bd47ef2d82f4ad776ffed73191705e7995f5"&&M.peer_path.leaf.sha==="21e69ef09317d250241f79297dc0f5e10ef9cae4");
 return {schema:"p196-root95-next-six-parser-source-checks-v1",passed:checks.filter(q=>q.pass).length,failed:checks.filter(q=>!q.pass).length,checks,parser_invocations:0,qualification:"Source and binding validation only; no parser is evaluated or invoked and no native acceptance is asserted."};
}
module.exports={verify};
