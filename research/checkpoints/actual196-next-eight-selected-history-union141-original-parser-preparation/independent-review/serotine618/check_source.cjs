"use strict";
const {H}=require("./hash_runtime.cjs");
function check(I){
 const out=[],ok=(name,v,detail)=>out.push({name,passed:!!v,...(detail===undefined?{}:{detail})}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const F=I.files,S=JSON.parse(F.current_static),B=JSON.parse(F.baseline_static),D=JSON.parse(F.delta),A=JSON.parse(F.binding),R=JSON.parse(F.baseline_review),scope=JSON.parse(F.runtime_scope),types=JSON.parse(F.runtime_types),union=JSON.parse(F.runtime_union),source=F.current_parser,prior=F.baseline_parser;
 for(const [name,p]of Object.entries(I.pins))ok("complete ordinary input "+name,eq(H(F[name]),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}));
 ok("distinct source author",I.reviewer_agent!==I.source_author_agent&&I.reviewer_agent==="/root/m191_runtime"&&I.source_author_agent==="/root");
 ok("baseline source review authority",R.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&R.checks_failed===0&&R.reviewed_commit===I.baseline_commit&&R.source.git_blob===H(prior).git_blob&&R.static_inputs.git_blob===H(F.baseline_static).git_blob);
 ok("literal25151 generic prefix",source.slice(0,25151)===prior.slice(0,25151)&&eq(H(source.slice(0,25151)),D.generic_pin)&&eq(D.generic_pin,R.historical_review_reuse.generic_pin));
 ok("exact9 current frame groups",D.frames.length===9&&eq(D.frames.map(x=>x.label),["description","constant names","wrapper name","current schemas","complete current static pin","fixed current counts","actual runtime source","full native success","all selected admission"]));
 let forward=prior;
 for(const f of D.frames){
   const count=forward.split(f.before).length-1;ok("forward count "+f.label,count===f.count);
   if(f.positions_after){let expected="",tail=forward;const positions=[];while(tail.includes(f.before)){const p=tail.indexOf(f.before);expected+=tail.slice(0,p);positions.push(expected.length);expected+=f.after;tail=tail.slice(p+f.before.length);}forward=expected+tail;ok("forward positions "+f.label,eq(positions,f.positions_after));}
   else{ok("forward location "+f.label,forward.indexOf(f.before)===f.position_utf16);forward=forward.slice(0,f.position_utf16)+f.after+forward.slice(f.position_utf16+f.before.length);}
 }
 ok("complete current source exact forward",forward===source);
 let inverse=source;for(const f of D.frames.slice().reverse()){for(const p of (f.positions_after||[f.position_utf16]).slice().reverse()){ok("inverse location "+f.label+" "+p,inverse.slice(p,p+f.after.length)===f.after);inverse=inverse.slice(0,p)+f.before+inverse.slice(p+f.after.length);}}
 ok("complete prior source exact inverse",inverse===prior);
 const changed=Object.keys(S).filter(k=>!eq(S[k],B[k])).sort();ok("exact8 static replacements",eq(changed,["schema","source_core","controller_pin","scope_template","fullTypes","fixed_counts","expected_step_names","expected_workflow_name"].sort())&&eq(Object.keys(S),Object.keys(B)));
 for(const k of Object.keys(S).filter(k=>!changed.includes(k)))ok("literal static property "+k,eq(S[k],B[k]));
 ok("current static schema",S.schema==="p196-next-eight-selected-history-union141-parser-static-v1");
 ok("current8 counts",eq(S.fixed_counts,{modules:8,endpoints:19,native_stages:24,retained_providers:141,prospective_modules:149}));
 ok("exact current core and prefix",S.source_core===I.runtime_core&&S.source_prefix===I.runtime_prefix&&A.runtime_core===I.runtime_core&&A.runtime_binding===I.runtime_binding);
 ok("actual runtime controller pin",eq(S.controller_pin,H(F.runtime_controller)));
 ok("whole scope literal",eq(S.scope_template,scope));
 ok("all full type inventory literal",eq(S.fullTypes,types));
 ok("exact source-only scope",scope.status==="PREPARED"&&scope.source_commit===null&&scope.new_module_count===8&&scope.new_endpoint_count===19&&scope.new_native_stages===24&&scope.old_module_count===141&&scope.targets.length===8);
 ok("exact full inventory counts",types.new_module_count===8&&types.new_endpoint_count===19&&types.modules.length===8);
 const endpoints=scope.targets.flatMap(t=>t.endpoints);ok("nineteen unique endpoints",endpoints.length===19&&new Set(endpoints).size===19);
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],v=types.modules[i];ok("target inventory order "+t.module,v.module===t.module&&eq(v.endpoints,t.endpoints));for(const e of t.endpoints){ok("full raw and trimmed pair "+e,typeof v.raw_public_types[e]==="string"&&v.raw_public_types[e]===v.raw_expanded_types[e]&&v.full_public_types[e]===v.full_expanded_types[e]&&v.full_public_types[e]===v.raw_public_types[e].trim());const order=typeof v.argument_order[e]==="string"?v.argument_order[e].trim().split(/\s+/):v.argument_order[e];ok("full caller vector "+e,eq(order,t.argument_order[e])&&order.length===t.explicit_argument_counts[e]&&v.explicit_argument_counts[e]===order.length);}}
 ok("literal141 actual provider pin",eq(S.provider_union_pin,H(F.runtime_union))&&union.providers.length===141);
 ok("exact141 object identities",Object.keys(S.expectedOldObjects).length===141&&union.providers.every(p=>eq(S.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256})));
 ok("stage body remains current literal",eq(S.native_stage_pin,H(F.runtime_stage))&&F.runtime_controller.includes(F.runtime_stage));
 ok("only five freeze fields",eq(S.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 const names=F.runtime_workflow.match(/^name: (.+)$/m);ok("actual workflow name",names&&S.expected_workflow_name===names[1]);
 ok("actual job name",F.runtime_workflow.includes("\n  "+S.expected_job_name+":\n"));
 const steps=[...F.runtime_workflow.matchAll(/^      - name: (.+)$/gm)].map(m=>m[1]);ok("all actual workflow step names",eq(Object.values(S.expected_step_names),steps));
 ok("literal generic parser limits",eq(S.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
 const staticPin=source.match(/^const NEXT_EIGHT_SELECTED_HISTORY_STATIC_PIN = (.+);$/m),genericPin=source.match(/^const NEXT_EIGHT_SELECTED_HISTORY_BASELINE_PIN = (.+);$/m);
 ok("embedded full static pin",staticPin&&eq(JSON.parse(staticPin[1]),H(F.current_static))&&eq(D.static_pin,H(F.current_static)));
 ok("embedded literal generic pin",genericPin&&eq(JSON.parse(genericPin[1]),D.generic_pin));
 ok("current whole parser pin",eq(D.parser_pin,H(source)));
 ok("actual core and tree binding",A.actual_source_commit===I.current_commit&&A.actual_source_tree===I.current_meta.tree.sha&&eq(A.actual_source_parents,I.current_meta.parents.map(x=>x.sha)));
 ok("actual binding sole parent",I.binding_meta.parents.length===1&&I.binding_meta.parents[0].sha===I.current_commit);
 ok("author whole readback pins",A.whole_readback_files.length===8&&A.whole_readback_files.every(x=>{const n=I.author_file_names[x.path];return n&&eq(H(F[n]),{bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});}));
 const RB=JSON.parse(F.runtime_binding),SI=JSON.parse(F.input_refs);
 ok("bound current runtime authority",RB.source_commit===I.runtime_core&&RB.controller.git_blob===H(F.runtime_controller).git_blob&&eq(RB.targets,scope.targets)&&eq(RB.scope,{new_modules:8,new_endpoints:19,new_native_stages:24,retained_providers:141,prospective_project_nodes:149,project_edges:294}));
 ok("current supplier declaration source",SI.runtime_core===I.runtime_core&&SI.runtime_binding===I.runtime_binding&&SI.runtime_prefix===I.runtime_prefix&&SI.baseline_parser.commit===I.baseline_commit&&SI.baseline_parser.git_blob===H(prior).git_blob&&SI.baseline_static.git_blob===H(F.baseline_static).git_blob&&SI.baseline_review.git_blob===H(F.baseline_review).git_blob);
 ok("no invocation claimed",A.source_parser_invocations===0&&A.actual_native_status==="NOT_STARTED"&&A.actual_original_status==="NOT_REQUESTED"&&A.actual_parser_status==="NOT_INVOKED");
 ok("no stale current6 wrapper identifiers",!source.slice(25151).includes("NEXT_SIX_LOW_HIGH_RETURN")&&!source.slice(25151).includes("verifyNextSixLowHighReturnNativeTranscript")&&!source.slice(25151).includes("p196-next-six-low-high-return-union141"));
 ok("fail-closed authority retained",source.includes("const verifiedNames = valid ? base.verified_accepted_modules : [];")&&source.includes("const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];"));
 ok("same literal external authority boundary",source.includes("received_carrier:null")&&source.includes("retained_provider_count:141, provider_retention_performed:false")&&source.includes("Root owns the external original-acquisition/parser latch."));
 return {schema:"p196-next-eight-parser-distinct-source-checks-v1",checks_passed:out.filter(x=>x.passed).length,checks_failed:out.filter(x=>!x.passed).length,checks:out,operations:{parser_source_evaluations:0,parser_invocations:0,synthetic_parser_invocations:0,baseline_parser_invocations:0,original_requests:0,archive_requests:0,opaque_body_reads:0,native_processes:0,accepted_proof_replays:0,candidate_source_mutations:0},qualification:"Only current source strings, complete immutable ordinary inputs and exact delta/interface bindings were checked. The parser module and all original/synthetic transcript paths remain unevaluated."};
}
module.exports={check};
