"use strict";
module.exports=function checkConditional(I,H){
const rows=[],check=(id,ok)=>rows.push({id,pass:ok===true}),eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
function canon(x){if(Array.isArray(x))return x.map(canon);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]));return x;}
const R=I.references,F=I.files,J=n=>JSON.parse(F[n]),read=n=>JSON.parse(R[n].text);
for(const [n,r] of Object.entries(R))check("whole-reference:"+n,eq(H(r.text),r.pin));
const B=read("baseline/STATIC_INPUTS.json"),base=R["baseline/native_transcript_parser.cjs"].text,D=J("PROGRAM_DELTA.json"),T=F["PARSER_TEMPLATE.cjs.in"],S=J("STATIC_DRAFT.json"),Q=J("READINESS.json"),A=J("SELECTED_SOURCE_AUTHORITY.json"),C=J("PARSER_CONTRACT.json"),inv=J("FULL_TYPE_INVENTORY.json"),intake=read("intake/SOURCE_INTAKE.json");
const generic={bytes:25151,sha256:"5bf976e42cf9ede69ad4d98a908ea1a163a062224d9beb86c333e3cd314159e5",git_blob:"30c6a501955854458c77529902222c84b7fa877c"};
check("literal-full-generic",T.slice(0,25151)===base.slice(0,25151)&&eq(H(T.slice(0,25151)),generic));
check("baseline-reviewed",read("baseline/genuine").source_commit===I.config.baseline_core&&read("baseline/genuine").status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING");
check("baseline-current-pin",eq(D.baseline,R["baseline/native_transcript_parser.cjs"].origin?{commit:I.config.baseline_core,path:I.config.baseline_prefix+"/native_transcript_parser.cjs",...R["baseline/native_transcript_parser.cjs"].pin}:null));
let out=base;
for(let i=0;i<D.frames.length;i++){const f=D.frames[i],positions=[];let at=0;while((at=out.indexOf(f.before,at))>=0){positions.push(at);at+=f.before.length;}check("frame-before:"+i,eq(H(out),f.before_pin)&&eq(positions,f.positions)&&positions.length===f.count);out=out.split(f.before).join(f.after);check("frame-after:"+i,eq(H(out),f.after_pin));}
check("complete-forward",out===T&&eq(H(T),D.after));
for(let i=D.frames.length-1;i>=0;i--){const f=D.frames[i],positions=f.positions.map((p,k)=>p+k*(f.after.length-f.before.length));let exact=true;for(let k=positions.length-1;k>=0;k--){const p=positions[k];exact=exact&&out.slice(p,p+f.after.length)===f.after;out=out.slice(0,p)+f.before+out.slice(p+f.after.length);}check("position-inverse:"+i,exact&&eq(H(out),f.before_pin));}
check("complete-inverse",out===base);check("bounded-delta",D.frames.length===10&&D.frames.reduce((n,f)=>n+f.count,0)===20);
check("exact-template-slots",(T.match(/__ACTUAL_RUNTIME_CORE_PENDING__/g)||[]).length===1&&(T.match(/__ACTUAL_STATIC_PACKET_PIN_PENDING__/g)||[]).length===1);
check("new-wrapper-export",T.includes("function verifyNextTwoReturnFrontierNativeTranscript(")&&T.includes("  verifyNextTwoReturnFrontierNativeTranscript,"));
for(const fragment of ["static_packet_complete_pin","only_five_activation_fields_changed","actual_terminal_pin","saved_original_commit_and_tree","native_events_require_completed_preflight_and_restoration","failed_stage_requires_failed_native_step","acceptance_assurance","custody_assurance","one_shot_assurance"])check("literal-wrapper-guard:"+fragment,T.includes(fragment)&&base.includes(fragment));
const counts={modules:2,endpoints:3,native_stages:6,retained_providers:138,prospective_modules:140};check("scope-exact",eq(S.fixed_counts,counts)&&eq(Q.scope,counts)&&eq(C.scope,counts));
check("current-static-schema",S.schema==="p196-next-two-return-frontier-union138-parser-static-v1");
check("pending-runtime",S.source_core===null&&S.controller_pin===null&&S.scope_template===null&&S.provider_union_pin===null&&S.expected_workflow_name===null&&S.expected_step_names===null);
check("pending-custody",Q.actual_receiving_descriptor===null&&Q.actual_receiving_admission===null&&Q.current_runtime_core===null&&Q.activation_ready===false&&!Q.additional_received_custody_claimed);
check("pending-contract",C.runtime_core===null&&C.parser_core===null&&C.actual_future_identity===null&&C.current_custody_descriptor===null&&C.current_custody_admission===null);
check("candidate-qualified",Q.bound_retained_provider_count===133&&Q.candidate_retained_provider_count===138&&Q.parser_template_only===true&&Q.status==="BLOCKED_ACTUAL_RUNTIME_AND_RECEIVED138_BINDING_PENDING");
check("exact-intake",A.source_intake.commit===I.config.intake&&eq(A.targets,intake.targets)&&eq(A.source_refs,intake.source_refs)&&eq(A.inventory_pin,H(F["FULL_TYPE_INVENTORY.json"])));
check("inventory-copy",F["FULL_TYPE_INVENTORY.json"]===R["intake/FULL_TYPE_INVENTORY.json"].text&&eq(S.fullTypes,inv)&&inv.new_module_count===2&&inv.new_endpoint_count===3&&inv.modules.length===2);
const names=["P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection"];
check("exact-target-order",eq(A.targets.map(t=>t.module),names)&&eq(inv.modules.map(t=>t.module),names)&&eq(B.fullTypes.modules.slice(-2).map(t=>t.module),names));
const pair=read("pending-receiving/CASE.json"),result=read("native-result/ACTUAL_PARSER_RESULT.json");
check("authentic-partial-result",result.transcript_valid===true&&result.accepted_module_count===5&&result.accepted_endpoint_count===13&&result.checks_failed===0&&!result.full_cohort_native_acceptance&&result.native_stage_count===16);
check("candidate133-literal",Object.keys(B.expectedOldObjects).length===133&&eq(B.expectedOldObjects,result.complete_expected_old_objects));
const expected={...B.expectedOldObjects,...Object.fromEntries(pair.providers.map(p=>[p.module,p.object]))};
check("exact-candidate138",pair.providers.length===5&&Object.keys(expected).length===138&&eq(expected,S.expectedOldObjects)&&eq(Q.additional_accepted_modules,pair.providers.map(p=>p.module)));
for(const p of pair.providers){const a=result.accepted.find(a=>a.module===p.module);check("accepted-object:"+p.module,!!a&&eq(a.object,p.object)&&!Object.hasOwn(B.expectedOldObjects,p.module));}
for(const name of names)check("new-target-not-retained:"+name,!Object.hasOwn(expected,name));
let endpoints=0,rawSizes=[];const available=new Set(Object.keys(expected));
for(let i=0;i<names.length;i++){
 const target=A.targets[i],m=inv.modules[i],short=names[i].split(".").pop(),api=read("current/"+short+":api"),g=read("current/"+short+":genuine"),source=R["current/"+short+":source"],audit=R["current/"+short+":audit"];
 check("target-source-pin:"+i,target.source_bytes===source.pin.bytes&&target.source_sha256===source.pin.sha256&&target.source_git_blob===source.pin.git_blob);
 check("target-audit-pin:"+i,target.audit_bytes===audit.pin.bytes&&target.audit_sha256===audit.pin.sha256&&target.audit_git_blob===audit.pin.git_blob);
 check("current-origins:"+i,api.source_origin===target.source_origin_commit&&g.source_origin===target.source_origin_commit&&api.audit_origin===target.audit_origin_commit&&g.audit_origin===target.audit_origin_commit);
 check("current-review:"+i,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.explicit_imported_types===target.endpoints.length&&eq(g.endpoints,target.endpoints)&&eq(H(R["current/"+short+":genuine"].text),{bytes:target.original_source_review.bytes,sha256:target.original_source_review.sha256,git_blob:target.original_source_review.git_blob}));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"]){
  check("full-map:"+i+":"+k,eq(m[k],api[k])&&eq(m[k],g[k])&&eq(m[k],B.fullTypes.modules[i+5][k]));
 }
 check("same-endpoint-order:"+i,eq(m.endpoints,target.endpoints)&&eq(m.endpoints,api.endpoints));
 const imports=source.text.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
 check("literal-imports:"+i,eq(imports,target.imports));for(const dep of target.imports.filter(x=>x.startsWith("P196.")))check("topological-import:"+i+":"+dep,available.has(dep));
 for(const ep of m.endpoints){endpoints++;const raw=m.raw_public_types[ep];rawSizes.push(H(raw).bytes);check("raw-expanded:"+ep,raw===m.raw_expanded_types[ep]);check("trimmed-types:"+ep,raw.trim()===m.full_public_types[ep]&&m.full_public_types[ep]===m.full_expanded_types[ep]);check("nine-callers:"+ep,m.explicit_argument_counts[ep]===9&&eq(m.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"]));}
 available.add(target.module);
}
check("three-complete-raw-types",endpoints===3&&eq(rawSizes,[1168,3326,3338]));
check("current-source-pair",A.targets[0].source_origin_commit==="51b318898955a6b7dc3fa2120e7524733304c152"&&A.targets[1].source_origin_commit==="a3244313477ae5c1d2e09c22031979ffada11348");
check("current-genuine-pair",A.targets[0].original_source_review.commit==="9bf6766a1ffa5482ae0b260b58b3d370bd892ebc"&&A.targets[1].original_source_review.commit==="714fba11d6fb7b4ad57551b7dd97e692f8f0ab25");
const input=J("ORIGINAL_INPUT_TEMPLATE.json");check("fresh-input-schema",input.schema==="p196-next-two-return-frontier-union138-original-input-v1");check("no-future-input",input.log===null&&input.terminalPin===null&&input.terminalOrigin===null&&input.terminalCommit===null&&input.originalMetadata===null&&input.scope===null&&Object.values(input.identity).every(x=>x===null));
check("only-literal-stable-protocol",eq(S.freeze_fields,B.freeze_fields)&&eq(S.native_stage_pin,B.native_stage_pin)&&eq(S.parser_limits,B.parser_limits)&&S.expectedCheckerSha256===B.expectedCheckerSha256&&S.transport_member===B.transport_member);
check("terminal-pin-two-key-contract",eq(C.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&C.input_fields.terminalPin.git_blob_permitted===false);
check("current-authorship",C.parser_author==="Native117 /root/native117_retry"&&C.baseline.source_author==="Native117 /root/native117_retry"&&C.runtime_author==="Serotine134 /root/verification_access");
check("ancestor-provenance-correction",C.baseline.ancestor_attribution_correction.actual_author==="Serotine95 /root");
check("closed-old-original",C.prior_original_closed.run_id===52400079200&&C.prior_original_closed.status==="CLOSED"&&C.prior_original_closed.original===1&&C.prior_original_closed.wrapper===1&&C.prior_original_closed.generic===1);
check("source-only-boundary",!C.boundary.independent_current_review&&!C.boundary.activation_ready&&Object.entries(C.boundary).filter(([k])=>/invocations|requests|mutations|reads/.test(k)).every(([,v])=>v===0));
check("actual-assembly-required",F["assemble_parser.cjs"].includes("Actual complete runtime bindings required")&&F["assemble_parser.cjs"].includes("Actual138 object map required")&&F["assemble_parser.cjs"].includes("Actual current runtime core required"));
const failed=rows.filter(r=>!r.pass);return{schema:"p196-native117-two-parser-conditional-checks-v1",checks_passed:rows.length-failed.length,checks_failed:failed.length,failed,checks:rows,generic_pin:generic,program_frames:D.frames.length,program_occurrences:D.total_occurrences,current_full_type_bytes:rawSizes,candidate_old_objects:138,received_custody_claim:false,parser_function_evaluations:0,old_suites:0,originals:0,archives:0,native_processes:0};
};
