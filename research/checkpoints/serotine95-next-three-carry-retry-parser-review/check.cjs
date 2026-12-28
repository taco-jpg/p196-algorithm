"use strict";
function reviewParserRebind(I,H){
 const checks=[],C=(name,p)=>checks.push({name,pass:!!p}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const A=JSON.parse(I.current["PARSER_ADAPTATION.json"].content),K=JSON.parse(I.current["PARSER_CONTRACT.json"].content),S=JSON.parse(I.current["STATIC_INPUTS.json"].content),O=JSON.parse(I.baseline["STATIC_INPUTS.json"].content),p=I.current["native_transcript_parser.cjs"].content,op=I.baseline["native_transcript_parser.cjs"].content;
 C("actual parser core",I.core.sha==="ca825fcfa09b6004d63b276fbcad56e33ca67b6d"&&I.core.parents.length===1&&I.core.parents[0].sha===I.runtime_final.sha);
 C("actual runtime source",K.current_native_source===I.runtime.sha&&S.source_core===I.runtime.sha&&K.current_runtime_binding===I.runtime_binding.sha&&I.runtime_binding.parents[0].sha===I.runtime.sha);
 C("runtime author final",K.source_parent===I.runtime_final.sha&&K.current_runtime_author_final===I.runtime_final.sha);
 for(const[n,r]of Object.entries(I.current))C("whole current:"+n,H(r.content).git_blob===r.sha);
 C("parser pin",pin(H(p),K.parser_pin));C("static pin",pin(H(I.current["STATIC_INPUTS.json"].content),K.static_packet_pin));
 C("two wrapper frames",A.parser_frames.length===2);let q=op;for(const f of A.parser_frames){C("frame:"+f.id,q.split(f.before).length-1===1&&f.count===1);q=q.replace(f.before,f.after);}C("full parser forward",q===p);for(const f of [...A.parser_frames].reverse())q=q.replace(f.after,f.before);C("full parser inverse",q===op);
 C("generic25151 literal",A.generic_prefix_bytes===25151&&p.slice(0,25151)===op.slice(0,25151)&&pin(H(p.slice(0,25151)),A.generic_prefix_pin));
 C("three static fields",same(A.static_fields.map(f=>f.field),["source_core","controller_pin","scope_template"]));const x=JSON.parse(JSON.stringify(O));for(const f of A.static_fields){C("old field:"+f.field,same(x[f.field],f.before));x[f.field]=f.after;}C("full static forward",same(x,S));for(const f of [...A.static_fields].reverse())x[f.field]=f.before;C("full static inverse",same(x,O));
 C("scope current",same(S.scope_template,I.runtime_scope));C("controller current",pin(S.controller_pin,H(I.runtime_controller)));
 for(const n of["fullTypes","expectedOldObjects","expectedCheckerSha256","native_stage_pin","fixed_counts","expected_workflow_path","expected_job_name","expected_step_names","freeze_fields","expected_workflow_name","transport_member","parser_limits"])C("retained:"+n,same(S[n],O[n]));
 C("fixed counts",same(K.fixed_counts,{modules:3,endpoints:14,native_stages:9,retained_providers:124,prospective_modules:127}));
 for(const n of["hash_runtime.cjs","run_parser.mjs","ACTUAL_INPUT_TEMPLATE.json"])C("literal:"+n,I.current[n].content===I.baseline[n].content);
 const T=JSON.parse(I.current["ACTUAL_INPUT_TEMPLATE.json"].content),nulls=x=>x===null||x&&typeof x==="object"&&Object.values(x).every(nulls);C("future actual null",Object.entries(T).filter(([k])=>k!=="schema").every(([,v])=>nulls(v)));
 C("prior actual closed",K.prior_original_closed.run_id===52279933600&&K.prior_original_closed.job_id===161677444202&&K.prior_original_closed.log_closed===1&&K.prior_original_closed.parser_closed===1&&K.prior_original_closed.accepted===0);
 C("zero current entry invocations",K.current_actual_original_invocations===0&&K.current_synthetic_parser_invocations===0&&A.current_actual_parser_invocations===0&&A.current_synthetic_parser_invocations===0);
 C("old412 not replayed",K.old412_synthetic_suite_replayed===false&&A.old412_synthetic_suite_replayed===false);
 C("actual entry preserved",K.invocation==="verifyNextThreeNativeTranscript(actualInput, completeStaticText, evidenceUtilities)"&&p.includes("function verifyNextThreeNativeTranscript("));
 return {schema:"p196-root-current-parser-rebind-review-v1",status:checks.every(x=>x.pass)?"PARSER_SOURCE_PASS_NATIVE_PENDING":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,actual_parser_invocations:0,synthetic_parser_invocations:0,qualification:"Exact identity derivative only; no parser entry point, old suite, native proof or original is executed."};
}
module.exports={reviewParserRebind};
