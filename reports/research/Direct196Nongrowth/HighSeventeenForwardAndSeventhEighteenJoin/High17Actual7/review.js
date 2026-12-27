function reviewHigh17Actual(input){
 const {H,U}=new Function(input.engine+input.parser+"return {H,U};")();
 const cs=[];const ok=(p,n)=>{if(!p)throw Error(n);cs.push({name:n,pass:true});};
 for(const x of input.files)U.exactPin(x.raw,x.pin,x.role);
 const src=input.files.find(x=>x.role==="source").raw,audit=input.files.find(x=>x.role==="audit").raw;
 const generic=input.files.find(x=>x.role==="physical").raw,old=input.files.find(x=>x.role==="transport_parent").raw;
 const meta=JSON.parse(input.files.find(x=>x.role==="metadata").raw);
 const s=U.signature(src,"actual_high_seventeen_zero_guard_profiles");
 ok(JSON.stringify(s.names)===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix"]),"all-seven-canonical-callers");
 ok(meta.endpoints[0].header===s.header,"complete-public-header");
 ok(audit.includes("actual_high_seventeen_zero_guard_profiles t W f ht hf hRoom hPrefix"),"full-imported-application");
 ok(s.returnType.includes("Palindrome (orbit 196 (t+7)) →"),"original-future-palindrome");
 ok(s.returnType.includes("columnSum f W 7=17 → columnSum f W 8=0 →"),"high17-zero-conclusion-side");
 ok(s.returnType.includes("iterPairs ff W 7=(N+1,s)"),"whole-same-iterate-pair");
 for(const n of["nongrowing_columns_congr","actual_seven_step_guards"])ok(src.includes(U.decl(old,n)),"literal-complete-transport-"+n);
 ok(src.includes("NormalizationBridge.canonical_admissible"),"canonical-source-to-admissibility");
 ok(src.includes("(columnSum f W) W hAdm hRoom hPrefix hF7 hF8"),"all-seven-physical-inputs");
 ok(src.includes("actual_seven_step_guards t W f s ht hf hSameActual"),"same-actual-guard-transport");
 ok(src.includes("hSNg hVNg hWNg hPal"),"same-three-nongrowth-clocks");
 ok(src.includes("hRestrict (hGuards 7 (by omega)) (hGuards 8 (by omega))"),"guards-at-both-required-positions");
 ok(U.signature(generic,"high_seventeen_zero_forward_guard_profiles").returnType.includes("iterPairs f L 7=(N+1,s)"),"current-strengthened-generic-bound");
 ok(src.includes("hSame,hS,hSNg,hVNg,hWNg,hD7,hD8,hU7,hR7,hQ7,hS7,hSLow7,hSLow8,hS8,hPorts"),"all-forward-fields-retained");
 ok(!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(src.replace(/^#print axioms.*$/gm,"")),"no-proof-escape");
 ok((src.match(/^theorem /gm)||[]).length===1,"one-public-canonical-endpoint");
 return {schema:"p196-high17-actual-guard-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:cs.length,findings:6,checks_detail:cs,source:H.textPin(src),audit:H.textPin(audit),complete_public_header:s.header,explicit_inputs:s.names,findings_detail:["All seven canonical callers are explicit.","The original future palindrome supplies the two actual guards.","The exact seventh-iterate pair binds the function as well as width.","All three nongrowth clocks are transported unchanged.","Both private transport proofs are literal prior bodies.","No native compilation or global P196 conclusion is claimed."],native:0,original_intake:0,source_changes_after_build:0};
}