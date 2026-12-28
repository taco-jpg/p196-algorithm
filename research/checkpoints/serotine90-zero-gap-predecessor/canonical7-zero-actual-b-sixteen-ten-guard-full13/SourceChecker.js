function checkActualQ10(z,parseArgs){
const o=[],ck=(name,pass)=>o.push({name,pass:Boolean(pass)});
function pub(t,marker){const a=t.indexOf(marker)+marker.length,b=t.indexOf(":= by\n",a);if(a<marker.length||b<0)throw Error("Missing public boundary");return{type:t.slice(a,b),proof:t.slice(b+6,t.indexOf("\n#print",b))};}
const S=pub(z.source,"theorem "+z.endpoint),A=pub(z.audit,"\nexample"),P=pub(z.old,"theorem actual_high_seventeen_zero_b_sixteen_fifteen_excluded");
const oldArm="q 11=11 → d 13=16 → q 13≠15",newArm="q 11=11 → d 13=16 → q 13=10";
ck("Original13 header, arrows and SAME let rows literal",P.type.split(oldArm)[0]===S.type.split(newArm)[0]&&P.type.split(oldArm).length===2&&S.type.split(newArm).length===2);
ck("Only selected branch10 and exact new full conclusion",S.type===z.type);
ck("Complete literal imported type",A.type===S.type);
const marker="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenFifteenObstruction.three_growing_zero_following_b_sixteen_fifteen_impossible";
const oldCall=P.proof.slice(P.proof.indexOf(marker)).trim(),oldArgs=parseArgs(oldCall).slice(1),newArgs=parseArgs(z.call).slice(1);
ck("Exactly60 raw operands",newArgs.length===60&&oldArgs.length===60);
ck("First59 operands literal",JSON.stringify(newArgs.slice(0,59))===JSON.stringify(oldArgs.slice(0,59)));
ck("Only branch witness operand changes",oldArgs[59]==="hQFifteen"&&newArgs[59]==="hQTen");
ck("Raw60 current callee",parseArgs(z.call)[0]==="P196.Direct196Nongrowth.ThreeGrowingZeroFollowingBSixteenTenNext.three_growing_zero_following_b_sixteen_ten_next");
ck("Copied whole frame",S.proof.includes(z.map.copied_frame.body)&&P.proof.includes(z.map.copied_frame.body));
ck("Six existing helpers only",z.map.copied_helpers.length===6&&(z.source.match(/^private theorem /gm)||[]).length===6);
for(const h of z.map.copied_helpers)ck("Literal helper "+h.name,z.source.includes(h.body)&&z.helperDonor.includes(h.body));
ck("Exact raw result specialization",z.map.instantiated_raw_conclusion===z.map.raw_conclusion.replace(/\bf\b/g,"ff").replace(/\bL\b/g,"W").replace(/\bi\b/g,"10")&&S.type.includes("("+z.map.instantiated_raw_conclusion+") ∧ q 14=0 ∧ s 14=1"));
ck("Actual guard14 from existing room",S.proof.includes("scalar_actual_guards_fourteen_fifteen W hRoom12")&&S.proof.includes("have hGuard14 := hGuards 14 hGuardRoom14")&&S.proof.includes("rw [hMirror14] at hGuard14"));
ck("SAME guard14 carry ports",S.proof.includes("(carry s 14+backCarry s (N+1) 15)\n    (carry v 14+backCarry v (N+1) 15) at hGuard14"));
ck("Exact guard projections",S.proof.includes("⟨_hWhole,_hValues,_hQS,_hV,_hLow,_hBack,_hExtra,_hFree,\n      hGuardQ,hGuardS,_hGuardR⟩"));
ck("Only two new guard applications",S.proof.includes("have hQZero : q 14=0 := hGuardQ.mp hGuard14")&&S.proof.includes("have hSOne : s 14=1 := hGuardS.mp hGuard14"));
ck("Whole raw result retained in proof",S.proof.includes("exact ⟨hResult,hQZero,hSOne⟩"));
const auditTokens=parseArgs(A.proof.slice(A.proof.indexOf("  exact ")+8));
ck("Explicit audit16 operands",auditTokens[0]===z.module+"."+z.endpoint&&JSON.stringify(auditTokens.slice(1))===JSON.stringify(["t","W","f","ht","hf","hRoom","hPrefix","hPal","hF7","hF8","hF9","hF10","hF11","hQEleven","hDSixteen","hQTen"]));
ck("Audit binds all concluding inputs",A.proof.includes("intro hPal hF7 hF8 hF9 hF10 hF11\n  dsimp only\n  intro hQEleven hDSixteen hQTen"));
ck("No selected placeholders/axioms/native solver",! /\b(sorry|admit|axiom|sorryAx|native_decide)\b/.test(z.source+z.audit));
ck("Public proof has no omega",! /\bomega\b/.test(S.proof));
ck("Full selected axiom selectors",z.source.includes("#print axioms "+z.module+"."+z.endpoint)&&z.audit.includes("#print axioms "+z.module+"."+z.endpoint));
ck("Exact2/2/2 creation inverse",z.inverse.pair_count===2&&z.inverse.stage_count===2&&z.inverse.positions===2);
for(const [j,s]of z.inverse.stages.entries()){const p=z.inverse.pairs[s.pair],b=z.inverse.pool[p.before.computed_git_blob].body,a=z.inverse.pool[p.after.computed_git_blob].body;ck("Creation forward"+j,b.slice(0,s.start_utf16)+s.after_text+b.slice(s.start_utf16+s.before_text.length)===a);ck("Creation reverse"+j,a.slice(0,s.start_utf16)+s.before_text+a.slice(s.start_utf16+s.after_text.length)===b);}
return o;}
