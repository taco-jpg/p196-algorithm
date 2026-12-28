
return function(I){
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")(),checks=[],findings=[],calls=[];
const norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(id,c,detail=null){checks.push({id,pass:!!c,...(detail===null?{}:{detail})});if(!c)throw Object.assign(new Error(id),{checks,findings});}
function same(id,a,b){check(id,eq(a,b),eq(a,b)?null:{actual:a,expected:b});}
function has(id,s,v){check(id,norm(s).includes(norm(v)));}
function splitTop(s,sep){const out=[],stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};let start=0;for(let i=0;i<s.length;i++){const c=s[i];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==close[c])throw Error("unbalanced split");}else if(!stack.length&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}out.push(s.slice(start).trim());return out;}
function unwrap(s){s=s.trim();if(s[0]==="("){let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(!d){if(i===s.length-1)return s.slice(1,-1).trim();break;}}}return s;}
function definition(s,name){return U.decl(s,name).split(":=").slice(1).join(":=").trim();}
function chainParts(s,name){const body=definition(s,name),chunks=splitTop(body,",");if(chunks.length!==2||!chunks[0].startsWith("∃"))throw Error("chain shape");const binders=chunks[0].slice(1);const ws=U.signature("theorem temp "+binders+" : True := by trivial","temp").names;return{witnesses:ws,fields:splitTop(chunks[1],"∧")};}
function args(s,start,count){let p=start;const out=[],close={"(":")","[":"]","{":"}"};for(let i=0;i<count;i++){while(/\s/.test(s[p]||""))p++;const b=p;if(close[s[p]]){let stack=[close[s[p++]]];while(stack.length){const c=s[p++];if(close[c])stack.push(close[c]);else if(c===stack[stack.length-1])stack.pop();if(p>s.length)throw Error("argument bound");}}else{while(p<s.length&&!/\s|\)|\]|⟩/.test(s[p]))p++;}if(p===b)throw Error("argument empty");out.push(s.slice(b,p));}return out;}
function call(id,s,token,ordinal,expected,result){let p=-1,from=0;for(let i=0;i<=ordinal;i++){p=s.indexOf(token,from);if(p<0)throw Error("call absent:"+id);from=p+token.length;}const got=args(s,from,expected.length);same(id,got.map(norm),expected.map(norm));calls.push({id,callee:token,arguments:got,result});}

for(const [key,body] of Object.entries(I.bodies))same("body:"+key,H.textPin(body),I.pins[key]);
const S=I.bodies.source,A=I.bodies.audit,P=I.bodies.parent;
const sig=U.signature(S,I.build.new_name),ps=U.signature(P,I.build.old_name),as=U.signature(A,"","example");
same("original8-names",sig.names,["t","ell","W","d","e","g","hCommon","hK3"]);
same("original8-binders",sig.groups,ps.groups);
same("whole-parent-result",norm(sig.returnType),norm(ps.returnType+" ∧ "+I.build.extra_branch));
same("parent-header-literal",I.build.parent_header,ps.header);
same("full8-audit-binders",as.groups,sig.groups);
same("full8-audit-return",norm(as.returnType),norm(sig.returnType));
same("selected-imports",S.match(/^import .+$/gm),I.build.imports.map(x=>"import "+x));
same("audit-import",[...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+I.build.new_name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+I.build.new_name]);
check("no-placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
const oc=chainParts(P,"ActualFirstJGrowingKChain"),nc=chainParts(S,"ActualFirstJNongrowingLChain");
same("SAME14",nc.witnesses,I.constructor.witnesses);
same("unchanged-outer-witnesses",nc.witnesses,oc.witnesses);
same("old64",oc.fields.length,64);same("new65",nc.fields.length,65);
same("all64-fields-literal",nc.fields.slice(0,64),oc.fields);
same("new-field-only",norm(nc.fields[64]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
const recovered=I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJNongrowingLChain","def ActualFirstJGrowingKChain")+I.old_chain.slice(I.old_chain.trimEnd().length);
same("exact-chain-inverse",recovered,I.old_chain);
const oldImps=splitTop(unwrap(oc.fields[63]),"→"),newImps=splitTop(unwrap(nc.fields[64]),"→");
same("same-one-conditional",[oldImps.length,newImps.length],[2,2]);
same("first-I-antecedent",norm(newImps[0]),norm("wordPrefix (columnSum y P) 5 = [13,7,8,2,9]"));
same("same-first-I",norm(newImps[0]),norm(oldImps[0]));
const oldK=chainParts("def temp : Prop := "+oldImps[1]+"\n","temp"),newKL=chainParts("def temp : Prop := "+newImps[1]+"\n","temp");
same("old-conditional-K-pair",oldK.witnesses,["k","C"]);
same("combined-K-L-pairs",newKL.witnesses,["k","C","l","D"]);
same("oldK-ten-facts",oldK.fields.length,10);
same("combined-twenty-facts",newKL.fields.length,20);
same("K-facts-all-literal",newKL.fields.slice(0,10),oldK.fields);
same("new-L-ten-facts",newKL.fields.slice(10).map(norm),I.L_fields.map(norm));
const ss=U.signature(I.bodies.supplier,"numeric196_growing_K_has_nongrowing_L");
same("supplier7-names",ss.names,["t","ht","d","L","hd","hL","hK"]);
same("supplier7-binders",ss.groups.map(norm),I.supplier_groups.map(norm));
const sb=splitTop(ss.returnType,",");
same("supplier-existential",norm(sb[0]),"∃eN");
const sf=splitTop(sb[1],"∧");
same("supplier-nine-facts",sf.length,9);
function mapSupplier(s){return s.replace(/\b(d|L|e|N)\b/g,x=>({d:"k",L:"C",e:"l",N:"D"}[x])).replace(/\bsurvivingKLPairs\b/g,"Direct196Nongrowth.FirstJSixColumnActualLSupplier.survivingKLPairs");}
for(let i=1;i<9;i++)same("retained-L-supplier-field:"+i,norm(newKL.fields[10+i]),norm(mapSupplier(sf[i])));
same("normalized-L-canonical",norm(newKL.fields[10]),norm("Canonical (orbit 196 ((t - 6) - 9)) l D"));
same("derived-width24",norm(newKL.fields[19]),"24≤D");
same("helper-full3",U.signature(S,"surviving_K_target").names,["p","q","h"]);
same("helper-type",norm(U.signature(S,"surviving_K_target").header),norm(I.helper_header));
same("helper-body-literal",U.decl(S,"surviving_K_target").trim(),I.helper.trim());
same("proof-literal",S.slice(sig.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),I.build.proof.trim());
has("whole-parent-destructure",I.build.proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-rebuild",I.build.proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-inner-destructure",I.build.proof,"obtain ⟨"+[...I.constructor.witnesses,...I.constructor.old_fields].join(", ")+"⟩ :=");
has("same14-final-constructor",I.build.proof,"exact ⟨"+[...I.constructor.witnesses,...I.constructor.fields].join(", ")+"⟩");
for(let i=0;i<I.constructor.old_fields.length;i++)same("retained-fact-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("final-only-new-fact",I.constructor.fields[64],"hFirstL");
same("oldK-obtain-ledger",I.K_tuple,["k","C","hk","hC6","hKWidth","hKCols","hKPred","hKPair","hKOuter","hKGrow","hCWidth","hC24"]);
has("SAME-K-from-parent",I.build.proof,"obtain ⟨k, C, hk, hC6, hKWidth, hKCols, hKPred, hKPair, hKOuter, hKGrow, hCWidth, hC24⟩ := hFirstK hFirst");
has("SAME-L-supplier-output",I.build.proof,"obtain ⟨l, D, hl, hD6, hLWidth, hLCols, hLPred, hLPair, hLOuter, hLZero, hDWidth⟩ :=");
has("combined-return-tuple",I.build.proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
for(const c of I.calls)call(c.id,I.build.proof,c.token,c.ordinal,c.arguments,c.result);
same("typed-source-call-count",calls.length,5);
same("typed-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("full8-audit-application",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("K-target-helper-current-pair",I.helper,"(List.all_eq_true.mp hc) (p, q) h");
has("K-target-helper-only-finite-list",I.helper,"FirstJSixColumnImmediateKCuts.survivorPairs.all");
for(let i=0;i<I.JK_pairs.length;i++){
 const [j,k]=I.JK_pairs[i];
 has("saved-JK-pair:"+i,I.bodies.cuts,"("+JSON.stringify(j)+","+JSON.stringify(k)+")");
 check("K-target-covered:"+i,I.K_targets.some(x=>eq(x,k)));
}
for(let i=0;i<I.saved_L_rows.length;i++){
 const [k,ps]=I.saved_L_rows[i];
 has("same-L-target-row:"+i,U.decl(I.bodies.supplier,"savedRows"),"("+JSON.stringify(k)+","+JSON.stringify(ps)+")");
}
same("exact-correlated-JK-pairs",I.JK_pairs,[
 [[6,13,13,10,14,7],[15,7,6,4,9,17]],
 [[6,13,13,10,14,8],[15,7,6,4,9,18]],
 [[6,13,13,10,14,9],[15,7,6,4,9,9]]
]);
has("retained-K-width24",oldK.fields[9],"24 ≤ C");
has("SAME-K-canonical",oldK.fields[0],"Canonical (orbit 196 ((t - 6) - 8)) k C");
has("new-L-clock-identity",I.build.proof,"have hClock : ((t - 6) - 8) - 1 = (t - 6) - 9 := by omega");
has("new-canonical-clock-transport",I.build.proof,"simpa only [hClock] using hl");
has("age-derived-from-common",I.build.proof,"have hTime : 54 ≤ (t - 6) - 8 := by have hTime0 := hCommon.1 omega");
has("common110",U.decl(I.bodies.common_frame,"CommonFrame"),"110 ≤ T");
has("room-derived",I.build.proof,"have hRoom : 7 ≤ C := by omega");
has("L-width-derived",I.build.proof,"have hD24 : 24 ≤ D := by omega");
check("all-Nat-clock",I.arithmetic.clock_addends[0]+I.arithmetic.clock_addends[1]===9);
check("all-Nat-age",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.K_offset>=I.arithmetic.supplier_min);
check("width7-from24",I.arithmetic.K_width_min>=7);
check("equal-width24",I.arithmetic.K_width_min===I.arithmetic.L_width_min&&I.arithmetic.width_relation==="D=C");
check("new-pairs-stay-conditional",!nc.witnesses.includes("k")&&!nc.witnesses.includes("l"));
check("new-canonical-not-reconstructed",!I.build.proof.includes("canonical_exists"));
check("no-inverse-call",!I.build.proof.includes("fastPrefixPredecessors"));
same("build-count",I.accounting.builds,1);same("source-edits",I.accounting.source_changes,0);same("audit-edits",I.accounting.audit_changes,0);
same("author-before-freeze",I.accounting.author_comparisons_before_save,0);
same("native0",I.accounting.native,0);same("inverse0",I.accounting.inverse,0);same("old-proof-replay0",I.accounting.old_proof_replays,0);
same("claim-owner",I.claim.owner,"Root370");
same("claim-task",I.claim.task,"p196-root370-actual-first-J-nongrowing-L-original8-attachment");

findings.push(
 {id:"F1",finding:"All original8 callers and the entire9d852c parent result are retained."},
 {id:"F2",finding:"The SAME14 outer witnesses and all64 original fields remain literal. Only field65 is appended."},
 {id:"F3",finding:"The first-I condition remains conclusion-side. No global K or L existence is required for the two other arms."},
 {id:"F4",finding:"The new conditional opens the exact hFirstK witness. Its same k,C and all10 K facts are retained alongside the new l,D."},
 {id:"F5",finding:"The three old J/K pairs imply the new supplier's threeKTargets by finite static membership, without executing an inverse."},
 {id:"F6",finding:"The full7 L supplier receives k,C,hk at time(t-6)-8, not a newly selected K row. Both age54 and width7 are derived internally."},
 {id:"F7",finding:"All nine L supplier facts are preserved on l,D. Its canonical clock is normalized from((t-6)-8)-1 to(t-6)-9."},
 {id:"F8",finding:"The combined field retains both J/K and K/L pair memberships and the two SAME successor maps. Thus the full actual correlation survives."},
 {id:"F9",finding:"The new L terminal carry is0 and D=C. The additional24<=D follows from that width equality and the retained24<=C."},
 {id:"F10",finding:"The combined conditional has four witnesses and20 facts: the original K pair/10 facts followed by the L pair/10 facts. It does not alter the outer witness tuple."},
 {id:"F11",finding:"Five typed applications contain28 operands. The imported audit applies all8 original caller arguments; source and audit conclusions match exactly."},
 {id:"F12",finding:"The source-only generic L supplier remains separately reviewed and compiled by its owners. This comparison inspects only its exact interface and application."},
 {id:"F13",finding:"One source construction and one author comparison preserve the first source/audit pair. The preexecution dispatch abort is not a failed build or comparison."},
 {id:"F14",finding:"No inverse, old proof suite, rank induction, native action or M cut is performed. All unconstrained following reflected bits remain available."}
);
return{
 schema:"support388-original8-first-J-actual-L-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
 checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,
 source:H.textPin(S),audit:H.textPin(A),
 summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:64,current_fields:65,conditional_witnesses:4,conditional_fields:20,retained_K_fields:10,new_L_fields:10,source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,old_proof_replays:0},
 qualification:I.qualification,claim:I.claim
};
};
