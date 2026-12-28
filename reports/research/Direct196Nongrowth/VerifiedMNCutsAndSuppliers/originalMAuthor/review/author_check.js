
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
same("full8-audit-result",norm(as.returnType),norm(sig.returnType));
same("imports",S.match(/^import .+$/gm),I.build.imports.map(x=>"import "+x));
same("audit-import",A.match(/^import .+$/gm),["import "+I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+I.build.new_name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+I.build.new_name]);
check("no-proof-placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
const oc=chainParts(P,"ActualFirstJNongrowingLChain"),nc=chainParts(S,"ActualFirstJGrowingMChain");
same("SAME14",nc.witnesses,I.constructor.witnesses);
same("same-outer-witnesses",nc.witnesses,oc.witnesses);
same("old65",oc.fields.length,65);same("new66",nc.fields.length,66);
same("all65-fields-literal",nc.fields.slice(0,65),oc.fields);
same("only-new-field",norm(nc.fields[65]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
const recovered=I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJGrowingMChain","def ActualFirstJNongrowingLChain")+I.old_chain.slice(I.old_chain.trimEnd().length);
same("whole-chain-inverse",recovered,I.old_chain);
const oldImp=splitTop(unwrap(oc.fields[64]),"→"),newImp=splitTop(unwrap(nc.fields[65]),"→");
same("one-conditional",[oldImp.length,newImp.length],[2,2]);
same("first-I-condition",norm(newImp[0]),"wordPrefix(columnSumyP)5=[13,7,8,2,9]");
same("same-first-I-condition",norm(newImp[0]),norm(oldImp[0]));
const oldKL=chainParts("def temp : Prop := "+oldImp[1]+"\n","temp"),newKLM=chainParts("def temp : Prop := "+newImp[1]+"\n","temp");
same("old-four-conditional-witnesses",oldKL.witnesses,["k","C","l","D"]);
same("new-six-conditional-witnesses",newKLM.witnesses,["k","C","l","D","m","E"]);
same("old20-joint-facts",oldKL.fields.length,20);
same("new30-joint-facts",newKLM.fields.length,30);
same("all20-KL-facts-literal",newKLM.fields.slice(0,20),oldKL.fields);
same("M-ten-facts",newKLM.fields.slice(20).map(norm),I.M_fields.map(norm));
const ss=U.signature(I.bodies.supplier,"numeric196_L_has_growing_M");
same("supplier7-names",ss.names,["t","ht","d","L","hd","hL","hTarget"]);
same("supplier7-groups",ss.groups.map(norm),I.supplier_groups.map(norm));
const sb=splitTop(ss.returnType,",");
same("supplier-existential",norm(sb[0]),"∃eN");
const sf=splitTop(sb[1],"∧");
same("supplier-nine-facts",sf.length,9);
function mapped(s){return s.replace(/\b(d|L|e|N)\b/g,x=>({d:"l",L:"D",e:"m",N:"E"}[x])).replace(/\bsurvivingLMPairs\b/g,"Direct196Nongrowth.FirstJSixColumnImmediateMCuts.survivingLMPairs");}
for(let i=1;i<9;i++)same("new-M-supplier-field:"+i,norm(newKLM.fields[20+i]),norm(mapped(sf[i])));
same("M-canonical-clock",norm(newKLM.fields[20]),"Canonical(orbit196((t-6)-10))mE");
same("derived-width23",norm(newKLM.fields[29]),"23≤E");
same("private-full3",U.signature(S,"surviving_L_target").names,["p","q","h"]);
same("private-header",norm(U.signature(S,"surviving_L_target").header),norm(I.helper_header));
same("private-body-literal",U.decl(S,"surviving_L_target").trim(),I.helper.trim());
same("public-proof-literal",S.slice(sig.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),I.build.proof.trim());
has("whole-parent-open",I.build.proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-rebuild",I.build.proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-open",I.build.proof,"obtain ⟨"+I.constructor.witnesses.concat(I.constructor.old_fields).join(", ")+"⟩ :=");
has("same14-close",I.build.proof,"exact ⟨"+I.constructor.witnesses.concat(I.constructor.fields).join(", ")+"⟩");
for(let i=0;i<65;i++)same("retained-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("new-only-name",I.constructor.fields[65],"hFirstM");
same("old-joint24-ledger",I.retained_joint_tuple,["k","C","l","D","hk","hC6","hKWidth","hKCols","hKPred","hKPair","hKOuter","hKGrow","hCWidth","hC24","hlAt","hD6","hLWidth","hLCols","hLPred","hLPair","hLOuter","hLZero","hDWidth","hD24"]);
has("same-KL-open",I.build.proof,"obtain ⟨"+I.retained_joint_tuple.join(", ")+"⟩ := hFirstL hFirst");
has("M-supplier-output-tuple",I.build.proof,"obtain ⟨m,E,hm,hE6,hNewMWidth,hNewMCols,hNewMPred,hNewMPair,hNewMOuter,hNewMGrow,hEWidth⟩ :=");
has("same-KLM-close",I.build.proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
same("joint-six-plus-thirty",I.combined_tuple.length,36);
for(const c of I.calls)call(c.id,I.build.proof,c.token,c.ordinal,c.arguments,c.result);
same("source-call-count",calls.length,5);
same("source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("audit-all8",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("helper-same-pair",I.helper,"(List.all_eq_true.mp hc) (p,q) h");
has("helper-finite-list",I.helper,"FirstJSixColumnActualLSupplier.survivingKLPairs.all");
const kl=U.decl(I.bodies.L_supplier,"survivingKLPairs"),ts=U.decl(I.bodies.M_cuts,"twoLTargets");
for(let i=0;i<I.KL_pairs.length;i++){
 const [k,l]=I.KL_pairs[i];
 has("literal-KL-pair:"+i,kl,"("+JSON.stringify(k)+","+JSON.stringify(l)+")");
 check("L-target-coverage:"+i,I.L_targets.some(t=>eq(t,l)));
}
same("exact-KL-data",I.KL_pairs,[
 [[15,7,6,4,9,17],[7,13,12,11,14,8]],
 [[15,7,6,4,9,18],[7,13,12,11,14,8]],
 [[15,7,6,4,9,9],[7,13,12,11,14,9]]
]);
same("exact-twoL-data",I.L_targets,[[7,13,12,11,14,8],[7,13,12,11,14,9]]);
same("literal-twoL-declaration",norm(ts),norm("def twoLTargets : List Word := "+JSON.stringify(I.L_targets)));
has("same-L-canonical",oldKL.fields[10],"Canonical (orbit 196 ((t-6)-9)) l D");
has("retained-L-width",oldKL.fields[19],"24≤D");
has("clock-proof",I.build.proof,"have hClock : ((t-6)-9)-1=(t-6)-10 := by omega");
has("clock-transport",I.build.proof,"simpa only [hClock] using hm");
has("age-from-CommonFrame",I.build.proof,"have hTime : 56≤(t-6)-9 := by have hTime0 := hCommon.1 omega");
has("common-age110",U.decl(I.bodies.common_frame,"CommonFrame"),"110 ≤ T");
has("width7-derived",I.build.proof,"have hRoom : 7≤D := by omega");
has("width23-derived",I.build.proof,"have hE23 : 23≤E := by omega");
same("Nat-clock-offset",I.arithmetic.clock_addends.reduce((a,b)=>a+b,0),10);
check("all-Nat-age",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.L_offset>=I.arithmetic.supplier_min);
check("all-Nat-room",I.arithmetic.L_width_min>=7);
same("width-successor",I.arithmetic.width_relation,"E+1=D");
same("width-successor-bound",I.arithmetic.M_width_min+1,I.arithmetic.L_width_min);
check("no-global-new-witness",!nc.witnesses.includes("k")&&!nc.witnesses.includes("l")&&!nc.witnesses.includes("m"));
check("no-resampled-canonical",!I.build.proof.includes("canonical_exists"));
check("no-inverse",!I.build.proof.includes("fastPrefixPredecessors"));
same("only-new-carry",I.M_fields.filter(s=>/\bcarry\b/.test(s)),["carry (columnSum m E) E = 1"]);
same("one-build",I.accounting.builds,1);
same("source-edits",I.accounting.source_changes,0);
same("audit-edits",I.accounting.audit_changes,0);
same("before-comparison",I.accounting.author_comparisons_before_save,0);
same("native-executions",I.accounting.native,0);
same("inverse-executions",I.accounting.inverse,0);
same("old-proof-replay",I.accounting.old_proof_replays,0);
same("claim-owner",I.claim.owner,"Root370");
same("claim-task",I.claim.task,"p196-root370-original8-growing-M-attachment");
findings.push(
{id:"F1",finding:"All original8 callers and the entire36ee parent result remain unchanged."},
{id:"F2",finding:"The SAME14 outer witnesses and65 fields are retained literally. Field66 is the only addition."},
{id:"F3",finding:"The first-I condition remains conclusion-side; the two other arms acquire no global K/L/M existence premise."},
{id:"F4",finding:"The new proof opens the exact parent hFirstL tuple. Its same k,C,l,D and all20 joint K/L facts are preserved."},
{id:"F5",finding:"The three saved K/L pairs supply twoLTargets by static three-pair membership. No inverse or rank computation is performed."},
{id:"F6",finding:"The full7 actual M supplier receives the SAME l,D,canonical proof and clock(t-6)-9. CommonFrame110 and retainedD>=24 supply age56 and width7."},
{id:"F7",finding:"All nine M supplier facts are retained. The only clock normalization is((t-6)-9)-1=(t-6)-10."},
{id:"F8",finding:"The new conditional retains the complete J/K, K/L and L/M pair memberships and every SAME successor map."},
{id:"F9",finding:"The M outer coefficient16 and terminal carry1 are supplier conclusions; E+1=D and D>=24 implyE>=23."},
{id:"F10",finding:"The conditional now has six witnesses and30 facts: the old20 followed by10 M facts. The outer tuple remains14 witnesses."},
{id:"F11",finding:"Five new typed applications contain28 operands. The imported audit applies all8 original callers and exactly matches the source type."},
{id:"F12",finding:"Parent346 and the generic M proof are reused without execution. Root reports M/native THREEPASS; this author comparison is source-only."},
{id:"F13",finding:"One source build and one frozen author comparison preserve the first source/audit. Preexecution abort and separate receipt-reader issue do not constitute a native attempt."},
{id:"F14",finding:"No old proof, rank induction, inverse, native action or unused M optimization is executed. No following reflected carry is assigned."}
);
return{schema:"support388-original8-first-J-actual-M-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:65,current_fields:66,conditional_witnesses:6,conditional_fields:30,retained_KL_fields:20,new_M_fields:10,source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,old_proof_replays:0},qualification:I.qualification,claim:I.claim};
};
