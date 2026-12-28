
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






for(const [k,v] of Object.entries(I.bodies))same("body:"+k,H.textPin(v),I.pins[k]);
const S=I.bodies.source,A=I.bodies.audit,P=I.bodies.parent,proof=I.build.proof;
const s=U.signature(S,I.build.new_name),p=U.signature(P,I.build.old_name),a=U.signature(A,"","example");
same("original8",s.names,["t","ell","W","d","e","g","hCommon","hK3"]);
same("same8-binders",s.groups,p.groups);
same("parent-header",I.build.parent_header,p.header);
same("whole-parent-return",norm(s.returnType),norm(p.returnType+" ∧ "+I.build.extra_branch));
same("audit-binders",a.groups,s.groups);
same("audit-conclusion",norm(a.returnType),norm(s.returnType));
same("imports",S.match(/^import .+$/gm),I.build.imports.map(x=>"import "+x));
same("audit-import",A.match(/^import .+$/gm),["import "+I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+I.build.new_name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+I.build.new_name]);
check("no-placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
const old=chainParts(P,"ActualFirstJMixedPChain"),cur=chainParts(S,"ActualFirstJMixedQChain");
same("SAME14",cur.witnesses,I.constructor.witnesses);
same("same14-as-parent",cur.witnesses,old.witnesses);
same("old69",old.fields.length,69);same("new70",cur.fields.length,70);
same("all69-literal",cur.fields.slice(0,69),old.fields);
same("only-field70",norm(cur.fields[69]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
same("exact-chain-inverse",I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJMixedQChain","def ActualFirstJMixedPChain")+I.old_chain.slice(I.old_chain.trimEnd().length),I.old_chain);
const oi=splitTop(unwrap(old.fields[68]),"→"),ci=splitTop(unwrap(cur.fields[69]),"→");
same("single-first-conditional",[oi.length,ci.length],[2,2]);
same("retained-first-I-antecedent",norm(ci[0]),norm(oi[0]));
same("literal-first-I",norm(ci[0]),"wordPrefix(columnSumyP)5=[13,7,8,2,9]");
const oc=chainParts("def temp : Prop := "+oi[1]+"\n","temp"),cc=chainParts("def temp : Prop := "+ci[1]+"\n","temp");
same("old-twelve-joint-witnesses",oc.witnesses,["k","C","l","D","m","E","n","F","o","G","p0","H0"]);
same("new-fourteen-joint-witnesses",cc.witnesses,["k","C","l","D","m","E","n","F","o","G","p0","H0","q0","I0"]);
same("old57",oc.fields.length,57);same("new65",cc.fields.length,65);
same("all57-joint-facts-literal",cc.fields.slice(0,57),oc.fields);
same("new8-Q-facts",cc.fields.slice(57).map(norm),I.Q_fields.map(norm));
const sup=U.signature(I.bodies.supplier,"numeric196_P_has_mixed_Q"),sa=U.signature(I.bodies.supplier_audit,"","example");
same("supplier7",sup.names,["t","ht","d","L","hd","hL","hTarget"]);
same("supplier7-binders",sup.groups.map(norm),I.supplier_groups.map(norm));
same("supplier-imported-audit",norm(sa.source_type),norm(sup.source_type));
has("supplier-full-audit-call",I.bodies.supplier_audit,"exact Direct196Nongrowth.FirstJSixColumnActualQSupplier.numeric196_P_has_mixed_Q t ht d L hd hL hTarget");
has("supplier-audit-query",I.bodies.supplier_audit,"#print axioms Direct196Nongrowth.FirstJSixColumnActualQSupplier.numeric196_P_has_mixed_Q");
const sp=splitTop(sup.returnType,",");same("supplier-exists",norm(sp[0]),"∃eN");
const sf=splitTop(sp[1],"∧");same("supplier-seven-fields",sf.length,7);
function mapped(v){return v.replace(/\b(d|L|e|N)\b/g,x=>({d:"p0",L:"H0",e:"q0",N:"I0"}[x])).replace(/\bsurvivingPQPairs\b/g,"Direct196Nongrowth.FirstJSixColumnImmediateQCuts.survivingPQPairs");}
for(let i=1;i<7;i++)same("Q-supplier-field:"+i,norm(cc.fields[57+i]),norm(mapped(sf[i])));
same("Q-normalized-clock",norm(cc.fields[57]),"Canonical(orbit196((t-6)-14))q0I0");
same("Q-common-width",norm(cc.fields[64]),"21≤I0");
same("helper3",U.signature(S,"surviving_P_target").names,["p","q","h"]);
same("helper-header",norm(U.signature(S,"surviving_P_target").header),norm(I.helper_header));
same("helper-literal",U.decl(S,"surviving_P_target").trim(),I.helper.trim());
same("proof-literal",S.slice(s.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),proof.trim());
has("whole-parent-open",proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-close",proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-open",proof,"obtain ⟨"+I.constructor.witnesses.concat(I.constructor.old_fields).join(", ")+"⟩ :=");
has("same14-close",proof,"exact ⟨"+I.constructor.witnesses.concat(I.constructor.fields).join(", ")+"⟩");
for(let i=0;i<69;i++)same("same-field-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("only-appended-name",I.constructor.fields[69],"hFirstQ");
same("old-joint-size",I.retained_joint_tuple.length,69);
same("new-joint-size",I.combined_tuple.length,79);
same("same-old-witnesses",I.combined_tuple.slice(0,12),I.retained_joint_tuple.slice(0,12));
same("same-old57-fact-names",I.combined_tuple.slice(14,71),I.retained_joint_tuple.slice(12));
has("same-KLMNOP-open",proof,"obtain ⟨"+I.retained_joint_tuple.join(", ")+"⟩ := hFirstP hFirst");
has("Q-supplier-output",proof,"obtain ⟨q0,I0,hq,hI06,hNewQWidth,hNewQCols,hNewQPred,hNewQPair,hNewQPhase⟩ :=");
has("joint-return",proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
for(const c of I.calls)call(c.id,proof,c.token,c.ordinal,c.arguments,c.result);
same("new-source-calls",calls.length,5);
same("new-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("full8-audit-call",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("static-pair-only",I.helper,"FirstJSixColumnImmediatePCuts.survivingOPPairs.all");
has("same-pair-proof",I.helper,"(List.all_eq_true.mp hc) (p,q) h");
const pairs=U.decl(I.bodies.P_cuts,"survivingOPPairs"),targets=U.decl(I.bodies.Q_cuts,"fortyThreePTargets");
for(let i=0;i<I.OP_pairs.length;i++){
 const [o,p0]=I.OP_pairs[i];
 has("literal-OP:"+i,pairs,"("+JSON.stringify(o)+","+JSON.stringify(p0)+")");
 check("P-target-membership:"+i,I.P_targets.some(v=>eq(v,p0)));
}
same("47-OP-pairs",I.OP_pairs.length,47);
same("43-P-targets",I.P_targets.length,43);
same("literal-target-list",norm(targets),norm("def fortyThreePTargets : List Word := "+JSON.stringify(I.P_targets)));
same("target-set-equality",[...new Set(I.OP_pairs.map(x=>JSON.stringify(x[1])))].sort(),I.P_targets.map(JSON.stringify).sort());
has("same-P-clock",oc.fields[48],"Canonical (orbit 196 ((t-6)-13)) p0 H0");
has("retained-H0-width",oc.fields[56],"22≤H0");
has("retained-N-P-width",oc.fields[55],"H0+1=F");
has("clock-identity",proof,"have hClock : ((t-6)-13)-1=(t-6)-14 := by omega");
has("canonical-transport",proof,"simpa only [hClock] using hq");
has("age-derived",proof,"have hTime54 : 54≤(t-6)-13 := by have hTime0 := hCommon.1 omega");
has("common-age",U.decl(I.bodies.common_frame,"CommonFrame"),"110≤T");
has("width7-derived",proof,"have hRoom7 : 7≤H0 := by omega");
has("width21-derived",proof,"have hI021 : 21≤I0 := by");
same("Nat-clock-addends",I.arithmetic.clock_addends.reduce((a,b)=>a+b,0),14);
check("Nat-age-bound",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.P_offset>=I.arithmetic.supplier_min);
same("actual-Q-age-minimum",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.P_offset-1,90);
check("Nat-room-bound",I.arithmetic.P_width_min>=7);
same("width-proof-literal",proof.includes(I.width_proof_fragment),true);
const phaseQ=splitTop(unwrap(cc.fields[63]),"∨");
same("Q-phase-count",phaseQ.length,3);
same("Q6-phase",norm(unwrap(phaseQ[0])),"columnSump0H00=13∧columnSumq0I00=6∧carry(columnSumq0I0)I0=0∧I0=H0");
same("Q4-phase",norm(unwrap(phaseQ[1])),"columnSump0H00=8∧columnSumq0I00=4∧carry(columnSumq0I0)I0=0∧I0=H0");
same("Q17-phase",norm(unwrap(phaseQ[2])),"columnSump0H00=8∧columnSumq0I00=17∧carry(columnSumq0I0)I0=1∧I0+1=H0∧(wordPrefix(columnSump0H0)6=[8,14,13,6,16,7]∨wordPrefix(columnSump0H0)6=[8,14,13,9,4,2])");
has("Q6-width-projection",proof,"have hEqual : I0=H0 := hSix.2.2.2");
has("Q4-width-projection",proof,"have hEqual : I0=H0 := hFour.2.2.2");
has("Q17-width-projection",proof,"have hEqual : I0+1=H0 := hSeventeen.2.2.2.1");
const plus=(a,b)=>a.map((v,i)=>v+b[i]);
same("affine-zero-carry-lower22",plus([1,-1,0],[0,1,-22]),[1,0,-22]);
same("affine-growing-lower21",plus([1,-1,1],[0,1,-22]),[1,0,-21]);
check("lower22-implies21",22>=21);
same("width-minima",[I.arithmetic.P_width_min,I.arithmetic.Q_width_min],[22,21]);
check("no-false-common-width22",!I.Q_fields.some(v=>norm(v)==="22≤I0"));
check("conditional-only",["k","l","m","n","o","p0","q0"].every(x=>!cur.witnesses.includes(x)));
check("no-resampling",!proof.includes("canonical_exists"));
check("no-inverse",!proof.includes("fastPrefixPredecessors"));
same("only-new-carry-field",I.Q_fields.filter(v=>/\bcarry\b/.test(v)),[I.Q_fields[6]]);
check("no-following-carry-assignment",I.Q_fields.every(v=>!norm(v).includes("carry(columnSumq0I0)(")));
same("one-build",I.accounting.builds,1);
same("source0",I.accounting.source_changes,0);same("audit0",I.accounting.audit_changes,0);
same("before-comparison0",I.accounting.author_comparisons_before_save,0);
same("native0",I.accounting.native,0);same("inverse0",I.accounting.inverse,0);
same("rank-propagation0",I.accounting.rank_propagation,0);
same("old-replay0",I.accounting.old_proof_replays,0);
same("Rootclaim-owner",I.claim.owner,"Root370");
same("Rootclaim-task",I.claim.task,"p196-root370-original8-Q-attachment-continuation");
same("Rootclaim-fence",I.claim.fence,1);
const texts=[
"All original8 callers and the complete3292 P parent return remain unchanged.",
"SAME14 outer witnesses and all69 grouped parent fields remain literal; only field70 is added.",
"The first-I antecedent stays on the conclusion side; no unconditional Q occurrence is asserted.",
"The retained conditional supplies SAME k,C,l,D,m,E,n,F,o,G,p0,H0 with57 facts. The genericQ endpoint is applied directly to p0,H0.",
"The47 retained O/P pairs project to exactly43 P targets by finite membership; no inverse or rank computation is repeated.",
"ActualQ full7 receives canonical P time(t-6)-13. CommonFrame110 supplies age54 and H0>=22 supplies width7.",
"All seven grouped supplier outputs remain, including85-pair membership and all three correlated head/carry/width phases.",
"The canonical Q witness q0,I0 is at(t-6)-14, at least90; fourteen conditional witnesses and65 facts remain jointly correlated.",
"The Q6 andQ4 phases preserve widthI0=H0; theQ17 phase preservesI0+1=H0 and the exact two allowed currentP words.",
"The common derived lower width is21. No false common bound22 or fixed following carry is added.",
"The parent relationH0+1=F remains literal. No N/O/P witness is replaced or independently resampled.",
"No whole case contradiction, survivor realization, new guard or original8 caller is asserted.",
"Five source applications supply28 operands; the full8 imported audit and supplier full7 audit match their complete statements.",
"Parent244, Qcuts621 and genericQ269 are exact source/API dependencies; no old author, classifier or native comparison is rerun.",
"One source construction and one author comparison preserve the first pair. This comparison does not establish Lean compilation.",
"Root's exact existing claim is bound; controller, activation, budget and native ownership remain unchanged."
];
texts.forEach((finding,i)=>findings.push({id:"F"+(i+1),finding}));
return{schema:"support388-original8-first-J-actual-Q-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",
checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),
summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:69,current_fields:70,
conditional_witnesses:14,conditional_fields:65,retained_KLMNOP_fields:57,new_Q_fields:8,
source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagation:0,old_proof_replays:0},
qualification:I.qualification,claim:I.claim};
};
