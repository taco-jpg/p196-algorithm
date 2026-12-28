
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
same("audit-binders",a.groups,s.groups);same("audit-conclusion",norm(a.returnType),norm(s.returnType));
same("imports",S.match(/^import .+$/gm),I.build.imports.map(x=>"import "+x));
same("audit-import",A.match(/^import .+$/gm),["import "+I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+I.build.new_name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+I.build.new_name]);
check("no-placeholder",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(S));
const old=chainParts(P,"ActualFirstJNongrowingNChain"),cur=chainParts(S,"ActualFirstJMixedOChain");
same("SAME14",cur.witnesses,I.constructor.witnesses);same("same14-as-parent",cur.witnesses,old.witnesses);
same("old67",old.fields.length,67);same("new68",cur.fields.length,68);
same("all67-literal",cur.fields.slice(0,67),old.fields);
same("only-field68",norm(cur.fields[67]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
same("exact-chain-inverse",I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJMixedOChain","def ActualFirstJNongrowingNChain")+I.old_chain.slice(I.old_chain.trimEnd().length),I.old_chain);
const oi=splitTop(unwrap(old.fields[66]),"→"),ci=splitTop(unwrap(cur.fields[67]),"→");
same("single-first-conditional",[oi.length,ci.length],[2,2]);
same("retained-first-I-antecedent",norm(ci[0]),norm(oi[0]));
same("literal-first-I",norm(ci[0]),"wordPrefix(columnSumyP)5=[13,7,8,2,9]");
const oc=chainParts("def temp : Prop := "+oi[1]+"\n","temp"),cc=chainParts("def temp : Prop := "+ci[1]+"\n","temp");
same("old-eight-joint-witnesses",oc.witnesses,["k","C","l","D","m","E","n","F"]);
same("new-ten-joint-witnesses",cc.witnesses,["k","C","l","D","m","E","n","F","o","G"]);
same("old40",oc.fields.length,40);same("new48",cc.fields.length,48);
same("all40-joint-facts-literal",cc.fields.slice(0,40),oc.fields);
same("new8-O-facts",cc.fields.slice(40).map(norm),I.O_fields.map(norm));
const sup=U.signature(I.bodies.supplier,"numeric196_N_has_mixed_O"),sa=U.signature(I.bodies.supplier_audit,"","example");
same("supplier7",sup.names,["t","ht","d","L","hd","hL","hTarget"]);
same("supplier7-binders",sup.groups.map(norm),I.supplier_groups.map(norm));
same("supplier-imported-audit",norm(sa.source_type),norm(sup.source_type));
const sp=splitTop(sup.returnType,",");same("supplier-exists",norm(sp[0]),"∃eN");
const sf=splitTop(sp[1],"∧");same("supplier-seven-fields",sf.length,7);
function mapped(v){return v.replace(/\b(d|L|e|N)\b/g,x=>({d:"n",L:"F",e:"o",N:"G"}[x])).replace(/\bsurvivingNOPairs\b/g,"Direct196Nongrowth.FirstJSixColumnImmediateOCuts.survivingNOPairs");}
for(let i=1;i<7;i++)same("O-supplier-field:"+i,norm(cc.fields[40+i]),norm(mapped(sf[i])));
same("O-normalized-clock",norm(cc.fields[40]),"Canonical(orbit196((t-6)-12))oG");
same("O-derived-width",norm(cc.fields[47]),"22≤G");
same("helper3",U.signature(S,"surviving_N_target").names,["p","q","h"]);
same("helper-header",norm(U.signature(S,"surviving_N_target").header),norm(I.helper_header));
same("helper-literal",U.decl(S,"surviving_N_target").trim(),I.helper.trim());
same("proof-literal",S.slice(s.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),proof.trim());
has("whole-parent-open",proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-close",proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-open",proof,"obtain ⟨"+I.constructor.witnesses.concat(I.constructor.old_fields).join(", ")+"⟩ :=");
has("same14-close",proof,"exact ⟨"+I.constructor.witnesses.concat(I.constructor.fields).join(", ")+"⟩");
for(let i=0;i<67;i++)same("same-field-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("only-appended-name",I.constructor.fields[67],"hFirstO");
same("old-joint-size",I.retained_joint_tuple.length,48);same("new-joint-size",I.combined_tuple.length,58);
same("same-old-witnesses",I.combined_tuple.slice(0,8),I.retained_joint_tuple.slice(0,8));
same("same-old40-fact-names",I.combined_tuple.slice(10,50),I.retained_joint_tuple.slice(8));
has("same-KLMN-open",proof,"obtain ⟨"+I.retained_joint_tuple.join(", ")+"⟩ := hFirstN hFirst");
has("O-supplier-output",proof,"obtain ⟨o,G,ho,hG6,hNewOWidth,hNewOCols,hNewOPred,hNewOPair,hNewOPhase⟩ :=");
has("joint-return",proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
for(const c of I.calls)call(c.id,proof,c.token,c.ordinal,c.arguments,c.result);
same("new-source-calls",calls.length,5);same("new-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("full8-audit-call",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("static-pair-only",I.helper,"FirstJSixColumnImmediateNCuts.survivingMNPairs.all");
has("same-pair-proof",I.helper,"(List.all_eq_true.mp hc) (p,q) h");
const pairs=U.decl(I.bodies.N_cuts,"survivingMNPairs"),targets=U.decl(I.bodies.O_cuts,"sevenNTargets");
for(let i=0;i<I.MN_pairs.length;i++){
 const [m,n]=I.MN_pairs[i];
 has("literal-MN:"+i,pairs,"("+JSON.stringify(m)+","+JSON.stringify(n)+")");
 check("N-target-membership:"+i,I.N_targets.some(v=>eq(v,n)));
}
same("seven-MN-pairs",I.MN_pairs.length,7);same("seven-N-targets",I.N_targets.length,7);
same("literal-target-list",norm(targets),norm("def sevenNTargets : List Word := "+JSON.stringify(I.N_targets)));
same("target-set-equality",[...new Set(I.MN_pairs.map(x=>JSON.stringify(x[1])))].sort(),I.N_targets.map(JSON.stringify).sort());
has("same-N-clock",oc.fields[30],"Canonical (orbit 196 ((t-6)-11)) n F");
has("retained-F-width",oc.fields[39],"23≤F");
has("clock-identity",proof,"have hClock : ((t-6)-11)-1=(t-6)-12 := by omega");
has("canonical-transport",proof,"simpa only [hClock] using ho");
has("age-derived",proof,"have hTime : 56≤(t-6)-11 := by have hTime0 := hCommon.1 omega");
has("common-age",U.decl(I.bodies.common_frame,"CommonFrame"),"110≤T");
has("width7-derived",proof,"have hRoom : 7≤F := by omega");
has("width22-derived",proof,"have hG22 : 22≤G := by rcases hNewOPhase with hZero | hGrow");
has("equal-width-projection",proof,"have hEqual : G=F := hZero.2.2 omega");
has("growth-width-projection",proof,"have hPlus : G+1=F := hGrow.2.2 omega");
same("Nat-clock-addends",I.arithmetic.clock_addends.reduce((a,b)=>a+b,0),12);
check("Nat-age-bound",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.N_offset>=I.arithmetic.supplier_min);
check("Nat-room-bound",I.arithmetic.N_width_min>=7);
same("width-phase-relations",I.arithmetic.width_phase_relations,["G=F","G+1=F"]);
check("nongrowth-width-implication",I.arithmetic.N_width_min>=I.arithmetic.O_width_min);
same("growth-width-implication",I.arithmetic.N_width_min-1,I.arithmetic.O_width_min);
const phase=splitTop(unwrap(cc.fields[46]),"∨");
same("phase-count",phase.length,2);
same("nongrowth-phase",norm(unwrap(phase[0])),"columnSumoG0=4∧carry(columnSumoG)G=0∧G=F");
same("growth-phase",norm(unwrap(phase[1])),"columnSumoG0=17∧carry(columnSumoG)G=1∧G+1=F");
check("no-false-common-width23",!I.O_fields.some(v=>norm(v)==="23≤G"));
check("conditional-only",["k","l","m","n","o"].every(x=>!cur.witnesses.includes(x)));
check("no-resampling",!proof.includes("canonical_exists"));
check("no-inverse",!proof.includes("fastPrefixPredecessors"));
same("only-new-carry-field",I.O_fields.filter(v=>/\bcarry\b/.test(v)),[I.O_fields[6]]);
check("no-following-carry-assignment",I.O_fields.every(v=>!norm(v).includes("carry(columnSumoG)(")));
same("one-build",I.accounting.builds,1);same("source0",I.accounting.source_changes,0);same("audit0",I.accounting.audit_changes,0);
same("before-comparison0",I.accounting.author_comparisons_before_save,0);same("native0",I.accounting.native,0);same("inverse0",I.accounting.inverse,0);same("rank-propagation0",I.accounting.rank_propagation,0);same("old-replay0",I.accounting.old_proof_replays,0);
same("Rootclaim",I.claim.owner,"Root370");same("claim-name",I.claim.task,"p196-root370-original8-mixed-O-attachment");
findings.push(
{id:"F1",finding:"All original8 callers and the complete9637 parent return remain unchanged."},
{id:"F2",finding:"SAME14 outer witnesses and all67 grouped parent fields remain literal; only field68 is added."},
{id:"F3",finding:"The first-I antecedent remains on the conclusion side; the other original arms require no global O occurrence."},
{id:"F4",finding:"The exact parent conditional supplies SAME k,C,l,D,m,E,n,F with all40 joint facts; no canonical witness is resampled."},
{id:"F5",finding:"The seven saved M/N pairs project into exactly sevenNTargets using only static list membership."},
{id:"F6",finding:"ActualO full7 receives the SAME n,F and canonical time(t-6)-11. CommonFrame110 supplies56 and F>=23 supplies7."},
{id:"F7",finding:"The supplier retains all seven grouped outputs, including exact N/O prefix pairing and both phase alternatives."},
{id:"F8",finding:"The new canonical predecessor has time(t-6)-12 using Nat subtraction associativity; all ten conditional witnesses remain correlated."},
{id:"F9",finding:"The complete new conditional has48 facts: all40 prior facts plus8 new O facts."},
{id:"F10",finding:"Outer4 retains terminal0 and equal width; outer17 retains terminal1 and predecessor width+1=current width."},
{id:"F11",finding:"The common bound is22<=G. Nongrowth also implies23<=G, but that stronger bound is not falsely imposed on the growth arm."},
{id:"F12",finding:"No following reflected bit, extra guard, new original8 premise or survivor realizability assertion is introduced."},
{id:"F13",finding:"Five source applications use28 operands; the full8 imported audit and supplier full7 audit match their complete public types."},
{id:"F14",finding:"Parent196, Ocut903, generic actualO proof and all old rank/inverse mathematics are not rerun; their pending source/native qualifications remain explicit."},
{id:"F15",finding:"One construction and one author comparison preserve the frozen first source/audit pair, with no native or provider activity."}
);
return{schema:"support388-original8-first-J-actual-O-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:67,current_fields:68,conditional_witnesses:10,conditional_fields:48,retained_KLMN_fields:40,new_O_fields:8,source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagation:0,old_proof_replays:0},qualification:I.qualification,claim:I.claim};
};
