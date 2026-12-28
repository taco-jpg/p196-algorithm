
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
const old=chainParts(P,"ActualFirstJMixedOChain"),cur=chainParts(S,"ActualFirstJMixedPChain");
same("SAME14",cur.witnesses,I.constructor.witnesses);same("same14-as-parent",cur.witnesses,old.witnesses);
same("old68",old.fields.length,68);same("new69",cur.fields.length,69);
same("all68-literal",cur.fields.slice(0,68),old.fields);
same("only-field69",norm(cur.fields[68]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
same("exact-chain-inverse",I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJMixedPChain","def ActualFirstJMixedOChain")+I.old_chain.slice(I.old_chain.trimEnd().length),I.old_chain);
const oi=splitTop(unwrap(old.fields[67]),"→"),ci=splitTop(unwrap(cur.fields[68]),"→");
same("single-first-conditional",[oi.length,ci.length],[2,2]);
same("retained-first-I-antecedent",norm(ci[0]),norm(oi[0]));
same("literal-first-I",norm(ci[0]),"wordPrefix(columnSumyP)5=[13,7,8,2,9]");
const oc=chainParts("def temp : Prop := "+oi[1]+"\n","temp"),cc=chainParts("def temp : Prop := "+ci[1]+"\n","temp");
same("old-ten-joint-witnesses",oc.witnesses,["k","C","l","D","m","E","n","F","o","G"]);
same("new-twelve-joint-witnesses",cc.witnesses,["k","C","l","D","m","E","n","F","o","G","p0","H0"]);
same("old48",oc.fields.length,48);same("new57",cc.fields.length,57);
same("all48-joint-facts-literal",cc.fields.slice(0,48),oc.fields);
same("new9-P-facts",cc.fields.slice(48).map(norm),I.P_fields.map(norm));
const sup=U.signature(I.bodies.supplier,"numeric196_O_has_mixed_P"),sa=U.signature(I.bodies.supplier_audit,"","example");
same("supplier7",sup.names,["t","ht","d","L","hd","hL","hTarget"]);
same("supplier7-binders",sup.groups.map(norm),I.supplier_groups.map(norm));
same("supplier-imported-first-audit",norm(sa.source_type),norm(sup.source_type));
const sp=splitTop(sup.returnType,",");same("supplier-exists",norm(sp[0]),"∃eN");
const sf=splitTop(sp[1],"∧");same("supplier-seven-fields",sf.length,7);
function mapped(v){return v.replace(/\b(d|L|e|N)\b/g,x=>({d:"o",L:"G",e:"p0",N:"H0"}[x])).replace(/\bsurvivingOPPairs\b/g,"Direct196Nongrowth.FirstJSixColumnImmediatePCuts.survivingOPPairs");}
for(let i=1;i<7;i++)same("P-supplier-field:"+i,norm(cc.fields[48+i]),norm(mapped(sf[i])));
same("P-normalized-clock",norm(cc.fields[48]),"Canonical(orbit196((t-6)-13))p0H0");
same("P-unified-width",norm(cc.fields[55]),"H0+1=F");
same("P-derived-width",norm(cc.fields[56]),"22≤H0");
same("helper3",U.signature(S,"surviving_O_target").names,["p","q","h"]);
same("helper-header",norm(U.signature(S,"surviving_O_target").header),norm(I.helper_header));
same("helper-literal",U.decl(S,"surviving_O_target").trim(),I.helper.trim());
same("proof-literal",S.slice(s.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),proof.trim());
has("whole-parent-open",proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-close",proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-open",proof,"obtain ⟨"+I.constructor.witnesses.concat(I.constructor.old_fields).join(", ")+"⟩ :=");
has("same14-close",proof,"exact ⟨"+I.constructor.witnesses.concat(I.constructor.fields).join(", ")+"⟩");
for(let i=0;i<68;i++)same("same-field-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("only-appended-name",I.constructor.fields[68],"hFirstP");
same("old-joint-size",I.retained_joint_tuple.length,58);same("new-joint-size",I.combined_tuple.length,69);
same("same-old-witnesses",I.combined_tuple.slice(0,10),I.retained_joint_tuple.slice(0,10));
same("same-old48-fact-names",I.combined_tuple.slice(12,60),I.retained_joint_tuple.slice(10));
has("same-KLMNO-open",proof,"obtain ⟨"+I.retained_joint_tuple.join(", ")+"⟩ := hFirstO hFirst");
has("P-supplier-output",proof,"obtain ⟨p0,H0,hp,hH06,hNewPWidth,hNewPCols,hNewPPred,hNewPPair,hNewPPhase⟩ :=");
has("joint-return",proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
for(const c of I.calls)call(c.id,proof,c.token,c.ordinal,c.arguments,c.result);
same("new-source-calls",calls.length,5);same("new-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("full8-audit-call",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("static-pair-only",I.helper,"FirstJSixColumnImmediateOCuts.survivingNOPairs.all");
has("same-pair-proof",I.helper,"(List.all_eq_true.mp hc) (p,q) h");
const pairs=U.decl(I.bodies.O_cuts,"survivingNOPairs"),targets=U.decl(I.bodies.P_cuts,"twentyThreeOTargets");
for(let i=0;i<I.NO_pairs.length;i++){
 const [n,o]=I.NO_pairs[i];
 has("literal-NO:"+i,pairs,"("+JSON.stringify(n)+","+JSON.stringify(o)+")");
 check("O-target-membership:"+i,I.O_targets.some(v=>eq(v,o)));
}
same("23-NO-pairs",I.NO_pairs.length,23);same("23-O-targets",I.O_targets.length,23);
same("literal-target-list",norm(targets),norm("def twentyThreeOTargets : List Word := "+JSON.stringify(I.O_targets)));
same("target-set-equality",[...new Set(I.NO_pairs.map(x=>JSON.stringify(x[1])))].sort(),I.O_targets.map(JSON.stringify).sort());

has("same-O-clock",oc.fields[40],"Canonical (orbit 196 ((t-6)-12)) o G");
has("retained-F-width",oc.fields[39],"23≤F");
has("retained-G-width",oc.fields[47],"22≤G");
has("clock-identity",proof,"have hClock : ((t-6)-12)-1=(t-6)-13 := by omega");
has("canonical-transport",proof,"simpa only [hClock] using hp");
has("age-derived",proof,"have hTime55 : 55≤(t-6)-12 := by have hTime0 := hCommon.1 omega");
has("common-age",U.decl(I.bodies.common_frame,"CommonFrame"),"110≤T");
has("width7-derived",proof,"have hRoom7 : 7≤G := by omega");
has("width22-derived",proof,"have hH022 : 22≤H0 := by omega");
same("Nat-clock-addends",I.arithmetic.clock_addends.reduce((a,b)=>a+b,0),13);
check("Nat-age-bound",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.O_offset>=I.arithmetic.supplier_min);
same("actual-P-age-minimum",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.O_offset-1,91);
check("Nat-room-bound",I.arithmetic.O_width_min>=7);
same("width-proof-literal",proof.includes(I.width_proof_fragment),true);
const phaseO=splitTop(unwrap(cc.fields[46]),"∨"),phaseP=splitTop(unwrap(cc.fields[54]),"∨");
same("O-phase-count",phaseO.length,2);same("P-phase-count",phaseP.length,2);
same("O4-phase",norm(unwrap(phaseO[0])),"columnSumoG0=4∧carry(columnSumoG)G=0∧G=F");
same("O17-phase",norm(unwrap(phaseO[1])),"columnSumoG0=17∧carry(columnSumoG)G=1∧G+1=F");
same("P13-phase",norm(unwrap(phaseP[0])),"columnSumoG0=4∧columnSump0H00=13∧carry(columnSump0H0)H0=1∧H0+1=G");
same("P8-phase",norm(unwrap(phaseP[1])),"columnSumoG0=17∧columnSump0H00=8∧carry(columnSump0H0)H0=0∧H0=G");
has("O4-width-projection",proof,"have hOWidth : G=F := hOZero.2.2");
has("P13-width-projection",proof,"have hPWidth : H0+1=G := hPGrow.2.2.2");
has("O17-width-projection",proof,"have hOWidth : G+1=F := hOGrow.2.2");
has("P8-width-projection",proof,"have hPWidth : H0=G := hPZero.2.2.2");
has("mismatch-4-17",proof,"have hO4 : columnSum o G 0=4 := hOZero.1 have hO17 : columnSum o G 0=17 := hPZero.1 omega");
has("mismatch-17-4",proof,"have hO17 : columnSum o G 0=17 := hOGrow.1 have hO4 : columnSum o G 0=4 := hPGrow.1 omega");
const plus=(a,b)=>a.map((v,i)=>v+b[i]);
same("affine-O4-P13-width",plus([1,-1,0,1],[0,1,-1,0]),[1,0,-1,1]);
same("affine-O17-P8-width",plus([1,-1,0,0],[0,1,-1,1]),[1,0,-1,1]);
same("affine-common-lower22",plus([0,0,1,-23],[1,0,-1,1]),[1,0,0,-22]);
check("distinct-phase-outers",4!==17);
same("width-minima",[I.arithmetic.N_width_min,I.arithmetic.O_width_min,I.arithmetic.P_width_min],[23,22,22]);
check("no-false-common-width23",!I.P_fields.some(v=>norm(v)==="23≤H0"));
check("conditional-only",["k","l","m","n","o","p0"].every(x=>!cur.witnesses.includes(x)));
check("no-resampling",!proof.includes("canonical_exists"));
check("first-endpoint-only",!proof.includes("numeric196_N_has_two_step_P"));
check("no-inverse",!proof.includes("fastPrefixPredecessors"));
same("only-new-carry-field",I.P_fields.filter(v=>/\bcarry\b/.test(v)),[I.P_fields[6]]);
check("no-following-carry-assignment",I.P_fields.every(v=>!norm(v).includes("carry(columnSump0H0)(")));
same("one-build",I.accounting.builds,1);same("source0",I.accounting.source_changes,0);same("audit0",I.accounting.audit_changes,0);
same("before-comparison0",I.accounting.author_comparisons_before_save,0);same("native0",I.accounting.native,0);same("inverse0",I.accounting.inverse,0);same("rank-propagation0",I.accounting.rank_propagation,0);same("old-replay0",I.accounting.old_proof_replays,0);
same("Rootclaim-owner",I.claim.owner,"Root370");
same("unreceived-task-pin-null",I.claim.task,null);
findings.push(
{id:"F1",finding:"All original8 callers and the complete ba8ac parent return remain unchanged."},
{id:"F2",finding:"SAME14 outer witnesses and all68 grouped parent fields remain literal; only field69 is added."},
{id:"F3",finding:"The first-I antecedent stays on the conclusion side. No unconditional P occurrence is asserted."},
{id:"F4",finding:"The exact parent conditional supplies SAME k,C,l,D,m,E,n,F,o,G with48 facts; the first P endpoint is applied directly to its o,G."},
{id:"F5",finding:"The23 saved N/O pairs project to exactly twentyThreeOTargets using static list membership only."},
{id:"F6",finding:"ActualP full7 receives SAME o,G and canonical time(t-6)-12. CommonFrame110 supplies55 and G>=22 supplies7."},
{id:"F7",finding:"All seven grouped supplier outputs are retained, including the exact O/P pairing and both outer/carry/width phase alternatives."},
{id:"F8",finding:"The new predecessor p0,H0 has time(t-6)-13. Twelve conditional witnesses and57 facts remain jointly correlated."},
{id:"F9",finding:"O4/P13 yields G=F and H0+1=G. O17/P8 yields G+1=F and H0=G. Mixed outer assignments contradict4!=17."},
{id:"F10",finding:"Both compatible phase cases prove H0+1=F; F>=23 yields H0>=22. No false common H0>=23 is introduced."},
{id:"F11",finding:"The generic second endpoint is never called, so it cannot replace the retained O witness."},
{id:"F12",finding:"No following carry, new guard, new original8 premise or survivor realizability statement is introduced."},
{id:"F13",finding:"Five source applications use28 operands. The new full8 audit and the applied supplier full7 audit match their complete public types."},
{id:"F14",finding:"The parent197, O903/1210, P412/735 and generic supplier mathematics are reused by exact source/API, with no old proof, inverse or rank replay."},
{id:"F15",finding:"One source construction and one author comparison preserve the frozen first pair; this report does not establish Lean compilation."},
{id:"F16",finding:"Root authorization is retained while the precise new phase claim pin is unreceived; no controller, allocation, activation or native action is created."}
);
return{schema:"support388-original8-first-J-actual-P-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:68,current_fields:69,conditional_witnesses:12,conditional_fields:57,retained_KLMNO_fields:48,new_P_fields:9,source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,rank_propagation:0,old_proof_replays:0},qualification:I.qualification,claim:I.claim};
};
