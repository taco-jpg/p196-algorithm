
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
const old=chainParts(P,"ActualFirstJGrowingMChain"),cur=chainParts(S,"ActualFirstJNongrowingNChain");
same("SAME14",cur.witnesses,I.constructor.witnesses);same("same14-as-parent",cur.witnesses,old.witnesses);
same("old66",old.fields.length,66);same("new67",cur.fields.length,67);
same("all66-literal",cur.fields.slice(0,66),old.fields);
same("only-field67",norm(cur.fields[66]),norm(I.added_field));
const suffix=" ∧\n"+I.added_field+"\n";
check("inverse-suffix",I.new_chain.endsWith(suffix));
same("exact-chain-inverse",I.new_chain.slice(0,-suffix.length).replace("def ActualFirstJNongrowingNChain","def ActualFirstJGrowingMChain")+I.old_chain.slice(I.old_chain.trimEnd().length),I.old_chain);
const oi=splitTop(unwrap(old.fields[65]),"→"),ci=splitTop(unwrap(cur.fields[66]),"→");
same("single-first-conditional",[oi.length,ci.length],[2,2]);
same("retained-first-I-antecedent",norm(ci[0]),norm(oi[0]));
same("literal-first-I",norm(ci[0]),"wordPrefix(columnSumyP)5=[13,7,8,2,9]");
const oc=chainParts("def temp : Prop := "+oi[1]+"\n","temp"),cc=chainParts("def temp : Prop := "+ci[1]+"\n","temp");
same("old-six-joint-witnesses",oc.witnesses,["k","C","l","D","m","E"]);
same("new-eight-joint-witnesses",cc.witnesses,["k","C","l","D","m","E","n","F"]);
same("old30",oc.fields.length,30);same("new40",cc.fields.length,40);
same("all30-joint-facts-literal",cc.fields.slice(0,30),oc.fields);
same("new10-N-facts",cc.fields.slice(30).map(norm),I.N_fields.map(norm));
const sup=U.signature(I.bodies.supplier,"numeric196_M_has_nongrowing_N"),sa=U.signature(I.bodies.supplier_audit,"","example");
same("supplier7",sup.names,["t","ht","d","L","hd","hL","hTarget"]);
same("supplier7-binders",sup.groups.map(norm),I.supplier_groups.map(norm));
same("supplier-imported-audit",norm(sa.source_type),norm(sup.source_type));
const sp=splitTop(sup.returnType,",");same("supplier-exists",norm(sp[0]),"∃eN");
const sf=splitTop(sp[1],"∧");same("supplier-nine-fields",sf.length,9);
function mapped(v){return v.replace(/\b(d|L|e|N)\b/g,x=>({d:"m",L:"E",e:"n",N:"F"}[x])).replace(/\bsurvivingMNPairs\b/g,"Direct196Nongrowth.FirstJSixColumnImmediateNCuts.survivingMNPairs");}
for(let i=1;i<9;i++)same("N-supplier-field:"+i,norm(cc.fields[30+i]),norm(mapped(sf[i])));
same("N-normalized-clock",norm(cc.fields[30]),"Canonical(orbit196((t-6)-11))nF");
same("N-derived-width",norm(cc.fields[39]),"23≤F");
same("helper3",U.signature(S,"surviving_M_target").names,["p","q","h"]);
same("helper-header",norm(U.signature(S,"surviving_M_target").header),norm(I.helper_header));
same("helper-literal",U.decl(S,"surviving_M_target").trim(),I.helper.trim());
same("proof-literal",S.slice(s.end+2,S.indexOf("\n#print axioms "+I.build.new_name)).trim(),proof.trim());
has("whole-parent-open",proof,"obtain ⟨"+I.constructor.kept.join(", ")+"⟩ :=");
has("whole-parent-close",proof,"refine ⟨"+I.constructor.kept.join(", ")+", ?_⟩");
has("same14-open",proof,"obtain ⟨"+I.constructor.witnesses.concat(I.constructor.old_fields).join(", ")+"⟩ :=");
has("same14-close",proof,"exact ⟨"+I.constructor.witnesses.concat(I.constructor.fields).join(", ")+"⟩");
for(let i=0;i<66;i++)same("same-field-name:"+i,I.constructor.fields[i],I.constructor.old_fields[i]);
same("only-appended-name",I.constructor.fields[66],"hFirstN");
same("old-joint-size",I.retained_joint_tuple.length,36);same("new-joint-size",I.combined_tuple.length,48);
same("same-old-witnesses",I.combined_tuple.slice(0,6),I.retained_joint_tuple.slice(0,6));
same("same-old30-fact-names",I.combined_tuple.slice(8,38),I.retained_joint_tuple.slice(6));
has("same-KLM-open",proof,"obtain ⟨"+I.retained_joint_tuple.join(", ")+"⟩ := hFirstM hFirst");
has("N-supplier-output",proof,"obtain ⟨n,F,hn,hF6,hNewNWidth,hNewNCols,hNewNPred,hNewNPair,hNewNOuter,hNewNZero,hFWidth⟩ :=");
has("joint-return",proof,"exact ⟨"+I.combined_tuple.join(", ")+"⟩");
for(const c of I.calls)call(c.id,proof,c.token,c.ordinal,c.arguments,c.result);
same("new-source-calls",calls.length,5);same("new-source-operands",calls.reduce((n,c)=>n+c.arguments.length,0),28);
has("full8-audit-call",A,"exact "+I.build.new_name+" t ell W d e g hCommon hK3");
has("static-pair-only",I.helper,"FirstJSixColumnImmediateMCuts.survivingLMPairs.all");
has("same-pair-proof",I.helper,"(List.all_eq_true.mp hc) (p,q) h");
const pairs=U.decl(I.bodies.M_cuts,"survivingLMPairs"),targets=U.decl(I.bodies.N_cuts,"sevenMTargets");
for(let i=0;i<I.LM_pairs.length;i++){
 const [l,m]=I.LM_pairs[i];
 has("literal-LM:"+i,pairs,"("+JSON.stringify(l)+","+JSON.stringify(m)+")");
 check("M-target-membership:"+i,I.M_targets.some(v=>eq(v,m)));
}
same("ten-LM-pairs",I.LM_pairs.length,10);same("seven-M-targets",I.M_targets.length,7);
same("literal-target-list",norm(targets),norm("def sevenMTargets : List Word := "+JSON.stringify(I.M_targets)));
same("target-set-equality",[...new Set(I.LM_pairs.map(x=>JSON.stringify(x[1])))].sort(),I.M_targets.map(JSON.stringify).sort());
has("same-M-clock",oc.fields[20],"Canonical (orbit 196 ((t-6)-10)) m E");
has("retained-E-width",oc.fields[29],"23≤E");
has("clock-identity",proof,"have hClock : ((t-6)-10)-1=(t-6)-11 := by omega");
has("canonical-transport",proof,"simpa only [hClock] using hn");
has("age-derived",proof,"have hTime : 57≤(t-6)-10 := by have hTime0 := hCommon.1 omega");
has("common-age",U.decl(I.bodies.common_frame,"CommonFrame"),"110≤T");
has("width7-derived",proof,"have hRoom : 7≤E := by omega");
has("width23-derived",proof,"have hF23 : 23≤F := by omega");
same("Nat-clock-addends",I.arithmetic.clock_addends.reduce((a,b)=>a+b,0),11);
check("Nat-age-bound",I.arithmetic.original_min-I.arithmetic.outer_offset-I.arithmetic.M_offset>=I.arithmetic.supplier_min);
check("Nat-room-bound",I.arithmetic.M_width_min>=7);
same("equal-width-relation",I.arithmetic.width_relation,"F=E");
same("equal-width-bound",I.arithmetic.M_width_min,I.arithmetic.N_width_min);
check("conditional-only",["k","l","m","n"].every(x=>!cur.witnesses.includes(x)));
check("no-resampling",!proof.includes("canonical_exists"));
check("no-inverse",!proof.includes("fastPrefixPredecessors"));
same("only-new-carry",I.N_fields.filter(v=>/\bcarry\b/.test(v)),["carry (columnSum n F) F = 0"]);
same("one-build",I.accounting.builds,1);same("source0",I.accounting.source_changes,0);same("audit0",I.accounting.audit_changes,0);
same("before-comparison0",I.accounting.author_comparisons_before_save,0);same("native0",I.accounting.native,0);same("inverse0",I.accounting.inverse,0);same("old-replay0",I.accounting.old_proof_replays,0);
same("Rootclaim",I.claim.owner,"Root370");same("claim-name",I.claim.task,"p196-root370-original8-nongrowing-N-attachment");
findings.push(
{id:"F1",finding:"All original8 callers and the whole7b0e parent remain unchanged."},
{id:"F2",finding:"The SAME14 outer witnesses and all66 parent fields remain literal; only field67 is added."},
{id:"F3",finding:"The first-I condition remains conclusion-side and does not require global K/L/M/N witnesses in the two other arms."},
{id:"F4",finding:"The exact parent hFirstM supplies the SAME k,C,l,D,m,E and all30 joint facts without canonical resampling."},
{id:"F5",finding:"The ten saved L/M pairs project into exactly sevenMTargets. Only static list membership is checked, with no inverse/rank replay."},
{id:"F6",finding:"Full7 actualN receives the SAME m,E and canonical clock(t-6)-10. CommonFrame110 supplies age57; E>=23 supplies width7."},
{id:"F7",finding:"All nine supplier facts are retained. The sole clock normalization is((t-6)-10)-1=(t-6)-11."},
{id:"F8",finding:"The new existential has eight conditional witnesses and40 facts: the old30 plus10 newN facts, with every J/K/L/M/N correlation retained."},
{id:"F9",finding:"N outer8, terminal carry0 and F=E are supplier conclusions. F>=23 follows from E>=23."},
{id:"F10",finding:"The new field fixes no following reflected bit and adds no incoming bound, future guard or original caller."},
{id:"F11",finding:"Five new source applications use28 operands; the imported full8 audit matches the complete public type. The supplier's own full7 audit type also matches."},
{id:"F12",finding:"Parent177 and both generic supplier proofs are not rerun. Root-reported native results are distinct from this original8 source-only comparison."},
{id:"F13",finding:"One build and one author comparison preserve the first source/audit pair, with no source edits or native operations."},
{id:"F14",finding:"The later N/O ancestry is outside this theorem. No saved frontier computation or certificate is promoted by this attachment."}
);
return{schema:"support388-original8-first-J-actual-N-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,private_arities:[3],same_outer_witnesses:14,old_fields:66,current_fields:67,conditional_witnesses:8,conditional_fields:40,retained_KLM_fields:30,new_N_fields:10,source_calls:5,source_operands:28,audit_operands:8,source_changes:0,audit_changes:0,native:0,inverse:0,old_proof_replays:0},qualification:I.qualification,claim:I.claim};
};
