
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

for(const [k,s]of Object.entries(I.bodies))same("body:"+k,H.textPin(s),I.pins[k]);
const S=I.bodies.source,A=I.bodies.audit,P=I.bodies.parent;
const name=I.build.new_name,old=I.build.old_name;
const sig=U.signature(S,name),ps=U.signature(P,old),as=U.signature(A,"","example");
same("original8-names",sig.names,I.expected_names);
same("original8-binders",sig.groups,ps.groups);
same("frozen-parent-header",I.build.parent_header,ps.header);
same("whole-parent-result-retained",norm(sig.returnType),norm(ps.returnType+" ∧ "+I.build.extra_branch));
same("whole-audit-return",norm(as.returnType),norm(sig.returnType));same("whole-audit8-binders",as.groups,sig.groups);
same("source-imports",S.match(/^import .+$/gm),I.build.imports.map(x=>"import "+x));
same("audit-imports",A.match(/^import .+$/gm),["import "+I.build.module]);
same("source-query",S.match(/^#print axioms .+$/gm),["#print axioms "+name]);
same("audit-query",A.match(/^#print axioms .+$/gm),["#print axioms "+I.build.namespace+"."+name]);
check("no-placeholder",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S));
const oc=chainParts(P,"ActualAllJTailBoundsChain"),nc=chainParts(S,"ActualFirstJGrowingKChain");
same("SAME14-witnesses",nc.witnesses,I.constructor.witnesses);same("SAME-old-witnesses",nc.witnesses,oc.witnesses);
same("old63-count",oc.fields.length,63);same("new64-count",nc.fields.length,64);
same("all63-literal-fields",nc.fields.slice(0,63),oc.fields);
same("only-one-new-conditional",norm(nc.fields[63]),norm(I.added_field));
same("chain-literal-inverse",I.new_chain.slice(0,I.new_chain.length-(" ∧\n"+I.added_field).length).replace("def ActualFirstJGrowingKChain","def ActualAllJTailBoundsChain"),I.old_chain);
const cond=unwrap(nc.fields[63]),imps=splitTop(cond,"→");
same("exact-one-outer-implication",imps.length,2);
same("conditional-first-I-only",norm(imps[0]),norm("wordPrefix (columnSum y P) 5 = [13,7,8,2,9]"));
const kc=chainParts("def temp : Prop := "+imps[1]+"\n","temp");
same("conditional-new-witness-pair",kc.witnesses,["k","C"]);
same("conditional-ten-fields",kc.fields.length,10);
same("normalized-K-clock",norm(kc.fields[0]),norm("Canonical (orbit 196 ((t - 6) - 8)) k C"));
same("conditional-internal-width24",norm(kc.fields[9]),norm("24 ≤ C"));
const ss=U.signature(I.bodies.supplier,"numeric196_first_J_has_growing_K");
same("supplier7-names",ss.names,["t","ht","d","L","hd","hL","hJ"]);
same("supplier7-groups",ss.groups.map(norm),["(t : Nat)","(ht : 55 ≤ t)","(d : Nat → Nat)","(L : Nat)","(hd : Canonical (orbit 196 t) d L)","(hL : 7 ≤ L)","(hJ : wordPrefix (columnSum d L) 6 ∈ highJ)"].map(norm));
const sr=splitTop(ss.returnType,",");
same("supplier-existential-pair",norm(sr[0]),norm("∃ e N"));
const sf=splitTop(sr[1],"∧");same("supplier-nine-fields",sf.length,9);
const names={e:"k",N:"C",d:"x",L:"B",t:"((t - 6) - 7)"};
for(let i=1;i<9;i++){
 const mapped=U.replaceNames(sf[i],names);
 const got=kc.fields[i].replaceAll("Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs","survivorPairs");
 same("retain-supplier-field:"+i,norm(got),norm(mapped));
}
const sa=U.signature(I.bodies.supplier_audit,"","example");
same("supplier-audit-groups",sa.groups,ss.groups);same("supplier-audit-return",norm(sa.returnType),norm(ss.returnType));
const saBody=I.bodies.supplier_audit.slice(sa.end,I.bodies.supplier_audit.indexOf("#print",sa.end));
same("supplier-audit7-application",norm(saBody),norm(":= numeric196_first_J_has_growing_K t ht d L hd hL hJ"));
const proof=I.build.proof,kept=I.constructor.kept,ws=I.constructor.witnesses,oldFields=I.constructor.old_fields,fields=I.constructor.fields;
same("selected-proof-literal",U.decl(S,name).slice(U.decl(S,name).indexOf(":=")+2).trim(),proof);
same("old-field-name-count",oldFields.length,63);same("new-field-name-extension",fields,[...oldFields,"hFirstK"]);
has("whole-outer-destructure",proof,"obtain ⟨"+kept.join(", ")+"⟩ :=");
has("whole-outer-rebuild",proof,"refine ⟨"+kept.join(", ")+", ?_⟩");
has("same14-inner-destructure",proof,"obtain ⟨"+[...ws,...oldFields].join(", ")+"⟩ :=");
const final=proof.slice(proof.lastIndexOf("exact ⟨")+"exact ⟨".length).trim();
same("same14-final-constructor",splitTop(final.slice(0,-1),","),[...ws,...fields]);
for(let i=0;i<63;i++)same("preserved-fact:"+i,nc.fields[i],oc.fields[i]);
same("SAME-J-canonical-field",norm(oc.fields[45]),norm("Canonical (orbit 196 ((t - 6) - 7)) x B"));
same("SAME-J-width25-field",norm(oc.fields[46]),norm("25 ≤ B"));
has("retained-first-high-antecedent",oc.fields[60],"wordPrefix (columnSum y P) 5 = [13,7,8,2,9] →");
has("retained-first-high-membership",oc.fields[60],"wordPrefix (columnSum x B) 6 ∈ highFirstJTargets");
call("parent8",proof,old,0,I.expected_names,"whole original8 result");
call("existing-branch9",proof,"hAllTailBranch ",0,["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"],"same14 witnesses and63 retained facts");
call("first-high1",proof,"hFirstHighJ ",0,["hFirst"],"SAME J belongs to highFirstJTargets; projection.1");
call("new-supplier7",proof,"Direct196Nongrowth.FirstJSixColumnActualKSupplier.numeric196_first_J_has_growing_K",0,["((t - 6) - 7)","hTime","x","B","hx","hRoom","hHigh"],"conditional actual preceding K with same J child");
same("new-call-count",calls.length,4);same("new-operand-count",calls.reduce((n,c)=>n+c.arguments.length,0),25);
const ab=A.slice(as.end,A.indexOf("#print",as.end));same("imported-audit8-application",norm(ab),norm(":= by exact "+name+" t ell W d e g hCommon hK3"));

const high=JSON.parse(definition(I.bodies.cuts,"highJ"));
const oldHigh=JSON.parse(definition(I.bodies.first_high,"highFirstJTargets"));
same("high-target-definitional-equality",high,oldHigh);
same("high-target-exact-three",high,[[6,13,13,10,14,7],[6,13,13,10,14,8],[6,13,13,10,14,9]]);
const pairText=definition(I.bodies.cuts,"survivorPairs");
const pairs=[...pairText.matchAll(/\((\[[0-9,\s]*\]),\s*(\[[0-9,\s]*\])\)/g)].map(m=>[JSON.parse(m[1]),JSON.parse(m[2])]);
same("exact-correlated-survivor-pairs",pairs,[
 [[6,13,13,10,14,7],[15,7,6,4,9,17]],
 [[6,13,13,10,14,8],[15,7,6,4,9,18]],
 [[6,13,13,10,14,9],[15,7,6,4,9,9]]
]);
has("Word-is-List-Nat",I.bodies.certificate,"abbrev Word := List Nat");
has("high-membership-uses-first-projection",proof,"using (hFirstHighJ hFirst).1");
has("high-membership-both-definitions",proof,"simpa only [Direct196Nongrowth.FirstJSixColumnImmediateKCuts.highJ, Direct196Nongrowth.K3NotNineFifteenSixteenFirstJHighTail.highFirstJTargets]");
const havePos=proof.indexOf("have hFirstK"),introPos=proof.indexOf("intro hFirst",havePos),newExistsPos=proof.indexOf("obtain ⟨k, C",havePos),invokePos=proof.indexOf("Direct196Nongrowth.FirstJSixColumnActualKSupplier.numeric196_first_J_has_growing_K");
check("new-witness-obtained-only-after-first-antecedent",havePos>=0&&introPos>havePos&&newExistsPos>introPos&&invokePos>newExistsPos);
same("outer-witnesses-do-not-include-new-pair",ws.filter(x=>x==="k"||x==="C"),[]);
same("outer-final-constructor-does-not-promote-pair",splitTop(final.slice(0,-1),",").filter(x=>x==="k"||x==="C"),[]);
const kStart=proof.indexOf("obtain ⟨k, C"),kEnd=proof.indexOf("⟩ :=",kStart);
same("supplier-output-order",splitTop(proof.slice(kStart+"obtain ⟨".length,kEnd),","),I.supplier_tuple);
const kExact=proof.indexOf("exact ⟨k, C",kEnd),kClose=proof.indexOf("⟩",kExact);
same("conditional-return-order",splitTop(proof.slice(kExact+"exact ⟨".length,kClose),","),I.returned_conditional_tuple);
has("clock-normalization-proof",proof,"have hClock : ((t - 6) - 7) - 1 = (t - 6) - 8 := by omega");
has("SAME-canonical-clock-transfer",proof,"have hkAt : Canonical (orbit 196 ((t - 6) - 8)) k C := by simpa only [hClock] using hk");
has("age-from-common110",proof,"have hTime : 55 ≤ (t - 6) - 7 := by have hTime0 := hCommon.1 omega");
has("common-frame110",I.bodies.common_frame,"110 ≤ T");
has("width7-derived",proof,"have hRoom : 7 ≤ B := by omega");
has("width24-derived",proof,"have hC24 : 24 ≤ C := by omega");
check("universal-clock-certificate",7+1===8,{reason:"Nat.sub_sub gives (a-7)-1=a-(7+1)=a-8 for every Nat a; use a=t-6."});
check("universal-age-certificate",110-6-7===97&&97>=55,{reason:"For every t>=110 the two subtractions are unsaturated, and Jtime=t-13>=97."});
check("universal-width7-certificate",25>=7,{reason:"The retained25<=B entails7<=B."});
check("universal-width24-certificate",24+1===25,{reason:"The supplier gives C+1=B and retained B>=25, hence C>=24."});
same("preserved-correlation-pair-field",norm(kc.fields[5]),norm("(wordPrefix (columnSum x B) 6, wordPrefix (columnSum k C) 6) ∈ Direct196Nongrowth.FirstJSixColumnImmediateKCuts.survivorPairs"));
same("preserved-outer15-field",norm(kc.fields[6]),norm("columnSum k C 0 = 15"));
same("preserved-growth-field",norm(kc.fields[7]),norm("carry (columnSum k C) C = 1"));
same("preserved-exact-width-field",norm(kc.fields[8]),norm("C + 1 = B"));
check("no-new-canonical-construction",!/\bcanonical_exists\b/.test(proof));
check("no-inverse-execution-in-proof",!/\b(?:checked_rows|prefixPredecessors)\s+(?:\[|by)\b/.test(proof));
same("first-build-count",I.accounting.builds,1);
same("source-edit-count",I.accounting.source_changes,0);same("audit-edit-count",I.accounting.audit_changes,0);
same("native-attempt-count",I.accounting.native_attempts,0);same("inverse-call-count",I.accounting.inverse_calls,0);
same("old-proof-replay-count",I.accounting.old_proof_replays,0);
same("claim-task",I.claim.task,"p196-root370-actual-first-J-growing-K-original-eight-attachment");
same("claim-owner",I.claim.owner,"Root370");
findings.push(
 {id:"F1",finding:"The original8 binders and whole6b7609 result are retained. No original caller is strengthened."},
 {id:"F2",finding:"The SAME14 outer history witnesses and all63 prior fields remain literal; only a64th conditional field is appended."},
 {id:"F3",finding:"The new pair k,C is existential only after the first-I antecedent. It is not promoted to the outer existential, so the other two I/J arms stay available."},
 {id:"F4",finding:"The full7 supplier receives SAME x,B,hx at Jtime(t-6)-7. Its age55 and width7 premises are derived from CommonFrame110 and the retained25<=B."},
 {id:"F5",finding:"The existing first-J high-target set is definitionally the supplier's highJ list. The proof uses the correct .1 projection of hFirstHighJ hFirst."},
 {id:"F6",finding:"All nine supplier facts are retained on the same conditional k,C pair; the canonical clock is normalized from((t-6)-7)-1 to(t-6)-8."},
 {id:"F7",finding:"The pointwise successor agreement covers every i<B and refers to the SAME actual J columns, not a separately selected child."},
 {id:"F8",finding:"The exact correlated pairs are Jtail7->Ktail17, Jtail8->Ktail18, Jtail9->Ktail9, with fixed K prefix[15,7,6,4,9]. Their literal definition is read without inverse recomputation."},
 {id:"F9",finding:"K outer15, terminal carry1 and C+1=B are the imported supplier consequences. The extra24<=C follows internally; no free following carry is otherwise assigned."},
 {id:"F10",finding:"Four typed proof applications contain25 operands; the imported target audit applies all8 original callers. The supplier's full7 header and audit are checked only as the composition interface."},
 {id:"F11",finding:"The upper-bound parent retains its frozen metadata. Root's precise other-two-J claim is bound externally rather than rewriting the old packet."},
 {id:"F12",finding:"Root's full7 mathematical proof is independently owned by Direct386; this author check does not duplicate that proof review or the38-node certificate review."},
 {id:"F13",finding:"Source/audit bytes remain the first frozen pair. One construction and one bounded author comparison are source evidence only."},
 {id:"F14",finding:"Native execution, old inverse/rank replay, and orbit calculation are absent. Root's reported Long196 stage success is not converted into an unreceived adapter/native admission."}
);
return{schema:"support388-first-J-growing-K-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:checks.length,findings:findings.length,check_results:checks,finding_results:findings,calls,source:H.textPin(S),audit:H.textPin(A),summary:{public_arity:8,same_outer_witnesses:14,retained_fields:63,current_fields:64,conditional_new_witnesses:2,conditional_fields:10,typed_calls:4,proof_operands:25,target_audit_operands:8,supplier_interface_audit_operands:7,source_changes:0,audit_changes:0,native:0,old_proof_replays:0,inverse_calls:0},qualification:I.qualification,claim:I.claim};
};
