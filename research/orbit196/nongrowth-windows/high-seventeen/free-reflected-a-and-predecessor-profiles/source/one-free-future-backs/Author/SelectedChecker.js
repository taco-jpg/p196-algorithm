function authorGrowingOneFreePorts21(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const results=[];function ck(name,ok,evidence){results.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
function topSplit(s,token){s=peel(s);let d=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.startsWith(token,i)){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}out.push(s.slice(last).trim());return out;}
function binderRows(sig){const out=[];for(const group of sig.groups){const x=group.slice(1,-1),k=x.indexOf(":");for(const n of x.slice(0,k).trim().split(/\s+/))out.push({name:n,type:x.slice(k+1).trim()});}return out;}
function typedRef(s,env){s=s.trim();if(env[s])return env[s];const nterm=ws(peel(s));if(["qi","si","vi","wi","carryq(i+1)","carrys(i+1)","carryv(i+1)","backCarryqNi","backCarryqN(i+1)","backCarrys(N+1)(i+1)","backCarryv(N+1)(i+1)"].includes(nterm)){if(["q","s","v","w"].some(n=>env[n]!=="Nat → Nat")||env.i!=="Nat"||env.N!=="Nat")throw Error("Nat term context");return "Nat";}if(s.startsWith("⟨")&&s.endsWith("⟩"))return topSplit(s.slice(1,-1),",").map(t=>typedRef(t,env)).join(" ∧ ");if(/^[A-Za-z0-9_+*\- ()]+$/.test(s)&&Array.from(s.matchAll(/[A-Za-z_][A-Za-z0-9_]*/g),m=>m[0]).every(n=>env[n]==="Nat"))return "Nat";const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(s);if(m){let t=(I.projection_expansions||{})[m[1]]||env[m[1]];if(!t)throw Error("unknown projection "+s);for(const bit of s.slice(m[1].length).split(".").filter(Boolean)){const a=topSplit(t,"∧");if(a.length<2)throw Error("projection on nonconjunction "+s);t=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return t;}throw Error("unrecognized term "+s);}
function parseArgs(text,callee,n){
 const at=text.indexOf(callee);if(at<0)throw Error("callee missing "+callee);
 let i=at+callee.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}


function canon(s){
 s=ws(peel(s)).replace(/(?<![0-9])0\+/g,"");
 const atoms=["backCarrys(N+1)(i+1)","backCarryv(N+1)(i+1)","backCarryw(N+1)(i+1)","backCarryqN(i+1)","backCarryqNi","carryq(i+1)","carrys(i+1)","carryv(i+1)","qi","si","vi","wi"];
 for(let repeat=0;repeat<4;repeat++)for(const a of atoms)s=s.split("("+a+")").join(a);
 return s.replace(/(?<![0-9])0\+/g,"");
}
function callSlice(proof,C){
 const re=new RegExp("\\b"+C.callee+"\\b","g"),hits=Array.from(proof.matchAll(re));
 if(!hits[C.occurrence])throw Error("call occurrence "+C.id);
 return proof.slice(hits[C.occurrence].index);
}
for(const[k,b]of Object.entries(I.bodies)){const p=H.textPin(b.raw);ck("pin."+k,eq(p,b.pin)||p.git_blob===b.pin.git_blob&&p.sha256===b.pin.sha256&&p.bytes===b.pin.bytes,p);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,F=B.foundation.raw;
const M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw),BR=JSON.parse(B.build_receipt.raw),AM=JSON.parse(B.arithmetic_manifest.raw),AI=JSON.parse(B.arithmetic_input.raw);
const sig=U.signature(S,I.endpoint),aud=U.signature(A,"audit_"+I.endpoint),base=U.signature(B.base.raw,"growing_one_with_zero_future_backs_ports"),fqn=I.module+"."+I.endpoint;
ck("public.full21",sig.names.length===21&&eq(sig.names,I.arguments));
ck("public.metadata_type",sig.source_type===M.complete_type);
ck("public.ledger_type",sig.source_type===L.complete_type);
const oldBack="(hBack : backCarry q N (i-1)=0 ∧\n      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧\n      backCarry w (N+1) i=0)";
const newBack="(hBack : backCarry q N (i-1)=0 ∧ backCarry w (N+1) i=0)";
ck("domain.only_remove_current_SV_zero",base.binderText.replace(oldBack,newBack).trim()===sig.binderText.trim()&&base.binderText.includes(oldBack));
ck("domain.inverse_exact",L.domain_change.original_binders===base.binderText&&L.domain_change.selected_binders===sig.binderText);
const env=Object.fromEntries(binderRows(sig).map(r=>[r.name,r.type]));
ck("domain.current_backs_free",!env.hBack.includes("backCarry s")&&!env.hBack.includes("backCarry v"));
ck("domain.same_room",canon(env.hRoom)==="0<i∧i<N");
ck("domain.only_current_guard",sig.names.filter(n=>/Guard/.test(n)).length===1&&!env.hGuard.includes("s (i+1)"));
ck("source.Foundation_only",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
ck("source.scopes",S.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("source.one_public_seven_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===7);
for(const n of ["back_bit","nongrowing_balance","growing_balance","column_constraints"]){
 const d=U.decl(S,n);ck("literal."+n,d===U.decl(B.donor.raw,n));
 const m=M.helpers.find(x=>x.name===n);ck("literal.pin."+n,H.textPin(d).git_blob===m.pin.git_blob&&m.donor.git_blob===B.donor.pin.git_blob);
}
for(const n of M.private_scalar_names)ck("new.scalar."+n,U.decl(S,n)===U.decl(I.expected.scalar,n));
const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n");
ck("proof.complete_body",proof===I.expected.proof);
for(const m of proof.matchAll(/\bhave ([A-Za-z][A-Za-z0-9_]*)\s+:\s+([\s\S]*?)\s+:=/g))env[m[1]]=m[2].trim();
Object.assign(env,{hQLow:"carry q i=0",hSLow:"carry s i=1",hVLow:"carry v i=0",hQBackPrevious:"backCarry q N (i-1)=0",hWBack:"backCarry w (N+1) i=0"});
const calls=[];let total=0;
for(const C of I.calls){
 const cs=U.signature(B[C.source_key].raw,C.declaration),rows=binderRows(cs),args=parseArgs(callSlice(proof,C),C.callee,C.args.length),sub={},typed=[];
 ck("call."+C.id+".arity",cs.names.length===C.args.length);ck("call."+C.id+".arguments",eq(args.map(ws),C.args.map(ws)));
 for(let k=0;k<rows.length;k++){
   const arg=args[k],expected=U.replaceNames(rows[k].type,sub);let actual;
   if(ws(arg)==="(byomega)"){ck("proof."+C.id+".room",canon(expected)==="i<(N+1)");actual="i<(N+1)";}
   else if(arg.includes("by simpa only [hSLow,hVLow,Nat.zero_add]")){
     actual=env.hGuard.replace(/carry s i/g,"1").replace(/carry v i/g,"0");
     ck("proof."+C.id+".guard_rewrites",canon(env.hLow)==="carryqi=0∧carrysi=1∧carryvi=0");
   }else if(arg.includes("by simpa only [hEleven]")){
     actual=env.hQEq.replace(/s i/g,"11");ck("proof."+C.id+".eleven_context",proof.includes("by_cases hEleven : s i=11"));
   }else actual=typedRef(arg,env);
   ck("type."+C.id+"."+k,canon(actual)===canon(expected),{argument:arg,expected,actual});sub[rows[k].name]=arg;typed.push({argument:arg,expected,actual});
 }
 env[C.id]=U.replaceNames(cs.returnType,sub);calls.push({id:C.id,arity:args.length,typed,result:env[C.id]});total+=args.length;
}
ck("calls.total74",total===74);
ck("constraints.same_current_rewrites",proof.includes("rw [hQLow] at hQColumn hQC")&&proof.includes("rw [hSLow] at hSC")&&proof.includes("rw [hVLow] at hVC")&&proof.includes("rw [hWBack] at hWC"));
ck("balances.same_maps",proof.includes("rw [hQS,hQPrevious,hQLow,hQBackPrevious] at hQBalance")&&proof.includes("rw [hSV,hSLow] at eSV")&&proof.includes("rw [hVW,hVLow] at eVW"));
const fields=topSplit(sig.returnType,"∧"),tupleText=proof.slice(proof.lastIndexOf("  exact ⟨")).trim(),tuple=topSplit(tupleText.slice("exact ⟨".length,-1),",");
ck("return.top_fields7",fields.length===7&&M.top_level_fields===7&&tuple.length===7);
for(let k=0;k<7;k++)ck("return.field."+k,canon(typedRef(tuple[k],env))===canon(fields[k]),{term:tuple[k],expected:fields[k],actual:typedRef(tuple[k],env)});
ck("return.q_profile_exact",canon(fields[5])===canon(I.expected.q_type));
ck("return.future_profile_exact",canon(fields[6])===canon(I.expected.future_type));
const future=topSplit(fields[6],"∨");
ck("future.current_pairs3",future.length===3&&eq(L.current_back_cases,[[0,0],[0,1],[1,0]]));
const z=topSplit(future[0],"∧"),o=topSplit(future[1],"∧"),t=topSplit(future[2],"∧");
ck("future.00_fields7",z.length===7&&canon(z[0])==="backCarrys(N+1)i=0"&&canon(z[1])==="backCarryv(N+1)i=0"&&canon(z[2])==="si=1");
ck("future.01_header",o.length===3&&canon(o[0])==="backCarrys(N+1)i=0"&&canon(o[1])==="backCarryv(N+1)i=1");
ck("future.10_header",t.length===3&&canon(t[0])==="backCarrys(N+1)i=1"&&canon(t[1])==="backCarryv(N+1)i=0");
const one=topSplit(o[2],"∨"),two=topSplit(t[2],"∨");
ck("future.01_S_values",eq(one.map(a=>canon(topSplit(a,"∧")[0])),["si=4","si=5","si=6","si=9"]));
ck("future.10_S_values",eq(two.map(a=>canon(topSplit(a,"∧")[0])),["si=9","si=10","si=11"]));
const four=topSplit(one[0],"∧"),fourCases=topSplit(four[2],"∨");
ck("future.Sfour_split2",four.length===3&&fourCases.length===2);
ck("future.total_nine_families",1+2+3+3===M.future_families&&L.future_families===9);
ck("future.no_afterQ_global_assignment",!fields.slice(0,5).some(x=>/backCarry q N \(i\+1\)=/.test(x)));
ck("room.conditional_only",canon(fields[4])==="carryq(i+1)=0→i+1<N"&&canon(env.hRoom)==="0<i∧i<N");
ck("room.actual_terminal",proof.includes("have hTerminal : carry q N=0 := by simpa only [hEq] using hZero"));
ck("arithmetic.selected_source",AI.scope.source.git_blob===B.source.pin.git_blob);
ck("arithmetic.metrics",AM.checks===599&&AM.implications===36&&AM.negated_clauses===551);
ck("arithmetic.complete_ten_parts",AM.parts.length===10&&AM.parts.every(p=>p.whole_readback===true));
ck("arithmetic.no_state_census",AI.scope.new_cases_only===true&&AI.cases.every(c=>c.bits.every(b=>["b","ns","nv"].includes(b))));
ck("arithmetic.small_profile_contract",eq(AI.cases.find(c=>c.id==="growing_one_small_profile_core").positive,["1≤s","s≤10","a≤18","n≤1","b≤1","d≤1","10*n≤a","a≤10*n+9","10*b≤a+d","a+d≤10*b+9","s+10*n=a+1+b"]));
ck("arithmetic.small_profile_targets",AI.cases.find(c=>c.id==="growing_one_small_profile_core").target==="n=b ∧ a+1=s+9*b"&&AI.cases.find(c=>c.id==="growing_one_small_profile_Sone").target==="a=0 ∧ n=0 ∧ b=0"&&AI.cases.find(c=>c.id==="growing_one_small_profile_Sten_backzero").target==="d=0");
ck("arithmetic.eleven_target",AI.cases.find(c=>c.id==="growing_one_eleven_profile").target==="a=9 ∧ n=0 ∧ b=1 ∧ d=1");
const ids=AI.cases.map(c=>c.id);
for(const id of ["guard_remainder_zero","guard_remainder_one","guard_remainder_two_impossible","guard_remainder_four","future_00","future_01_Sfour_u0","future_01_Sfour_u1","future_01_Sfive","future_01_Ssix","future_01_Snine","future_10_Snine","future_10_Sten","future_10_Seleven","future_11_impossible"])ck("arithmetic.coverage."+id,ids.includes(id));
const common=["1≤s","s≤11","w≤9","s≤18","v≤18","ns≤1","nv≤1","x≤1","b≤1","u≤1","z≤1","10*ns≤s+1","s+1≤10*ns+9","10*x≤s+u","s+u≤10*x+9","10*nv≤v","v≤10*nv+9","10*b≤v+z","v+z≤10*b+9","v+10*(ns+x)=2*s+1+u","w+10*(nv+b)=2*v+z"];
for(const c of AI.cases.filter(c=>c.id.startsWith("future_")))ck("arithmetic.same_constraints."+c.id,common.every(p=>c.positive.includes(p)));
const comp=AI.cases.find(c=>c.id==="future_00").derived_premises[0];ck("arithmetic.derived_integer_cut",comp.source==="future_00_integer_intermediates"&&eq(comp.facts,["s=1","ns=0","nv=0"]));
ck("audit.full21",aud.names.length===21&&eq(aud.names,I.arguments)&&canon(aud.source_type)===canon(sig.source_type));
ck("audit.full_application",eq(parseArgs(A,fqn,21),I.arguments));
ck("audit.import",A.startsWith("import "+I.module+"\n"));
ck("source.axiom_query",eq(Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("audit.axiom_query",eq(Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("source.no_sorry_axiom",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(S+"\n"+A));
ck("build.saved_before_once",BR.saved_and_read_before_execution===true&&BR.builds===1);
ck("qualification.explicit_old_gap",JSON.parse(B.base_qualification.raw).status==="VALID_CONDITIONAL_SOURCE_ONLY_ACTUAL_INLET_UNRESOLVED");
ck("no_native_promotion",M.status==="SOURCE_ONLY_UNCOMPILED"&&Object.values(M.native).every(v=>v===null));
const findings=[
"Only the two additional current S/V zero-back assumptions are removed; every other original21 caller, SAME map, width, clock, and current guard is retained.",
"Four private Foundation transition helpers are literal from the reviewed4d074 donor; no old proof suite is rerun.",
"The previous-Q-one growing balance and actual column equation imply1<=S<=11 independently of the free S/V current reflected carries.",
"The current W reflected zero yields W<=9 through its actual reflected constraint.",
"The current raw guard restricts S to1,4,5,6,9,10,11; no following guard is introduced.",
"For S<=10, next lower Q equals current reflected Q and Q+1=S+9*backQ, with exact S1 and S10 boundary conditions.",
"For S11, Q9/current reflected1/next lower0/next reflected1 are all forced.",
"The complete Q set is0,3,4,5,8,9,12,13,14,17,18, with its phase correlations retained.",
"The only possible current reflected S/V pairs are00,01,10;11 is contradictory.",
"Nine exact future families retain every unforced following reflected S/V bit, including both S4 subcases and both distinct S9 rows.",
"All74 new supplier operands and21 audit operands are explicitly checked against their source types.",
"Thirty-six new all-Nat implications and551 negated clauses were checked separately; no coefficient-word, orbit, or graph enumeration was run.",
"Two arithmetic-certificate failures are preserved. The selected composition derives its intermediate S1/ns0/nv0 before reusing them, adding no caller premise.",
"Conditional next room follows only when next lower Q is zero; no global extra room is assumed.",
"The old conditional A21 and its unresolved inlet qualification remain unchanged; this weaker-domain successor handles the free current ports directly.",
"All claims are SOURCE_ONLY_UNCOMPILED. Actual24 attachment and the separate upstream D/U/R continuation remain with their assigned owners."
];
return{schema:"p196-growing-one-free-future-source-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:"Support388",module:I.module,endpoint:I.endpoint,source:B.source.pin,audit:B.audit.pin,checks:results.length,findings:findings.length,public_arguments:21,supplier_arguments:total,audit_arguments:21,top_level_fields:7,future_families:9,complete_type:sig.source_type,call_ledger:calls,arithmetic:I.arithmetic_binding,observations:findings,checks_detail:results,old_proofs_replayed:false,source_corrections:0,audit_corrections:0,native:{execution:null,object:null,admission:null,activation:null}};
}
