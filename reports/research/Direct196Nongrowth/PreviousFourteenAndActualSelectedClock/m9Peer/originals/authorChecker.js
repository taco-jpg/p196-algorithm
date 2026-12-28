function authorPreviousNineMixedZero(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const results=[];function ck(name,ok,evidence){results.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
function topSplit(s,token){s=peel(s);let d=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.startsWith(token,i)){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}out.push(s.slice(last).trim());return out;}
function binderRows(sig){const out=[];for(const group of sig.groups){const x=group.slice(1,-1),k=x.indexOf(":");for(const n of x.slice(0,k).trim().split(/\s+/))out.push({name:n,type:x.slice(k+1).trim()});}return out;}
function natTerm(s,env){
 s=peel(s);
 if(/^\d+$/.test(s))return true;
 if(env[s]==="Nat")return true;
 if(/^[A-Za-z0-9_+*\- ()]+$/.test(s)&&Array.from(s.matchAll(/[A-Za-z_][A-Za-z0-9_]*/g),m=>m[0]).every(n=>env[n]==="Nat"))return true;
 const f=/^([A-Za-z][A-Za-z0-9_]*)\s+([\s\S]+)$/.exec(s);
 if(f&&ws(env[f[1]]||"")==="Nat→Nat")return natTerm(f[2],env);
 for(const [fn,n] of [["carry",2],["backCarry",3]]){
  if(s.startsWith(fn+" ")){const ar=parseArgs(s,fn,n);return ws(env[ar[0]]||"")==="Nat→Nat"&&ar.slice(1).every(z=>natTerm(z,env));}
 }
 return false;
}
function typedRef(s,env){
 s=s.trim();if(env[s])return env[s];
 if(natTerm(s,env))return "Nat";
 const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(s);
 if(m){let t=env[m[1]];if(!t)throw Error("unknown projection "+s);for(const bit of s.slice(m[1].length).split(".").filter(Boolean)){const z=topSplit(t,"∧");if(z.length<2)throw Error("projection on nonconjunction "+s);t=bit==="1"?z[0]:z.slice(1).join(" ∧ ");}return t;}
 throw Error("unrecognized term "+s);
}
function parseArgs(text,callee,n){
 const at=text.indexOf(callee);if(at<0)throw Error("callee missing "+callee);
 let i=at+callee.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}


function canonTerm(s){
 s=peel(s);
 for(const a of I.nat_applications){const bare=peel(a);s=s.split("("+bare+")").join(bare);}
 return ws(s);
}
function canon(s){
 s=peel(s);
 for(const op of ["∧","∨","→","≤","<","="]){const z=topSplit(s,op);if(z.length>1)return z.map(canon).join(op);}
 return canonTerm(s);
}
function callSlice(proof,C){const re=new RegExp(C.callee.replace(/\./g,"\\.")+"\\b","g"),hits=Array.from(proof.matchAll(re));if(!hits[C.occurrence])throw Error("call "+C.id);return proof.slice(hits[C.occurrence].index);}

for(const[k,b]of Object.entries(I.bodies)){const z=H.textPin(b.raw);ck("pin."+k,eq(z,b.pin),z);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw);
const sig=U.signature(S,I.endpoint),as=U.signature(A.replace(/^example(?=\s)/m,"theorem audit_"+I.endpoint),"audit_"+I.endpoint);
const env=Object.fromEntries(binderRows(sig).map(x=>[x.name,x.type]));
const fqn=I.module+"."+I.endpoint,proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n");
ck("public.full17",sig.names.length===17&&eq(sig.names,I.arguments));
ck("public.full_type_metadata_ledger_audit",sig.source_type===M.complete_type&&sig.source_type===L.complete_type&&sig.source_type===as.source_type);
ck("public.false",sig.returnType==="False");
ck("source.Foundation_only",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
ck("source.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("source.open_scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.autoImplicit_false",S.includes("set_option autoImplicit false"));
ck("source.one_public_six_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===6);
ck("source.no_admission_terms",!/^\s*(axiom|sorry|admit)\b/m.test(S)&&!S.includes("native_decide"));
ck("audit.import",A.startsWith("import "+I.module+"\n"));
ck("audit.one_full_example",Array.from(A.matchAll(/^example\b/gm)).length===1);
ck("audit.one_FQN_axiom_query",eq(Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("source.no_axiom_queries",Array.from(S.matchAll(/^#print axioms/gm)).length===0);
for(const n of I.helpers){const d=U.decl(S,n);ck("helper.literal."+n,d===U.decl(B.donor.raw,n));ck("helper.pin."+n,eq(H.textPin(d),M.helpers.find(x=>x.name===n).computed_body));}
for(const n of ["previous_nine_output_lower","nine_zero_ports"]){const x=U.signature(S,n),e=I.scalar_types[n];ck("new_scalar."+n+".full_type",x.source_type===e);ck("new_scalar."+n+".omega_body",U.decl(S,n).endsWith(":= by\n  omega\n"));}
ck("domain.admissibilities",canon(env.hm)==="AdmissibleNm"&&canon(env.hk)==="Admissible(N+1)k"&&canon(env.hj)==="Admissible(N+1)j");
ck("domain.room",canon(env.hRoom)==="0<i∧i<N");
ck("domain.maps_current_only",canon(env.hMK)==="nextColumnsmNi=ki"&&canon(env.hKJ)==="nextColumnsk(N+1)i=ji"&&!sig.binderText.includes("∀"));
ck("domain.clocks",canon(env.hMGrow)==="carrymN=1"&&canon(env.hKNG)==="carryk(N+1)=0");
ck("domain.previous_nine",canon(env.hPrevious)==="m(i-1)=9");
ck("domain.lower_mixed",canon(env.hLow)==="carrymi=1∧carryki=0");
ck("domain.previous_M_back_zero",canon(env.hBackPrevious)==="backCarrymN(i-1)=0");
ck("domain.current_KJ_back_zero",canon(env.hBack)==="backCarryk(N+1)i=0∧backCarryj(N+1)i=0");
ck("domain.no_current_M_back_or_future_guard_assumption",!sig.names.some(x=>/Guard|Next|Tail/.test(x))&&!sig.binderText.includes("backCarry m N i="));
ck("proof.complete_frozen","by\n"+proof===I.expected_proof);
for(const z of proof.matchAll(/\bhave ([A-Za-z][A-Za-z0-9_]*)\s*:(?!=)\s*([\s\S]*?)\s*:=/g))env[z[1]]=z[2].trim();
const calls=[];let total=0;
for(const C of I.calls){
 const cs=U.signature(S,C.callee),rows=binderRows(cs),args=parseArgs(callSlice(proof,C),C.callee,C.args.length),sub={},typed=[];
 ck("call."+C.id+".arity",cs.names.length===C.args.length);
 ck("call."+C.id+".operands",eq(args.map(ws),C.args.map(ws)));
 for(let k=0;k<rows.length;k++){
  const expected=U.replaceNames(rows[k].type,sub),actual=typedRef(args[k],env);
  ck("call."+C.id+".type."+k,canon(expected)===canon(actual),{term:args[k],expected,actual});
  sub[rows[k].name]=args[k];typed.push({term:args[k],expected,actual});
 }
 const ret=U.replaceNames(cs.returnType,sub);
 if(C.local_names){
  const z=topSplit(ret,"∧");ck("call."+C.id+".nine_fields",z.length===9&&C.local_names.length===9);
  C.local_names.forEach((n,k)=>{env[n]=z[k];ck("rcases."+C.id+"."+k,proof.includes(n),{local:n,type:z[k]});});
 }else if(env[C.id])ck("call."+C.id+".declared_return",canon(env[C.id])===canon(ret),{declared:env[C.id],actual:ret});
 else env[C.id]=ret;
 total+=args.length;calls.push({id:C.id,arity:args.length,typed,result:ret});
}
ck("calls.total38",total===38&&L.supplier_arguments===38);
const transformed=[
 ["hMOrdinary",env.hMLower,{"carry m i":"1"}],
 ["hKReflectedUpper",env.hKBackUpper,{"backCarry k (N+1) i":"0"}],
 ["hJReflectedUpper",env.hJBackUpper,{"backCarry j (N+1) i":"0"}],
 ["hKOrdinary",env.hKLower,{"carry k i":"0","k i":"9"}],
 ["hKReflected",env.hKReflectedUpper,{"k i":"9"}]
];
function normalZero(s){return s.replace(/10\*0\+9/g,"9").replace(/9\+0/g,"9");}
for(const[n,t,repl]of transformed){let x=t;for(const[k,v]of Object.entries(repl))x=x.split(k).join(v);ck("rewrite."+n,normalZero(canon(x))===canon(env[n]),{before:t,after:x,target:env[n]});}
ck("rewrite.M_growing_exact",proof.includes("rw [hMK, hPrevious, hLow.1, hBackPrevious] at hMG"));
ck("rewrite.K_nongrowing_exact",proof.includes("rw [hKJ, hLow.2, hBack.1, hKNine, hKPorts.1, hKPorts.2] at hKG"));
ck("chain.M_ordinary_exact",canon(env.hMOrdinary)==="10*carrym(i+1)≤mi+1");
ck("chain.M_growing_exact",canon(env.hMGEquation)==="ki+10*carrym(i+1)=mi+10+backCarrymNi");
ck("chain.K_lower_nine",canon(env.hKNineLower)==="9≤ki");
ck("chain.K_nine",canon(env.hKNine)==="ki=9");
ck("chain.next_K_ports_zero",canon(env.hKPorts)==="carryk(i+1)=0∧backCarryk(N+1)(i+1)=0");
ck("chain.J_eighteen",canon(env.hJEighteen)==="ji=18");
ck("chain.J_reflected_upper",canon(env.hJReflectedUpper)==="ji+backCarryj(N+1)(i+1)≤9");
const ai=JSON.parse(B.arithmetic_input.raw),ar=JSON.parse(B.arithmetic_report.raw);
ck("arithmetic.only_six_new",ai.cases.length===6&&ar.implications===6&&ar.counterexample_clauses===13&&ar.checks.length===13&&ar.old_cases_executed===false);
ck("arithmetic.exact_case_binding",eq(ai.cases.map(c=>c.id),ar.proofs.map(c=>c.id)));
for(const c of ai.cases){const r=ar.proofs.find(x=>x.id===c.id);ck("arithmetic."+c.id+".contract",eq(c.positive,r.positive)&&c.target===r.target);ck("arithmetic."+c.id+".all_unbounded_runs",r.runs.every(x=>x.proved)&&r.bits.length===0);}
ck("arithmetic.new_lower_original_premises",eq(ai.cases[0].positive,["10*n≤m+1","k+10*n=m+10+b"])&&ai.cases[0].target==="9≤k");
ck("arithmetic.new_ports_original_premises",eq(ai.cases[1].positive,["10*n≤9","9+b≤9"])&&ai.cases[1].target==="n=0 ∧ b=0");
const auditArgs=parseArgs(A,fqn,17);
ck("audit.all17_applied",eq(auditArgs,sig.names));
const observations=[
 "The single public theorem keeps exactly seventeen arguments, the current two maps and strict original room.",
 "Only accepted Foundation is imported. Four physical helpers are literal from the already-reviewed4d074 donor.",
 "The mixed-five/six donor and zero-ray have different hypotheses; no exact current-only exported obstruction was identified in the bounded held-source check.",
 "M current reflected carry remains free. Its nonnegativity helps the ordinary-column lower bound force K≥9.",
 "Current K reflected zero gives K≤9 and therefore K9 without any future guard.",
 "K lower zero and reflected zero then derive both following K carries zero.",
 "The SAME nongrowing K→J map forces J18, inconsistent with the reflected J upper bound.",
 "Two new tiny Nat scalar contracts and four public normalization/consequence clauses were checked over all naturals, with no bounded enumeration.",
 "Every one of the seven new proof calls, all38 operands and the complete17-argument imported audit are checked.",
 "No parent proof, ray induction, native compiler, provider or original actual24 source was executed.",
 "The earlier29 draft is not a dependency. Joined35 stays frozen and the S11 following draft remains separately author-pending.",
 "One source construction; no selected source/audit correction. Independent and native gates remain open."
];
return{schema:"p196-previous-nine-mixed-zero-source-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:388,module:I.module,endpoint:I.endpoint,source:B.source.pin,audit:B.audit.pin,checks:results.length,findings:observations.length,public_arguments:17,supplier_calls:calls.length,supplier_arguments:38,audit_arguments:17,complete_type:sig.source_type,call_ledger:calls,new_arithmetic:{checks:13,implications:6,negated_clauses:13,code:I.arithmetic_binding.code,input:B.arithmetic_input.pin,report:B.arithmetic_report.pin},observations,checks_detail:results,source_corrections:0,audit_corrections:0,native:{execution:null,object:null,admission:null,activation:null}};
}
