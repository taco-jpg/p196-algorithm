function authorGrowingOneS11Following(I) {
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
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i])&&!")]}⟩".includes(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}


function canonTerm(s){
 s=peel(s);
 for(const a of I.nat_applications){const bare=peel(a);s=s.split("("+bare+")").join(bare);}
 return ws(s).replace(/\(\(i\+1\)-1\)/g,"(i+1-1)");
}
function canon(s){
 s=peel(s);
 for(const op of ["∧","∨","→","≤","<","="]){const z=topSplit(s,op);if(z.length>1)return z.map(canon).join(op);}
 return canonTerm(s);
}
function callSlice(proof,C){const re=new RegExp(C.callee.replace(/\./g,"\\.")+"\\b","g"),hits=Array.from(proof.matchAll(re));if(!hits[C.occurrence])throw Error("call "+C.id);return proof.slice(hits[C.occurrence].index);}


for(const[k,b]of Object.entries(I.bodies)){const z=H.textPin(b.raw);ck("pin."+k,eq(z,b.pin),z);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw);
const sig=U.signature(S,I.endpoint),prior=U.signature(B.parent.raw,"growing_one_free_future_joined_range");
const as=U.signature(A.replace(/^example(?=\s)/m,"theorem audit_"+I.endpoint),"audit_"+I.endpoint),fqn=I.module+"."+I.endpoint;
const env=Object.fromEntries(binderRows(sig).map(x=>[x.name,x.type]));
const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n"),fields=topSplit(sig.returnType,"∧");
ck("public.full36",sig.names.length===36&&eq(sig.names,[...prior.names,"hWholeQS"]));
ck("public.old35_binders_literal",eq(sig.groups.slice(0,-1),prior.groups));
ck("public.whole_map_explicit",canon(env.hWholeQS)==="∀j,j<N→nextColumnsqNj=sj");
ck("public.room_unchanged",canon(env.hRoom)==="0<i∧i<N");
ck("public.complete_type",sig.source_type===M.complete_type&&sig.source_type===L.complete_type&&sig.source_type===as.source_type);
ck("public.whole_parent_first",fields.length===2&&peel(fields[0])===prior.returnType);
ck("public.S11_only_conclusion_guard",peel(fields[1])===I.expected_conditional&&!sig.names.includes("hS11"));
ck("source.imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Direct196Nongrowth.GrowingOneFreeFutureJoinedRange","P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet"]));
ck("source.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("source.scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.one_public_one_literal_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===1&&U.decl(S,"back_bit")===U.decl(B.donor.raw,"back_bit"));
ck("source.no_native_admission_terms",!/^\s*(axiom|sorry|admit)\b/m.test(S)&&!S.includes("native_decide"));
ck("proof.frozen",("by\n"+proof)===I.expected_proof);
for(const z of proof.matchAll(/\bhave ([A-Za-z][A-Za-z0-9_]*)\s*:(?!=)\s*([\s\S]*?)\s*:=/g))env[z[1]]=z[2].trim();
env.hS11="s i=11";
const calls=[];let total=0;
for(const C of I.calls){
 const cs=U.signature(B[C.source_key].raw,C.declaration),rows=binderRows(cs),args=parseArgs(callSlice(proof,C),C.callee,C.args.length),sub={},typed=[];
 ck("call."+C.id+".arity",cs.names.length===C.args.length);
 ck("call."+C.id+".operands",eq(args.map(ws),C.args.map(ws)));
 for(let k=0;k<rows.length;k++){const expected=U.replaceNames(rows[k].type,sub),actual=typedRef(args[k],env);ck("call."+C.id+".type."+k,canon(expected)===canon(actual),{term:args[k],expected,actual});sub[rows[k].name]=args[k];typed.push({term:args[k],expected,actual});}
 const ret=U.replaceNames(cs.returnType,sub);
 if(env[C.id])ck("call."+C.id+".return",canon(env[C.id])===canon(ret),{declared:env[C.id],actual:ret});
 env[C.id]=ret;total+=args.length;calls.push({id:C.id,arity:args.length,typed,result:ret});
 if(C.id==="hOld"){
  const a=typedRef("hOld.2.1",env),parts=topSplit(a,"∧"),names=["hSLo","hSHi","hWSmall","hQValues","hAfterRoom","hQFrame","hFuture"];
  ck("retained.freeA_seven_fields",parts.length===7);names.forEach((n,k)=>{env[n]=parts[k];ck("retained.freeA."+n,true,{type:parts[k]});});
  const branches=topSplit(env.hQFrame,"∨"),last=topSplit(branches[1],"∧");
  ck("S11.Q_frame_exact",branches.length===2&&last[0]==="s i=11"&&canon(last.slice(1).join(" ∧ "))===canon(env.hElevenFrame));
  const four=topSplit(env.hElevenFrame,"∧");
  ["hQ9","hQLow","hQBack","hQBackNext"].forEach((n,k)=>{env[n]=four[k];ck("S11.Q_"+n,true,{type:four[k]});});
 }
}
ck("calls.total57",total===57&&L.supplier_arguments===57);
ck("room.derived_from_parent",canon(env.hAfterRoom)==="carryq(i+1)=0→i+1<N"&&proof.includes("have hNextRoom : i+1<N := hAfterRoom hQLow"));
ck("index.pred_cancel",canon(env.hPreviousIndex)==="i+1-1=i"&&proof.includes("simpa only [hPreviousIndex] using hQ9")&&proof.includes("simpa only [hPreviousIndex] using hQBack"));
ck("stronger14.no_added_room",canon(env.hNextRoom)==="i+1<N"&&canon(env.hNextPositive)==="0<i+1");
ck("stronger14.lower_from_S11",canon(env.hQLow)==="carryq(i+1)=0"&&canon(env.hQBack)==="backCarryqNi=1");
ck("stronger14.only_bad_S_bit_branch",proof.includes("by_cases hZero : backCarry s (N+1) (i+1)=0")&&proof.includes("have hOne : backCarry s (N+1) (i+1)=1 := by omega"));
const future=topSplit(env.hFuture,"∨");ck("future.outer_three_families",future.length===3);
const zz=topSplit(future[0],"∧"),zo=topSplit(future[1],"∧"),oz=topSplit(future[2],"∧");
ck("future.zerozero_S1",zz[2]==="s i=1");
const zoc=topSplit(zo[2],"∨"),ozc=topSplit(oz[2],"∨");
ck("future.zeroone_values",eq(zoc.map(x=>topSplit(x,"∧")[0]),["s i=4","s i=5","s i=6","s i=9"]));
ck("future.onezero_values",eq(ozc.map(x=>topSplit(x,"∧")[0]),["s i=9","s i=10","s i=11"]));
const eleven=topSplit(ozc[2],"∧");
ck("future.S11_exact_VW",eleven.length===5&&canon(eleven[3])==="vi=3+backCarrys(N+1)(i+1)"&&canon(eleven[4])==="wi=6+2*backCarrys(N+1)(i+1)+backCarryv(N+1)(i+1)");
ck("future.S11_source_simp",proof.includes("simpa only [hSBackZero, Nat.add_zero] using hVValue")&&proof.includes("simpa only [hSBackZero, Nat.mul_zero, Nat.add_zero] using hWValue"));
ck("future.retained_free_V_after",canon(env.hVBit)==="backCarryv(N+1)(i+1)≤1"&&!sig.binderText.includes("backCarry v (N+1) (i+1)="));
const lower=[1,0,-6],upper=[-1,0,7],eqW=[1,-1,-6],betaNonnegative=[0,1,0],betaUpper=[0,-1,1];
ck("allNat.W_lower_certificate",eq(lower,eqW.map((a,i)=>a+betaNonnegative[i])),{variables:["W","beta","constant"],equality:eqW,nonnegative:betaNonnegative,result:lower});
ck("allNat.W_upper_certificate",eq(upper,eqW.map((a,i)=>-a+betaUpper[i])),{variables:["W","beta","constant"],equality:eqW,nonnegative:betaUpper,result:upper});
const ten=topSplit(topSplit(fields[1],"→")[1],"∧"),terms=["hQ9","hQLow","hQBack","hQBackNext","hNextRoom","hSBackZero","hVWValues.1","hVWValues.2"];
ck("return.conditional_ten",ten.length===10);
for(let k=0;k<terms.length;k++)ck("return.field."+k,canon(typedRef(terms[k],env))===canon(ten[k]),{term:terms[k],expected:ten[k]});
ck("return.W_interval",canon(ten[8])==="6≤wi"&&canon(ten[9])==="wi≤7");
const auditArgs=parseArgs(A,fqn,36);
ck("audit.all36_applied",eq(auditArgs,sig.names));
ck("audit.one_query",eq(Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("source.no_queries",!/^#print axioms/m.test(S));
ck("dependency.parent_author_only_retained",M.dependencies.joined35.independent==="PENDING");
const sp=JSON.parse(B.strong_peer.raw),fp=JSON.parse(B.free_peer.raw);
ck("dependency.stronger258_reused",sp.checks===258&&sp.findings===16&&sp.source.git_blob===B.strong.pin.git_blob);
ck("dependency.freeA3068_late_binding",fp.checks===3068&&fp.findings===16&&fp.source.git_blob==="1f826e025f18c75094acf192b43d23efed975579");
const observations=[
 "Full36 retains every full35 caller and adds only the explicit SAME whole Q→S map.",
 "The complete joined35 result is returned unchanged; S11 is conclusion-side only.",
 "S11 selects retained Q9, ordinary nextQ0, reflected current/nextQ1.",
 "Strict room i+1<N is derived from the retained freeA next-zero-carry endpoint.",
 "The existing stronger fourteen-argument theorem applies at i+1 with the predecessor index normalized internally.",
 "The theorem is invoked only under the contrary following S reflected-one branch, deriving following S reflected zero.",
 "The unchanged nine future families leave only the S11 arm, hence V3 and W=6+following V reflected bit.",
 "Following V reflected carry remains free. Its original admissibility bound gives W6..7 by two exact all-Nat linear identities.",
 "All four new supplier applications,57 operands and the complete36-argument audit are checked.",
 "The single private helper is literal from the range13 donor; no old helper, ray or parent mathematics is replayed.",
 "FreeA independent3068 is bound after the unchanged parent35 freeze; joined35 remains independently pending at this source freeze.",
 "The temporary priority pause is preserved; no source/audit correction or native execution occurred."
];
return{schema:"p196-growing-one-S11-following-source-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:388,module:I.module,endpoint:I.endpoint,source:B.source.pin,audit:B.audit.pin,checks:results.length,findings:observations.length,public_arguments:36,supplier_calls:4,supplier_arguments:57,audit_arguments:36,complete_type:sig.source_type,calls,observations,checks_detail:results,source_corrections:0,audit_corrections:0,native:{execution:null,object:null,admission:null,activation:null}};

}
