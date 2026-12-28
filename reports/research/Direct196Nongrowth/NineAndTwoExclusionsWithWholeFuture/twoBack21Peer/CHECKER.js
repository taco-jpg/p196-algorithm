function reviewGrowingTwoZero21(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const results=[];function ck(name,ok,evidence){results.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
function topSplit(s,token){s=peel(s);let d=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.startsWith(token,i)){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}out.push(s.slice(last).trim());return out;}
function binderRows(sig){const out=[];for(const group of sig.groups){const x=group.slice(1,-1),k=x.indexOf(":");for(const n of x.slice(0,k).trim().split(/\s+/))out.push({name:n,type:x.slice(k+1).trim()});}return out;}
function typedRef(s,env){s=s.trim();if(env[s])return env[s];if(s.startsWith("⟨")&&s.endsWith("⟩"))return topSplit(s.slice(1,-1),",").map(t=>typedRef(t,env)).join(" ∧ ");if(/^\(N\+1\)$/.test(ws(s)))return "Nat";const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(s);if(m){let t=env[m[1]];if(!t)throw Error("unknown projection "+s);for(const bit of s.slice(m[1].length).split(".").filter(Boolean)){const a=topSplit(t,"∧");if(a.length<2)throw Error("projection on nonconjunction "+s);t=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return t;}throw Error("unrecognized term "+s);}
function parseArgs(text,callee,n){
 const at=text.indexOf(callee);if(at<0)throw Error("callee missing "+callee);
 let i=at+callee.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}
for(const [k,b] of Object.entries(I.bodies)){const got=H.textPin(b.raw);ck("pin."+k,got.git_blob===b.pin.git_blob&&got.sha256===b.pin.sha256&&got.bytes===b.pin.bytes,got);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,F=B.foundation.raw,M=JSON.parse(B.metadata.raw),Pkg=JSON.parse(B.first_package.raw);
const sig=U.signature(S,I.endpoint),audit=U.signature(A,"audit_"+I.endpoint),pubRows=binderRows(sig),env=Object.fromEntries(pubRows.map(r=>[r.name,r.type])),fqn=I.module+"."+I.endpoint;
ck("public.arity21",sig.names.length===21);ck("public.names",eq(sig.names,I.arguments),sig.names);
for(let k=0;k<I.arguments.length;k++)ck("public.argument."+k,sig.names[k]===I.arguments[k]);
ck("public.False",sig.returnType==="False");ck("metadata.complete_type",sig.source_type===M.complete_type);
ck("metadata.exact_pins",M.source.git_blob===B.source.pin.git_blob&&M.audit.git_blob===B.audit.pin.git_blob);
ck("source.imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards","P196.Direct196Nongrowth.NongrowingFourTenSmallFuture"]));
ck("source.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("source.opens",S.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.one_public_one_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===1);
const helper=U.decl(S,"growing_balance"),donor=U.decl(B.balance_donor.raw,"growing_balance");
ck("helper.literal",helper===donor);ck("helper.metadata_terminalLF",H.textPin(helper.trimEnd()).git_blob===M.literal_helper.pin.git_blob);
ck("helper.same_accepted233_body",helper===U.decl(B.source233.raw,"growing_balance"));
const guards={raw:env.hGuard,previous:env.hQPrevious,low:env.hLow,back:env.hBack};
ck("caller.strict_room",ws(env.hRoom)==="0<i∧i<N");
ck("caller.Q_admissibility",ws(env.hq)==="AdmissibleNq");
ck("caller.three_future_widths",["hs","hv","hw"].every((n,k)=>ws(env[n])==="Admissible(N+1)"+["s","v","w"][k]));
ck("caller.maps",ws(env.hQS)==="nextColumnsqNi=si"&&ws(env.hSV)==="nextColumnss(N+1)i=vi"&&ws(env.hVW)==="nextColumnsv(N+1)i=wi");
ck("caller.clocks",ws(env.hQGrow)==="carryqN=1"&&ws(env.hSNG)==="carrys(N+1)=0"&&ws(env.hVNG)==="carryv(N+1)=0");
ck("caller.previousQtwo",ws(env.hQPrevious)==="q(i-1)=2");
ck("caller.lows",ws(env.hLow)==="carryqi=0∧carrysi=1∧carryvi=0");
ck("caller.backs",ws(env.hBack)==="backCarryqN(i-1)=0∧backCarrys(N+1)i=0∧backCarryv(N+1)i=0∧backCarryw(N+1)i=0");
ck("caller.no_currentQback",!sig.binderText.includes("backCarry q N i"));
ck("caller.only_current_guard",!env.hGuard.includes("s (i+1)")&&!env.hGuard.includes("q ")&&!env.hGuard.includes("w "));
const proof=U.decl(S,I.endpoint).slice(U.decl(S,I.endpoint).indexOf(":= by")+5);
const callReports=[];let operands=0;
for(const C of I.calls){
 const csig=U.signature(B[C.source_key].raw,C.declaration),args=parseArgs(proof,C.callee,C.args.length),rows=binderRows(csig);
 ck("call."+C.id+".arity",csig.names.length===C.args.length);
 ck("call."+C.id+".operands",eq(args.map(ws),C.args.map(ws)),args);
 const sub={},typed=[];
 for(let k=0;k<rows.length;k++){
   const r=rows[k],arg=args[k],expected=U.replaceNames(r.type,sub);
   let actual;if(ws(arg)==="(byomega)"){ck("call."+C.id+".room",ws(expected)==="i<(N+1)");actual="i<(N+1)";}else actual=typedRef(arg,env);
   ck("type."+C.id+"."+k,ws(peel(actual))===ws(peel(expected)),{argument:arg,expected,actual});
   typed.push({binder:r.name,argument:arg,expected,actual});sub[r.name]=arg;
 }
 const ret=U.replaceNames(csig.returnType,C.substitution);
 ck("call."+C.id+".full_result",ws(ret)===ws(C.expected_result),ret);
 env[C.id]=ret;operands+=args.length;callReports.push({id:C.id,callee:C.callee,arity:args.length,typed_operands:typed,result:ret});
}
ck("calls.total33",operands===33);
const firstResult=env.hSmallS,secondResult=env.hSmallV;
ck("upper.uses_exact_affine_result",ws(topSplit(firstResult,"∧").at(-1))==="vi=2*si+1+backCarrys(N+1)(i+1)");
ck("upper.uses_exact_smallV",ws(topSplit(secondResult,"∧")[0])==="vi≤4");
ck("proof.exact_rewrites",proof.includes("rw [hQS,hQPrevious,hLow.1,hBack.1] at hQBalance")&&proof.includes("rw [hLow.1] at hQColumn"));
ck("proof.upper_goal",proof.includes("have hSUpper : s i≤1 := by omega"));
ck("proof.lower_goal",proof.includes("have hSLower : 2≤s i := by omega"));
ck("proof.final_contradiction",proof.trimEnd().endsWith("omega"));
const certificates=[];
for(const C of I.affine_certificates){
 const sum={};ck("affine."+C.name+".length",C.premises.length===C.combination.length);
 for(let k=0;k<C.premises.length;k++){
   const prem=C.premises[k],weight=C.combination[k];ck("affine."+C.name+".weight."+k,Number.isSafeInteger(weight)&&(prem.kind==="eq"||weight>=0));
   for(const [v,c] of Object.entries(prem.terms)){ck("affine."+C.name+".coefficient."+k+"."+v,Number.isSafeInteger(c));sum[v]=(sum[v]||0n)+BigInt(weight)*BigInt(c);}
 }
 const normalized=Object.fromEntries(Object.entries(sum).filter(([v,c])=>c!==0n).sort().map(([v,c])=>[v,Number(c)]));
 ck("affine."+C.name+".identity",eq(normalized,C.sum),normalized);
 ck("affine."+C.name+".strict_negative_constant",Object.keys(normalized).length===1&&normalized._c<0);
 certificates.push({name:C.name,variables:C.variables,negative_certificate:normalized,scope:"ALL_NAT_NO_ENUMERATION",premises:C.premises,weights:C.combination});
}
ck("audit.arity21",audit.names.length===21&&eq(audit.names,I.arguments));
ck("audit.complete_type",ws(audit.source_type)===ws(sig.source_type));
ck("audit.full_call",eq(parseArgs(A,fqn,21),I.arguments));
ck("audit.import",A.startsWith("import "+I.module+"\n"));
ck("audit.scope",A.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("audit.query",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);
ck("source.query",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);
ck("source.no_axiom_sorry",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(S+"\n"+A));
const admit=JSON.parse(B.admission233.raw),prior=JSON.parse(B.peer219_manifest.raw);
ck("reuse233.exact_source",admit.source.git_blob===B.source233.pin.git_blob);
ck("reuse233.exact_module",admit.module==="P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards");
ck("reuse233.full12_admitted",admit.status==="ADMITTED_EXACT_CONDITIONAL_THEOREMS_ONLY"&&eq(admit.full_arities,[12,16])&&admit.native_stage_status.every(x=>x==="PASS"));
ck("reuse219.exact_source",prior.source_and_audit_bindings.s219.git_blob===B.source219.pin.git_blob);
ck("reuse219.peer1598",prior.metrics.checks===1598&&prior.metrics.findings===22&&prior.unchanged_sources===true);
ck("history.pending_author_preserved",Pkg.status==="SOURCE_ONLY_UNCOMPILED_AUTHOR_COMPARISON_PENDING"&&Pkg.source_comparison_invocations===0);
ck("scope.no_old_replay",I.scope.old_suite_replays===false&&I.scope.native_execution===false&&I.scope.actual24_edits===false);
return {schema:"p196-independent-growing-two-zero21-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",reviewer:"Support388",module:I.module,endpoint:I.endpoint,checks:results.length,findings:I.findings.length,public_arguments:21,supplier_operands:operands,audit_arguments:21,new_unbounded_affine_certificates:certificates.length,source:B.source.pin,audit:B.audit.pin,complete_public_type:sig.source_type,call_reports:callReports,affine_certificates:certificates,observations:I.findings,checks_detail:results,reuse:{admitted233:B.admission233.pin,source_reviewed219:B.peer219_manifest.pin,old_proofs_replayed:false,native219_status:"NOT_INFERRED"},source_corrections:0,audit_corrections:0,native:{execution:null,object:null,admission:null,controller:null},historical_author_label:Pkg.status};
}
