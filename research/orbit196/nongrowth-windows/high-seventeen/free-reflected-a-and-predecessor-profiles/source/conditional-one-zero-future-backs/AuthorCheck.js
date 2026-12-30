function authorGrowingOnePorts21(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const results=[];function ck(name,ok,evidence){results.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
function topSplit(s,token){s=peel(s);let d=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.startsWith(token,i)){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}out.push(s.slice(last).trim());return out;}
function binderRows(sig){const out=[];for(const group of sig.groups){const x=group.slice(1,-1),k=x.indexOf(":");for(const n of x.slice(0,k).trim().split(/\s+/))out.push({name:n,type:x.slice(k+1).trim()});}return out;}
function typedRef(s,env){s=s.trim();if(env[s])return env[s];if(s.startsWith("⟨")&&s.endsWith("⟩"))return topSplit(s.slice(1,-1),",").map(t=>typedRef(t,env)).join(" ∧ ");if(/^[A-Za-z0-9_+*\- ()]+$/.test(s)&&Array.from(s.matchAll(/[A-Za-z_][A-Za-z0-9_]*/g),m=>m[0]).every(n=>env[n]==="Nat"))return "Nat";const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(s);if(m){let t=I.projection_expansions[m[1]]||env[m[1]];if(!t)throw Error("unknown projection "+s);for(const bit of s.slice(m[1].length).split(".").filter(Boolean)){const a=topSplit(t,"∧");if(a.length<2)throw Error("projection on nonconjunction "+s);t=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return t;}throw Error("unrecognized term "+s);}
function parseArgs(text,callee,n){
 const at=text.indexOf(callee);if(at<0)throw Error("callee missing "+callee);
 let i=at+callee.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}

for(const [k,b] of Object.entries(I.bodies)){const pin=H.textPin(b.raw);ck("pin."+k,pin.git_blob===b.pin.git_blob&&pin.sha256===b.pin.sha256&&pin.bytes===b.pin.bytes,pin);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,F=B.foundation.raw,M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw),BR=JSON.parse(B.build_receipt.raw);
const sig=U.signature(S,I.endpoint),audit=U.signature(A,"audit_"+I.endpoint),base=U.signature(B.base.raw,"growing_two_with_zero_future_backs_impossible");
const fqn=I.module+"."+I.endpoint,env=Object.fromEntries(binderRows(sig).map(r=>[r.name,r.type]));
ck("public.arity21",sig.names.length===21&&eq(sig.names,I.arguments));ck("public.metadata_complete_type",sig.source_type===M.complete_type);
for(let i=0;i<21;i++)ck("public.argument."+i,sig.names[i]===I.arguments[i]);
ck("domain.only_previous_value_changes",sig.binderText.replace("(hQPrevious : q (i-1)=1)","(hQPrevious : q (i-1)=2)")===base.binderText);
ck("domain.exact_inverse",L.domain_inverse.exact_inverse===true&&L.domain_inverse.selected_binders===sig.binderText&&L.domain_inverse.original_binders===base.binderText);
ck("domain.no_extra_guard_or_room",ws(env.hRoom)==="0<i∧i<N"&&sig.names.filter(n=>/Guard/.test(n)).length===1);
ck("domain.no_current_Q_back_assumption",!sig.binderText.includes("backCarry q N i"));
ck("source.imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards","P196.Direct196Nongrowth.NongrowingFourTenSmallFuture"]));
ck("source.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("source.open_scopes",S.includes("\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.public_private_counts",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===1);
const helper=U.decl(S,"growing_balance");ck("helper.literal",helper===U.decl(B.balance_donor.raw,"growing_balance"));ck("helper.pin",H.textPin(helper).git_blob===M.literal_helper.pin.git_blob);
const ad=U.decl(F,"Admissible"),adBody=ad.slice(ad.indexOf(":=")+2).split("\n\n")[0].trim();
ck("Foundation.Admissible_projection_expansion",I.projection_expansions.hq===U.replaceNames(adBody,{L:"N",i:"j"}));
const proof=U.decl(S,I.endpoint).slice(U.decl(S,I.endpoint).indexOf(":= by")+5),calls=[];let total=0;
for(const C of I.calls){
 const cs=U.signature(B[C.source_key].raw,C.declaration),args=parseArgs(proof,C.callee,C.args.length),rows=binderRows(cs),sub={},typed=[];
 ck("call."+C.id+".arity",cs.names.length===C.args.length);
 ck("call."+C.id+".operands",eq(args.map(ws),C.args.map(ws)),args);
 for(let k=0;k<rows.length;k++){
  const r=rows[k],arg=args[k],expected=U.replaceNames(r.type,sub);let actual;
  if(ws(arg)==="(byomega)"){ck("call."+C.id+".room",ws(expected)==="i<(N+1)");actual="i<(N+1)";}else actual=typedRef(arg,env);
  ck("type."+C.id+"."+k,ws(peel(actual))===ws(peel(expected)),{argument:arg,expected,actual});sub[r.name]=arg;typed.push({binder:r.name,argument:arg,expected,actual});
 }
 const ret=U.replaceNames(cs.returnType,C.substitution);ck("result."+C.id,ws(ret)===ws(C.expected_result),ret);env[C.id]=ret;total+=args.length;calls.push({id:C.id,arity:args.length,operands:typed,result:ret});
}
ck("calls.total40",total===40);
ck("Foundation.backOutput_definitional",ws(U.decl(F,"backOutput").split("\n")[0])==="defbackOutput(q:Nat→Nat)(Li:Nat):Nat:=outputq(L-1-i)");
ck("proof.reflected_bound_annotation",proof.includes("have hQBackOutput : backOutput q N i≤9 := output_bounded q (N-1-i)"));
ck("proof.same_current_Q_rewrites",proof.includes("rw [hQS,hQPrevious,hLow.1,hBack.1] at hQBalance")&&proof.includes("rw [hLow.1] at hQColumn")&&proof.includes("rw [hBackQ] at hQBackEquation"));
for(const m of proof.matchAll(/\bhave (h[A-Za-z0-9_]*)\s+:\s+([\s\S]*?)\s+:=/g))env[m[1]]=m[2].trim();
const fields=topSplit(sig.returnType,"∧"),tupleAt=proof.lastIndexOf("  exact ⟨"),tupleText=proof.slice(tupleAt).trim(),tuple=topSplit(tupleText.slice("exact ⟨".length,-1),",");
ck("return.fields16",fields.length===16&&M.return_fields===16&&L.fields.length===16);
ck("return.tuple16",tuple.length===16);
for(let k=0;k<16;k++){ck("return.field."+k,ws(fields[k])===ws(I.return_fields[k].type));ck("return.projection."+k,ws(peel(typedRef(tuple[k],env)))===ws(peel(fields[k])),{term:tuple[k],type:typedRef(tuple[k],env),expected:fields[k]});}
ck("return.future_backs_unassigned",!fields.some(x=>/^backCarry (?:q|s|v).*\(i\+1\)\s*=/.test(x.trim())));
ck("room.derived_not_premise",fields[15]==="i+1<N"&&ws(env.hRoom)==="0<i∧i<N");
ck("room.same_terminal_rewrite",proof.includes("by_cases hEq : i+1=N")&&proof.includes("have hZero : carry q N=0 := by simpa only [hEq] using hQLowAfter"));
ck("room.growth_one_retained",ws(env.hQGrow)==="carryqN=1");
const certificates=[];
for(const C of I.affine_certificates){
 const sum={};ck("affine."+C.name+".arity",C.premises.length===C.weights.length);
 for(let k=0;k<C.premises.length;k++){
  const row=C.premises[k],w=C.weights[k];ck("affine."+C.name+".weight."+k,Number.isSafeInteger(w)&&(row.kind==="eq"||w>=0));
  for(const [v,c] of Object.entries(row.terms)){ck("affine."+C.name+".coefficient."+k+"."+v,Number.isSafeInteger(c));sum[v]=(sum[v]||0n)+BigInt(w)*BigInt(c);}
 }
 const keys=new Set([...Object.keys(sum),...Object.keys(C.sum)]);ck("affine."+C.name+".exact_identity",Array.from(keys).every(k=>(sum[k]||0n)===BigInt(C.sum[k]||0)));
 if(C.kind==="negative")ck("affine."+C.name+".contradiction",Object.keys(C.sum).length===1&&C.sum._c<0);
 else ck("affine."+C.name+".equality_only",C.premises.every(x=>x.kind==="eq"));
 certificates.push({...C,verified:"ALL_NAT_EXACT_LINEAR_CERTIFICATE_NO_ENUMERATION"});
}
ck("affine.count14",certificates.length===14);
ck("guard.no_next_instance_added",!env.hGuard.includes("s (i+1)")&&sig.names.filter(n=>/Guard/.test(n)).length===1);
ck("audit.full21",audit.names.length===21&&eq(audit.names,I.arguments));ck("audit.type",ws(audit.source_type)===ws(sig.source_type));
ck("audit.all21_applied",eq(parseArgs(A,fqn,21),I.arguments));ck("audit.import",A.startsWith("import "+I.module+"\n"));
ck("source.print",Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);ck("audit.print",Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]).join()===fqn);
ck("source.no_sorry_axiom",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(S+"\n"+A));
const a233=JSON.parse(B.admission233.raw),p219=JSON.parse(B.peer219_manifest.raw);
ck("reuse233.exact_admitted_source",a233.source.git_blob===B.source233.pin.git_blob&&a233.status==="ADMITTED_EXACT_CONDITIONAL_THEOREMS_ONLY");
ck("reuse219.exact_peer1598",p219.source_and_audit_bindings.s219.git_blob===B.source219.pin.git_blob&&p219.metrics.checks===1598);
ck("reuse219.native_unbound",I.scope.native219==="UNBOUND_PER36513576");
ck("build.saved_first_once",BR.saved_and_read_before_execution===true&&BR.builds===1);
ck("source_only.null_native",M.status==="SOURCE_ONLY_UNCOMPILED"&&Object.values(M.native).every(x=>x===null));
const observations=[
 "The bounded held-source check identified no existing exact previous-Q-one endpoint in its declared scope; it makes no global absence claim.",
 "The public21 domain is the B21 domain with only previousQtwo changed to previousQone; all guard, width, clock, and row-map assumptions are literal.",
 "Existing full12/full12 supplier bodies and the literal growing_balance helper are reused without old proof or native replay.",
 "All40 supplier operands and the exact complete21 audit application are type-checked by source substitutions.",
 "The SAME column and growing equations imply S=outputQ+1+backQ; the reused future bounds give S<=1.",
 "Consequently S1, outputQ0, and current reflected Q0 follow without assigning any following reflected Q carry.",
 "The actual reflected Q equation and reflected-output bound give Q<=9; Q=10*nextLow then forces Q0 and nextLow0.",
 "The terminal growth clock rules out i+1=N, deriving strict following room from the unchanged caller room.",
 "Next ordinary S and V carries are zero by the exact reused conclusions.",
 "V=3+backS_after lies in3..4, and W=6+2*backS_after+backV_after lies in6..9.",
 "Following Q/S/V reflected carries stay unassigned. No following-column guard or caller bit has been introduced.",
 "Fourteen exact affine certificates cover only the new composition arithmetic; there is no finite state or orbit enumeration.",
 "Direct supplied the separate SAME R22 inlets. Root owns the later R0/upstream continuation; this source contains no R function or actual24 edit.",
 "All source/audit/math claims remain SOURCE_ONLY_UNCOMPILED;219 native admission remains unbound."
];
return {schema:"p196-growing-one-zero-future-ports-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:"Support388",module:I.module,endpoint:I.endpoint,checks:results.length,findings:observations.length,public_arguments:21,return_fields:16,supplier_operands:total,audit_arguments:21,source:B.source.pin,audit:B.audit.pin,complete_type:sig.source_type,call_ledger:calls,certificates,observations,checks_detail:results,coordination:I.coordination,source_corrections:0,audit_corrections:0,old_proofs_replayed:false,native:{execution:null,object:null,admission:null,controller:null}};
}
