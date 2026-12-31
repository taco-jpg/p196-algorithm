return function review(I) {
"use strict";
const H=new Function(I.hash.body)(),P=new Function(I.parser.body+"\nreturn {compact,header,argumentsOf,terms,imports,theoremNames};")();
const checks=[],matrix=[];
function check(name,ok,detail){checks.push({name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});}
function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function comp(a,b){return P.compact(a)===P.compact(b);}
function verify(x,name){check(name+" full identity",eq(H.pin(x.body),x.pin));}
for(const [k,v]of Object.entries(I.selected))verify(v,"selected "+k);
for(const [k,v]of Object.entries(I.prior_local))verify(v,"retained local "+k);
verify(I.hash,"hash");verify(I.parser,"parser");
check("fixed hash helper",I.hash.pin.git_blob==="7d7b238906d71611d127b26f82e32e94647fed9b");
const S=I.selected.source.body,F=I.selected.full.body,A=I.selected.imported.body,C=JSON.parse(I.selected.contracts.body);
const M="P196.Direct196Overflow.BSixSixSixGrowingScalar",N="Direct196Overflow.BSixSixSixGrowingScalar",T="growing_six_six_six_scalar";
const head=P.header(S,T),args=P.argumentsOf(head);
check("selected source exact",I.selected.source.pin.git_blob==="62b32c00171a2061f0e538341b33b5c1c6aa6c99");
check("source imports only Lean",eq(P.imports(S),["Lean"]));
check("single theorem no definitions",eq(P.theoremNames(S),[T])&&!/^def |^private /m.test(S));
check("namespace exact",S.includes("namespace "+N)&&S.trim().endsWith("end "+N));
check("implicit arguments disabled",S.includes("set_option autoImplicit false"));
check("async elaboration disabled",S.includes("set_option Elab.async false"));
check("explicit finite heartbeat budget",S.includes("set_option maxHeartbeats 2000000"));
const clean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("no custom axioms/holes/native shortcuts",!/\b(axiom|sorry|admit|unsafe|native_decide|implemented_by)\b/.test(clean));
check("complete literal contract declaration",head===C.literal_declaration);
check("contract module and endpoint",C.module===M&&C.theorem===N+"."+T);
const expectedNames=["p1","p2","p3","p4","f1","f2","f3","f4","f5","k","u","p1Bound","p2Bound","p3Bound","p4Bound","f1Bit","f2Bit","f3Bit","f4Bit","f5Bit","kBit","uBit","reverse1","reverse2","reverse3","reverse4","emit1","emit2","emit3","emit4"];
check("exact30 argument names",args.length===30&&C.argument_count===30&&eq(args.map(x=>x.name),expectedNames)&&eq(C.argument_names,expectedNames));
const expectedTypes=[...Array(11).fill("Nat"),"p1≤18","p2≤18","p3≤18","p4≤18","f1≤1","f2≤1","f3≤1","f4≤1","f5≤1","k≤1","u≤1","f1=(p1+f2)/10","f2=(p2+f3)/10","f3=(p3+f4)/10","f4=(p4+f5)/10","(p1+1)%10+(15+f1)%10=6","(p2+(p1+1)/10)%10+(p1+f2)%10=6","(p3+(p2+(p1+1)/10)/10)%10+(p2+f3)%10=9+5*k","(p4+(p3+(p2+(p1+1)/10)/10)/10)%10+(p3+f4)%10=10+u"];
for(let i=0;i<30;i++)check("full binder "+(i+1)+" "+expectedNames[i],comp(args[i].type,expectedTypes[i]));
const split=head.lastIndexOf(" :\n"),claim=head.slice(split+3).trim(),clauses=claim.split("∧").map(s=>s.trim());
const expectedClaims=["p1=9*f1","p2=6+9*f2","f1≤f2","p3=3+5*k+9*f3","p4+5*k=7+u+9*f4","(p1+1)/10=f1","(p2+(p1+1)/10)/10=f2","(p3+(p2+(p1+1)/10)/10)/10=f3","(p4+(p3+(p2+(p1+1)/10)/10)/10)/10=f4"];
check("nine complete conclusion clauses",clauses.length===9);
for(let i=0;i<9;i++)check("conclusion clause "+(i+1),comp(clauses[i],expectedClaims[i]));
const e=F.indexOf("\nexample\n")+1,end=F.indexOf(" :=",e);
check("full audit exact complete type",comp(F.slice(e,end),head.replace("theorem "+T,"example")));
const call=F.slice(end+3).trim(),callTerms=P.terms(call);
check("full audit exact endpoint and all30 args",callTerms[0]===N+"."+T&&eq(callTerms.slice(1),expectedNames));
check("full audit has one example only",(F.match(/^example\b/gm)||[]).length===1);
check("full audit import",eq(P.imports(F),[M]));
check("source axiom query exact",eq([...S.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),[T]));
check("separate imported query exact",A==="import "+M+"\n#print axioms "+N+"."+T+"\n");
const proof=S.slice(S.indexOf(" := by",S.indexOf("theorem "+T))+6,S.indexOf("\n#print axioms")).trim();
const expectedProof=[
"have first : p1=9*f1 ∧ (p1+1)/10=f1 := by omega",
"have second : p2=6+9*f2 ∧ f1≤f2 ∧ (p2+(p1+1)/10)/10=f2 := by omega",
"have third : p3=3+5*k+9*f3 ∧ (p3+(p2+(p1+1)/10)/10)/10=f3 := by omega",
"have fourth : p4+5*k=7+u+9*f4 ∧ (p4+(p3+(p2+(p1+1)/10)/10)/10)/10=f4 := by",
"rcases (show k=0 ∨ k=1 by omega) with hk | hk <;> omega",
"exact ⟨first.1,second.1,second.2.1,third.1,fourth.1,first.2,second.2.2,third.2,fourth.2⟩"
].join("\n");
check("complete reviewed four-step omega proof",comp(proof,expectedProof));
check("nine final constructor projections exact",comp(proof.slice(proof.lastIndexOf("exact ")),"exact ⟨first.1,second.1,second.2.1,third.1,fourth.1,first.2,second.2.2,third.2,fourth.2⟩"));

function parse(s){
 const tokens=s.match(/[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()+*/%=≤-]/g)||[];
 if(tokens.join("")!==s.replace(/\s+/g,""))throw Error("unsupported scalar token "+s);
 let at=0;const prec={"=":1,"≤":1,"+":2,"-":2,"*":3,"/":3,"%":3};
 function atom(){if(tokens[at]==="("){at++;const v=expr(0);if(tokens[at++]!==")")throw Error("unclosed scalar parentheses");return v;}const t=tokens[at++];if(t===undefined)throw Error("missing scalar term");return /^\d+$/.test(t)?Number(t):t;}
 function expr(min){let v=atom();while(prec[tokens[at]]>=min){const op=tokens[at++],w=expr(prec[op]+1);v=[op,v,w];}return v;}
 const r=expr(0);if(at!==tokens.length)throw Error("extra scalar tokens");return r;
}
function evalNat(t,env){if(typeof t==="number")return t;if(typeof t==="string"){if(!(t in env))throw Error("unknown scalar "+t);return env[t];}const [op,x,y]=t,a=evalNat(x,env),b=evalNat(y,env);switch(op){case"+":return a+b;case"-":return Math.max(0,a-b);case"*":return a*b;case"/":return b===0?0:Math.floor(a/b);case"%":return b===0?a:a%b;case"=":return a===b;case"≤":return a<=b;default:throw Error("operator "+op);}}
function presburger(t){if(!Array.isArray(t))return true;const[o,a,b]=t;if(["/","%"].includes(o)&&!(typeof b==="number"&&b>0))return false;if(o==="*"&&typeof a!=="number"&&typeof b!=="number")return false;return presburger(a)&&presburger(b);}
const premiseTrees=args.slice(11).map(x=>parse(x.type)),claimTrees=clauses.map(parse);
check("all hypotheses and claims use constant-coefficient Presburger arithmetic",[...premiseTrees,...claimTrees].every(presburger));
const prior=JSON.parse(I.prior_local.profiles.body),validation=JSON.parse(I.prior_local.validation.body),report=JSON.parse(I.prior_local.report.body);
check("retained complete local packet exact",I.prior_local.packet.pin.git_blob==="a805f61cb38cf61c1802e422e6961598c345fc95");
check("prior two independent searches actually agree",prior.rows.length===96&&validation.independent_rows.length===96&&eq(prior.rows.map(x=>JSON.stringify(x)).sort(),validation.independent_rows.map(x=>JSON.stringify(x)).sort()));
check("prior actual7/0 and14/0 retained",prior.checks.length===7&&prior.checks.every(c=>c.status==="PASS")&&validation.counts.passed===14&&validation.counts.failed===0);
for(let i=0;i<prior.rows.length;i++){
 const r=prior.rows[i],env={p1:r.p[1],p2:r.p[2],p3:r.p[3],p4:r.p[4],f1:r.far[0],f2:r.far[1],f3:r.far[2],f4:r.far[3],f5:r.far[4],k:(r.q3-9)/5,u:r.u};
 const premises=premiseTrees.map(t=>evalNat(t,env)),conclusion=claimTrees.map(t=>evalNat(t,env));
 check("saved profile "+i+" satisfies all19 exact Lean premises",premises.every(x=>x===true));
 check("saved profile "+i+" satisfies all9 exact Lean conclusions",conclusion.every(x=>x===true));
 matrix.push({profile_index:i,env,premises,conclusion});
}
check("all48 prefixes retain both final reflected bits",prior.families.length===48&&prior.families.every(f=>eq(f.profiles.map(x=>x.far[4]).sort(),[0,1])));
check("classification not an impossibility theorem",!/\bFalse\b/.test(head)&&!/\b(Canonical|orbit|Admissible)\b/.test(head));
check("validator contribution disclosed",I.qualification.includes("authored the earlier two independent local checks"));
const failed=checks.filter(x=>x.status==="FAIL");
return {schema:"p196-growing666-scalar-distinct-source-peer-result-v1",status:failed.length?"FAIL_SOURCE_REVIEW":"PASS_DISTINCT_SOURCE_API_NATIVE_PENDING",counts:{total:checks.length,passed:checks.length-failed.length,failed:failed.length},public_arguments:30,conclusion_clauses:9,retained_profiles_checked:96,premise_values_checked:1824,conclusion_values_checked:864,old_enumerations_rerun:0,checks,matrix,failed,native_actions:0,provider_replays:0,object_acquisitions:0,ref_actions:0,qualification:"Exact source/audit/statement evaluation and source-level proof readiness only. Lean omega elaboration and compiled axiom checks are unexecuted. Earlier local enumeration authorship is disclosed."};
};