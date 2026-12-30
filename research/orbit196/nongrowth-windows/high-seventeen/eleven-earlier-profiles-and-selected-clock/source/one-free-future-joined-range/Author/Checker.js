function authorGrowingOneDURJoin(I) {
"use strict";
const {H,U}=new Function(I.utility+"return {H,U};")();
const results=[];function ck(name,ok,evidence){results.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error(name);}
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ws=s=>s.replace(/\s+/g,"");
function peel(s){s=s.trim();for(;;){if(!s.startsWith("(")||!s.endsWith(")"))return s;let d=0,whole=true;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
function topSplit(s,token){s=peel(s);let d=0,last=0,out=[];for(let i=0;i<s.length;i++){if("([{⟨".includes(s[i]))d++;else if(")]}⟩".includes(s[i]))d--;else if(d===0&&s.startsWith(token,i)){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}out.push(s.slice(last).trim());return out;}
function binderRows(sig){const out=[];for(const group of sig.groups){const x=group.slice(1,-1),k=x.indexOf(":");for(const n of x.slice(0,k).trim().split(/\s+/))out.push({name:n,type:x.slice(k+1).trim()});}return out;}
function typedRef(s,env){s=s.trim();if(env[s])return env[s];if(s.startsWith("⟨")&&s.endsWith("⟩"))return topSplit(s.slice(1,-1),",").map(t=>typedRef(t,env)).join(" ∧ ");if(/^[A-Za-z0-9_+*\- ()]+$/.test(s)&&Array.from(s.matchAll(/[A-Za-z_][A-Za-z0-9_]*/g),m=>m[0]).every(n=>env[n]==="Nat"))return "Nat";const m=/^([A-Za-z][A-Za-z0-9_]*)(\.[12])+$/u.exec(s);if(m){let t=(I.projection_expansions||{})[m[1]]||env[m[1]];if(!t)throw Error("unknown projection "+s);for(const bit of s.slice(m[1].length).split(".").filter(Boolean)){const a=topSplit(t,"∧");if(a.length<2)throw Error("projection on nonconjunction "+s);t=bit==="1"?a[0]:a.slice(1).join(" ∧ ");}return t;}throw Error("unrecognized term "+s);}
function parseArgs(text,callee,n){
 const at=text.indexOf(callee);if(at<0)throw Error("callee missing "+callee);
 let i=at+callee.length;const args=[],cl={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let k=0;k<n;k++){while(/\s/.test(text[i]||""))i++;const start=i;if("([{⟨".includes(text[i])){const st=[text[i++]];while(st.length&&i<text.length){const c=text[i++];if("([{⟨".includes(c))st.push(c);else if(")]}⟩".includes(c)&&st.pop()!==cl[c])throw Error("unbalanced call");}if(st.length)throw Error("unfinished call");}else{while(i<text.length&&!/\s/.test(text[i]))i++;}args.push(text.slice(start,i));}
 return args;
}


function canon(s){return ws(peel(s));}
function callSlice(proof,C){const re=new RegExp(C.callee.replace(/\./g,"\\.")+"\\b","g"),hits=Array.from(proof.matchAll(re));if(!hits[C.occurrence])throw Error("call "+C.id);return proof.slice(hits[C.occurrence].index);}
for(const[k,b]of Object.entries(I.bodies)){const p=H.textPin(b.raw);ck("pin."+k,p.git_blob===b.pin.git_blob&&p.sha256===b.pin.sha256&&p.bytes===b.pin.bytes,p);}
const B=I.bodies,S=B.source.raw,A=B.audit.raw,M=JSON.parse(B.metadata.raw),L=JSON.parse(B.ledger.raw),BR=JSON.parse(B.build_receipt.raw),AI=JSON.parse(B.arithmetic_input.raw),AM=JSON.parse(B.arithmetic_manifest.raw);
const sig=U.signature(S,I.endpoint),aud=U.signature(A,"audit_"+I.endpoint),range=U.signature(B.range.raw,"nongrowing_one_one_zero_reflected_range"),free=U.signature(B.free.raw,"growing_one_free_future_ports"),fqn=I.module+"."+I.endpoint;
ck("public.full35",sig.names.length===35&&eq(sig.names,I.arguments));
ck("public.metadata_type",sig.source_type===M.complete_type&&sig.source_type===L.complete_type);
ck("public.source_imports",eq(Array.from(S.matchAll(/^import (.+)$/gm),m=>m[1]),["P196.Direct196Nongrowth.GrowingOneFreeFutureBacks","P196.Direct196Nongrowth.NongrowingOneOneFutureRange"]));
ck("public.namespace",S.includes("\nnamespace "+I.module+"\n")&&S.endsWith("end "+I.module+"\n"));
ck("public.open_scope",S.includes("open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"));
ck("source.one_public_two_private",Array.from(S.matchAll(/^theorem /gm)).length===1&&Array.from(S.matchAll(/^private theorem /gm)).length===2);
for(const n of ["back_bit","nongrowing_balance"]){const d=U.decl(S,n);ck("helper.literal."+n,d===U.decl(B.range.raw,n));ck("helper.pin."+n,H.textPin(d).git_blob===M.helpers.find(x=>x.name===n).pin.git_blob);}
const env=Object.fromEntries(binderRows(sig).map(r=>[r.name,r.type])),fe=Object.fromEntries(binderRows(free).map(r=>[r.name,r.type]));
ck("domain.only_original_current_guard",canon(env.hGuard)===canon(fe.hGuard)&&sig.names.filter(x=>/Guard/.test(x)).length===1);
ck("domain.room_exact",canon(env.hRoom)==="0<i∧i<N");
ck("domain.free_current_SV",canon(env.hQWBack)==="backCarryqN(i-1)=0∧backCarryw(N+1)i=0");
ck("domain.lower_profiles",canon(env.hDURLow)==="carrydi=1∧carryui=1∧carryri=0"&&canon(env.hQSVLow)==="carryqi=0∧carrysi=1∧carryvi=0");
ck("domain.reflected_DUR",canon(env.hDURBack)==="backCarrydNi=0∧backCarryuNi=1∧backCarryrNi=0");
const proof=U.decl(S,I.endpoint).split(":= by\n").slice(1).join(":= by\n");
ck("proof.complete_frozen_body",proof===I.expected.proof);
const calls=[];let total=0;
for(const C of I.calls){
 const cs=U.signature(B[C.source_key].raw,C.declaration),rows=binderRows(cs),args=parseArgs(callSlice(proof,C),C.callee,C.args.length),sub={},typed=[];
 ck("call."+C.id+".arity",cs.names.length===C.args.length);ck("call."+C.id+".operands",eq(args.map(ws),C.args.map(ws)));
 for(let k=0;k<rows.length;k++){const arg=args[k],expected=U.replaceNames(rows[k].type,sub),actual=typedRef(arg,env);ck("type."+C.id+"."+k,canon(actual)===canon(expected),{argument:arg,expected,actual});sub[rows[k].name]=arg;typed.push({argument:arg,expected,actual});}
 env[C.id]=U.replaceNames(cs.returnType,sub);calls.push({id:C.id,arity:args.length,typed,result:env[C.id]});total+=args.length;
}
ck("calls.total58",total===58);
ck("projection.Qoptions",canon(typedRef("hA.2.2.2.1",env))==="qi=0∨qi=3∨qi=4∨qi=5∨qi=8∨qi=9∨qi=12∨qi=13∨qi=14∨qi=17∨qi=18");
ck("projection.Qshape",canon(typedRef("hA.2.2.2.2.2.1",env))===canon(topSplit(free.returnType,"∧")[5]));
ck("projection.RnextLow0",canon(typedRef("hRange.2.2.2.2.1",env))==="carryr(i+1)=0");
ck("projection.RcurrentLow0",canon(typedRef("hDURLow.2.2",env))==="carryri=0");
ck("projection.RcurrentBack0",canon(typedRef("hDURBack.2.2",env))==="backCarryrNi=0");
ck("proof.RQ_normalization",proof.includes("rw [hRQ,hDURLow.2.2,hDURBack.2.2,hRange.2.2.2.2.1] at hRQBalance")&&proof.includes("have hRQExact : q i=2*r i+backCarry r N (i+1) := by omega"));
ck("proof.Qlower_rewrite",proof.includes("rw [hQSVLow.1] at hQLower"));
for(const m of proof.matchAll(/\bhave ([A-Za-z][A-Za-z0-9_]*)\s+:\s+([\s\S]*?)\s+:=/g))env[m[1]]=m[2].trim();
const fields=topSplit(sig.returnType,"∧"),tail=proof.slice(proof.lastIndexOf("  exact ⟨")).trim(),tuple=topSplit(tail.slice("exact ⟨".length,-1),",");
ck("return.five_fields",fields.length===5&&tuple.length===5&&M.top_level_fields===5);
for(let k=0;k<5;k++)ck("return.field."+k,canon(typedRef(tuple[k],env))===canon(fields[k]),{term:tuple[k],expected:fields[k],actual:typedRef(tuple[k],env)});
ck("return.whole_range13",canon(fields[0])===canon(U.replaceNames(range.returnType,{L:"N"})));
ck("return.whole_freeA21",canon(fields[1])===canon(free.returnType));
ck("return.D5_new_port",canon(fields[3])==="di=5→backCarryuN(i+1)=1");
const joined=topSplit(fields[4],"∨"),durs=topSplit(env.hDURQ,"∨");
ck("rows.count13_12",joined.length===13&&durs.length===12&&M.joined_rows===13&&M.DURQ_rows===12);
for(let j=0;j<13;j++){const fs=topSplit(joined[j],"∧");ck("joined.row."+j+".arity",fs.length===11);for(let k=0;k<11;k++)ck("joined.row."+j+".field."+k,canon(fs[k])===canon(I.expected.joint_fields[k]+"="+I.expected.joint_rows[j][k]));}
for(let j=0;j<12;j++){const fs=topSplit(durs[j],"∧");ck("DURQ.row."+j,eq(fs.map(canon),I.expected.dur_fields.map((f,k)=>canon(f+"="+I.expected.dur_rows[j][k]))));}
ck("ledger.exact_rows",eq(L.DURQ_rows,I.expected.dur_rows)&&eq(L.joined_rows,I.expected.joint_rows));
const caseMap=L.bounded_case_construction,joinMap=L.joined_case_construction;
ck("case.exhaustive32",caseMap.length===32&&new Set(caseMap.map(c=>[c.d,c.afterD,c.afterU,c.afterR].join(","))).size===32);
for(const d of [4,5,6,9])ck("case.eight_for_D"+d,caseMap.filter(c=>c.d===d).length===8);
for(let j=0;j<caseMap.length;j++){const c=caseMap[j],ac=AI.cases.find(x=>x.id==="DUR_case_"+j);ck("case.math_binding."+j,eq(ac.source_case,c)&&ac.positive.includes("a="+c.afterD)&&ac.positive.includes("b="+c.afterU)&&ac.positive.includes("c="+c.afterR));if(c.row!==null){const r=L.DURQ_rows[c.row];ck("case.row_binding."+j,r[0]===c.d&&r[5]===c.afterD&&r[6]===c.afterU&&r[7]===c.afterR&&ac.target==="u="+r[1]+" ∧ r="+r[2]+" ∧ q="+r[3]);}else ck("case.impossible."+j,ac.target==="0=1");}
ck("case.valid12",caseMap.filter(c=>c.row!==null).length===12);
const coverage=[];
for(const c of joinMap){
 const base=L.DURQ_rows[c.DUR_row],sm=L.joined_rows[c.small_row],ac=AI.cases.find(x=>x.id==="join_small_"+c.DUR_row);
 ck("join.same_DURQ."+c.DUR_row,eq([sm[0],sm[1],sm[2],sm[3],sm[5],sm[8],sm[9],sm[10]],base));
 ck("join.small_math."+c.DUR_row,ac.positive.includes("q="+base[3])&&ac.target==="s="+sm[4]+" ∧ n="+sm[6]+" ∧ b="+sm[7]);
 coverage.push(c.small_row);
 const ae=AI.cases.find(x=>x.id==="join_eleven_"+c.DUR_row);
 if(c.eleven_row===null)ck("join.eleven_excluded."+c.DUR_row,ae.target==="0=1"&&base[3]!==9);
 else{const er=L.joined_rows[c.eleven_row];ck("join.eleven_same."+c.DUR_row,eq([er[0],er[1],er[2],er[3],er[5],er[8],er[9],er[10]],base)&&er[4]===11&&er[6]===0&&er[7]===1&&base[3]===9);coverage.push(c.eleven_row);}
}
ck("join.exhaustive13",eq(coverage.sort((a,b)=>a-b),Array.from({length:13},(_,j)=>j)));
ck("D5.afterU1",L.joined_rows.filter(r=>r[0]===5).every(r=>r[9]===1));
ck("future17_retained",L.joined_rows.reduce((n,r)=>n+([4,9].includes(r[4])?2:1),0)===17&&M.fully_expanded_future_families===17);
ck("free_afterQ_preserved_in_parent",canon(fields[1])===canon(free.returnType)&&!I.expected.joint_fields.includes("backCarry q N (i+1)"));
ck("free_afterSV_preserved",!I.expected.joint_fields.some(x=>/backCarry (s|v)/.test(x)));
ck("arithmetic.new57",AM.implications===57&&AM.checks===697&&AM.negated_clauses===685&&AI.scope.new_cases_only===true);
ck("arithmetic.source_match",AM.source.git_blob===B.source.pin.git_blob&&AI.scope.source.git_blob===B.source.pin.git_blob);
ck("arithmetic.whole8parts",AM.parts.length===8&&AM.parts.every(x=>x.whole_readback===true));
ck("arithmetic.no_old_replay",AM.old_suites_replayed===false&&I.scope.old_proofs_replayed===false);
ck("audit.full35",aud.names.length===35&&eq(aud.names,I.arguments)&&canon(aud.source_type)===canon(sig.source_type));
ck("audit.applied35",eq(parseArgs(A,fqn,35),I.arguments));
ck("audit.import",A.startsWith("import "+I.module+"\n"));
ck("source.axiom_query",eq(Array.from(S.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("audit.axiom_query",eq(Array.from(A.matchAll(/^#print axioms (.+)$/gm),m=>m[1]),[fqn]));
ck("source.no_placeholders",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(S+"\n"+A));
const rp=JSON.parse(B.range_peer.raw),fa=JSON.parse(B.free_author.raw);
ck("reuse.range534",rp.checks===534&&rp.source.git_blob===B.range.pin.git_blob);
ck("reuse.free216",fa.author.checks===216&&fa.source.git_blob===B.free.pin.git_blob);
ck("reuse.free_independent_pending_preserved",I.scope.free_independent==="NOT_BOUND_AT_INPUT_FREEZE"&&M.dependencies.free_status.independent==="NOT_BOUND_AT_BUILD");
ck("build.one_saved_first",BR.builds===1&&BR.saved_and_read_before_execution===true);
ck("source_only.native_null",M.status==="SOURCE_ONLY_UNCOMPILED"&&Object.values(M.native).every(x=>x===null));
const observations=[
"Both entire parent conclusions are retained on the SAME functions and widths.",
"The new full35 inlet contains only the exact13/21 requirements plus the existing R nongrowth/current R-to-Q map; no new room or guard is assumed.",
"The original range supplies current and following lower R0 and current reflected R0, yielding Q=2R+following reflectedR.",
"All58 supplier operands and all35 audit operands are checked against their complete source types.",
"Exactly32 bounded carry proof cases cover the four original D alternatives with all three following D/U/R bits.",
"Twelve correlated D/U/R/Q rows remain. This is a necessary local profile classification, not an orbit or word census.",
"The D5/R3 and D5/R5 branches conflict with the retained Q set. D5 therefore forces following reflected U1.",
"The Q-profile join gives thirteen exact D/U/R/Q/S rows, distinguishing Q9/S10 from Q9/S11.",
"Both the original free A9-family result and every unforced following Q/S/V bit remain intact.",
"The thirteen rows expand to seventeen future families through the unchanged retained A result.",
"Fifty-seven new universal Nat implications and685 negated clauses are preserved in eight lossless report parts; no parent mathematics is replayed.",
"The source has one construction and no source or audit correction. No native or actual24 execution is claimed.",
"Range13 independent534 is reused. FreeA21 is bound only to its existing author216 at this freeze; its independent status is not promoted.",
"Root's separate three-growing full15 and Direct's actual/global adapter remain outside this source."
];
return{schema:"p196-growing-one-DUR-join-source-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",author:"Support388",module:I.module,endpoint:I.endpoint,source:B.source.pin,audit:B.audit.pin,checks:results.length,findings:observations.length,public_arguments:35,supplier_arguments:58,audit_arguments:35,joined_rows:13,DURQ_rows:12,complete_type:sig.source_type,call_ledger:calls,arithmetic:I.arithmetic_binding,observations,checks_detail:results,source_corrections:0,audit_corrections:0,old_proofs_replayed:false,native:{execution:null,object:null,admission:null,activation:null}};
}
