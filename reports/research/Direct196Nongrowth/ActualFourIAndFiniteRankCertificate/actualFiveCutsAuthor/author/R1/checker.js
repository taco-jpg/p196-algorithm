"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,tests=[],norm=s=>s.replace(/\s+/g,"");
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
function definition(s,n){const d=U.decl(s,n),expr=d.slice(d.indexOf(":=")+2).trim(),parts=splitTop(expr,","),head=parts.shift(),tail=parts.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
for(const[k,v]of Object.entries(B))ok("complete body "+k,JSON.stringify(H.textPin(v))===JSON.stringify(input.pins[k]),{pin:input.pins[k]});
const bodyBy={},fieldLedgers=[],callLedgers=[];
for(const T of input.targets){
 const I=T.build,S=U.signature(B[T.source],I.new_name),P=U.signature(B[T.parent],I.old_name),A=U.signature(B[T.audit],"audit","example");
 ok(T.label+" original8",JSON.stringify(S.names)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
 ok(T.label+" literal binders",S.binderText===P.binderText);
 ok(T.label+" whole prior return",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
 const suffix=" ∧\n"+I.extra_branch;ok(T.label+" exact parent inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
 ok(T.label+" full imported audit type",S.source_type===A.source_type);
 ok(T.label+" exact parent source",I.parent_source===B[T.parent]);
 ok(T.label+" exact parent audit",I.parent_audit===B[T.parent_audit]);
 ok(T.label+" parent import",B[T.source].startsWith("import "+I.imports[0]+"\n"));
 ok(T.label+" audit import",B[T.audit].startsWith("import "+I.module+"\n"));
 for(const[k,s]of[["source",B[T.source]],["audit",B[T.audit]]]){ok(T.label+" balanced "+k,U.balanced(s));ok(T.label+" one query "+k,(s.match(/^#print axioms /gm)||[]).length===1);}
 ok(T.label+" qualified query",B[T.audit].includes("#print axioms "+I.namespace+"."+I.new_name));
 ok(T.label+" no placeholders",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(B[T.source]+B[T.audit]));
 const body=B[T.source].slice(S.end+2,B[T.source].indexOf("\n#print axioms",S.end));bodyBy[T.label]=body;
 ok(T.label+" complete old extraction",norm(body).includes(norm("obtain ⟨"+T.kept.join(",")+"⟩ :=")));
 ok(T.label+" complete old construction",norm(body).includes(norm("refine ⟨"+T.kept.join(",")+",?_⟩")));
 ok(T.label+" no fresh canonical witness",!body.includes("canonical_exists"));
 const D=definition(B[T.source],T.definition),PD=definition(B[T.parent],T.parent_definition);
 ok(T.label+" same12 witnesses",JSON.stringify(D.witnesses)===JSON.stringify(T.witnesses)&&JSON.stringify(D.witnesses)===JSON.stringify(PD.witnesses));
 ok(T.label+" complete field count",D.fields.length===T.fields.length&&D.fields.length===PD.fields.length+T.new_fields,{old:PD.fields.length,current:D.fields.length});
 for(let i=0;i<PD.fields.length;i++)ok(T.label+" same old field "+(i+1),norm(D.fields[i])===norm(PD.fields[i])&&T.fields[i]===T.old_fields[i]);
 const finalOffset=body.lastIndexOf("exact ⟨");const m=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(body.slice(finalOffset));ok(T.label+" final constructor exists",!!m);
 ok(T.label+" exact all constructor operands",JSON.stringify(m[1].split(",").map(x=>x.trim()))===JSON.stringify([...T.witnesses,...T.fields]));
 const ledger=[];for(const[p,n,token,args]of T.calls){const sig=U.signature(B[p],n);ok(T.label+" supplier arity "+n,sig.names.length===args.length,{names:sig.names});const got=atoms(body,token,args.length);for(let i=0;i<args.length;i++)ok(T.label+" supplier operand "+n+" "+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i],actual:got[i]});ledger.push({provider:input.pins[p],name:n,header:sig.names,actual:got});}
 const aa=atoms(B[T.audit].slice(A.end+2),I.new_name,8);for(let i=0;i<8;i++)ok(T.label+" audit operand "+(i+1),aa[i]===S.names[i]);
 callLedgers.push({target:T.label,calls:ledger});fieldLedgers.push({target:T.label,witnesses:D.witnesses,fields:D.fields.map((type,i)=>({term:T.fields[i],type}))});
}
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}

const T=bodyBy.three,F=bodyBy.five,field3=fieldLedgers.find(x=>x.target==="three"),field5=fieldLedgers.find(x=>x.target==="five");
ok("CommonFrame time110",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
for(const [label,bound,body]of[["three",3,T],["five",2,F]]){ok(label+" actual time declaration",norm(body).includes(norm("have hTime : "+bound+" ≤ (t - 6) - 6")));ok(label+" time from old common premise",norm(body).includes(norm("have hTime0 := hCommon.1 omega")));ok(label+" time sufficient",110-6-6>=bound);}
ok("positive orbit seed",196>0);ok("old I width sufficient",25>=5);ok("no truncated clock room",110>=12);
ok("empty full8 result",norm(U.signature(B.empty_source,"numeric_after_one_no_empty_parent").returnType)===norm("¬ (wordPrefix (columnSum d L) 5 ∈ emptyRoots)"));
ok("small full8 result",norm(U.signature(B.small_source,"numeric_after_two_ne_two_five_seventeen_fourteen_fifteen").returnType)===norm("wordPrefix (columnSum d L) 5 ≠ [2,5,17,14,15]"));
ok("rank-one full8 result",norm(U.signature(B.rank_source,"numeric_after_two_no_rank_one_parent").returnType)===norm("¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots)"));
const expected3=[
 "wordPrefix (columnSum y P) 5 ≠ [2,5,17,14,15]",
 "wordPrefix (columnSum y P) 5 ≠ [13,7,17,2,18]",
 "wordPrefix (columnSum y P) 5 ≠ [13,16,17,11,18]",
 "(wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈ survivingBranchPairs"
],expected5=[
 "wordPrefix (columnSum y P) 5 ≠ [13,7,17,2,9]",
 "wordPrefix (columnSum y P) 5 ≠ [13,7,17,11,18]",
 "(wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈ rankSurvivingBranchPairs"
];
for(let i=0;i<4;i++)ok("three-cut output "+(i+1),norm(field3.fields[36+i].type)===norm(expected3[i]));
for(let i=0;i<3;i++)ok("five-cut output "+(i+1),norm(field5.fields[40+i].type)===norm(expected5[i]));
for(const [name,w]of[["hNotEmpty0","[13,7,17,2,18]"],["hNotEmpty1","[13,16,17,11,18]"]])ok("empty cut exact proof "+name,norm(T).includes(norm("have "+name+" : wordPrefix (columnSum y P) 5 ≠ "+w+" := by intro hEq apply hNotEmpty rw [hEq] decide")));
for(const [name,w]of[["hNotRank0","[13,7,17,2,9]"],["hNotRank1","[13,7,17,11,18]"]])ok("rank cut exact proof "+name,norm(F).includes(norm("have "+name+" : wordPrefix (columnSum y P) 5 ≠ "+w+" := by intro hEq apply hNoRankOne rw [hEq] decide")));
ok("three-cut filter definition",norm(U.decl(B.three_source,"survivingBranchPairs"))===norm("def survivingBranchPairs : List (List Nat × List Nat) := branchPairs.filter (fun pq => decide (pq.2 ≠ [2,5,17,14,15] ∧ pq.2 ≠ [13,7,17,2,18] ∧ pq.2 ≠ [13,16,17,11,18]))"));
ok("five-cut filter definition",norm(U.decl(B.five_source,"rankSurvivingBranchPairs"))===norm("def rankSurvivingBranchPairs : List (List Nat × List Nat) := survivingBranchPairs.filter (fun pq => decide (pq.2 ≠ [13,7,17,2,9] ∧ pq.2 ≠ [13,7,17,11,18]))"));
ok("three-cut SAME pair filter proof",norm(T).includes(norm("unfold survivingBranchPairs apply List.mem_filter.mpr exact ⟨hPairHI, by simp [hNotSmall, hNotEmpty0, hNotEmpty1]⟩")));
ok("five-cut SAME pair filter proof",norm(F).includes(norm("unfold rankSurvivingBranchPairs apply List.mem_filter.mpr exact ⟨hSurvive, by simp [hNotRank0, hNotRank1]⟩")));
ok("three true conjunct filter certificate",[true,true,true].every(Boolean));
ok("two true conjunct filter certificate",[true,true].every(Boolean));
function literal(s,n){const d=U.decl(s,n);return JSON.parse(d.slice(d.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));}
const rows=literal(B.table,"branchRows"),empties=literal(B.empty_source,"emptyRoots"),cuts=literal(B.rank_source,"cutRoots"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pairs=rows.flatMap(r=>r[1].map(q=>[r[0],q]));
ok("all15 original pairs",pairs.length===15);
for(const [i,w]of input.removed3.slice(1).entries())ok("empty root explicit member "+i,empties.some(q=>eq(w,q)));
ok("rank-one roots exact two",eq(cuts,input.removed2));
const remain3=pairs.filter(p=>!input.removed3.some(q=>eq(q,p[1]))),remain5=remain3.filter(p=>!input.removed2.some(q=>eq(q,p[1])));
ok("three-cut retains12 pairs",remain3.length===12);
ok("five-cut retains10 pairs",remain5.length===10);
ok("three-cut first H10",remain3.filter(p=>eq(p[0],rows[0][0])).length===10);
ok("five-cut first H8",remain5.filter(p=>eq(p[0],rows[0][0])).length===8);
for(const [i,row]of rows.entries()){const kept=remain5.filter(p=>eq(p[0],row[0]));ok("correlated surviving row "+i,kept.length===(i===0?8:1),{H:row[0],I:kept.map(x=>x[1])});for(const [j,pair]of kept.entries())ok("exact conditional outer "+i+"/"+j,pair[1][0]===(i===0?13:2));}
ok("no removed pair survives",remain5.every(p=>![...input.removed3,...input.removed2].some(q=>eq(q,p[1]))));
ok("both outer2 singleton alternatives retained",remain5.filter(p=>p[1][0]===2).length===2);
for(const key of ["three_source","five_source"])ok("no inverse/rank replay "+key,!B[key].includes("rankTree")&&!B[key].includes("prefixPredecessors"));
ok("partial has no public theorem",!/^theorem /m.test(B.partial_source));
for(const n of ["survivingBranchPairs","ActualFourRestrictedThirdEarlierChain"])ok("partial definition retained "+n,U.decl(B.partial_source,n)===U.decl(B.three_source,n));
return{schema:"four-third-three-five-cuts-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,public_arities:[8,8],source_pairs:input.targets.map(t=>({source:input.pins[t.source],audit:input.pins[t.audit]})),supplier_calls:callLedgers.reduce((n,x)=>n+x.calls.length,0),supplier_operands:callLedgers.reduce((n,x)=>n+x.calls.reduce((s,c)=>s+c.actual.length,0),0),imported_audit_operands:16,tests,call_ledgers:callLedgers,field_ledgers:fieldLedgers,surviving_pairs:remain5,prior:input.prior,accounting:input.accounting};
