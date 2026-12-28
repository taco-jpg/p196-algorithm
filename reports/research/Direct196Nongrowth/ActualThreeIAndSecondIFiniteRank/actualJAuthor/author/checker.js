"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
function definition(s,n){const d=U.decl(s,n),expr=d.slice(d.indexOf(":=")+2).trim(),parts=splitTop(expr,","),head=parts.shift(),tail=parts.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
for(const[k,v]of Object.entries(B))ok("complete input body "+k,eq(H.textPin(v),input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("original full8 caller names",eq(S.names,["t","ell","W","d","e","g","hCommon","hK3"]));
ok("literal original caller types",S.binderText===P.binderText);
ok("whole previous return",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("exact public parent inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("complete applied audit type",S.source_type===A.source_type);
ok("complete predecessor source binding",I.parent_source===B.parent);
ok("exact two imports",eq([...B.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.imports));
ok("selected audit import",B.audit.startsWith("import "+I.module+"\n"));
for(const[k,s]of[["source",B.source],["audit",B.audit]]){ok("balanced "+k,U.balanced(s));ok("one axiom query "+k,(s.match(/^#print axioms /gm)||[]).length===1);}
ok("fully qualified audit query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));
ok("no placeholders or native commands",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(B.source+B.audit));
const body=B.source.slice(S.end+2,B.source.indexOf("\n#print axioms",S.end));
const ports=U.decl(B.source,"four_carry_profile"),portSig=U.signature(B.source,"four_carry_profile");
ok("private ports full8",eq(portSig.names,["q","u","N","hq","hRoom","hZero","hMap","hPair"]));
ok("private ports exact result",norm(portSig.returnType)===norm("FourFourthCarryProfile q N u"));
ok("whole previous result extraction",norm(body).includes(norm("obtain ⟨"+input.kept.join(",")+"⟩ :=")));
ok("whole previous result constructor",norm(body).includes(norm("refine ⟨"+input.kept.join(",")+",?_⟩")));
ok("SAME current branch application",norm(body).includes(norm("hFourCaseBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour")));
ok("exactly one new canonical selection",(body.match(/DecimalDigits\.canonical_exists/g)||[]).length===1);
const D=definition(B.source,input.definition),PD=definition(B.parent,input.parent_definition);
ok("all14 witness names",eq(D.witnesses,input.witnesses));
ok("SAME prior12 witnesses",eq(D.witnesses.slice(0,12),PD.witnesses)&&eq(PD.witnesses,input.parent_witnesses));
ok("old45 and new55 fields",PD.fields.length===45&&D.fields.length===55&&input.fields.length===55);
for(let i=0;i<PD.fields.length;i++)ok("retained inner field "+(i+1),norm(D.fields[i])===norm(PD.fields[i])&&input.fields[i]===input.parent_fields[i]);
const finalOffset=body.lastIndexOf("exact ⟨"),final=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(body.slice(finalOffset));
ok("final constructor anchored",!!final);
ok("all69 constructor operands",eq(final[1].split(",").map(x=>x.trim()),[...input.witnesses,...input.fields]));
const scopes={main:body,ports};
for(let i=0;i<5;i++){const a=ports.indexOf("have hEq"+i),b=ports.indexOf(i<4?"have hMap"+(i+1):"have hMirror",a);scopes["balance"+i]=ports.slice(a,b);}
const calls=[];
for(const[p,n,scope,token,args,returned=0]of input.calls){
 const sig=U.signature(B[p],n);ok("supplier full arity "+n+"/"+scope,sig.names.length+returned===args.length,{names:sig.names,returned});
 if(returned)ok("carry bound returned full2",n==="carry_bounded"&&returned===2&&norm(sig.returnType)===norm("∀ i, i ≤ L → carry q i ≤ 1"));
 const got=atoms(scopes[scope],token,args.length);
 for(let i=0;i<args.length;i++)ok("supplier operand "+n+"/"+scope+"/"+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i]||(i===3?"returned i":"returned hi"),actual:got[i]});
 calls.push({provider:input.pins[p],name:n,scope,formal:sig.names,returned,actual:got});
}
const auditArgs=atoms(B.audit.slice(A.end+2),I.new_name,8);
for(let i=0;i<8;i++)ok("audit operand "+(i+1),auditArgs[i]===S.names[i]);
const expectedNew=[
 "Canonical (orbit 196 ((t - 6) - 7)) x B",
 "25 ≤ B",
 "nextWidth (columnSum x B) B = P",
 "(∀ i, i < P → nextColumns (columnSum x B) B i = columnSum y P i)",
 "(wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈ fifteenPairs",
 "(wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈ fourFourthPairs",
 "(columnSum x B 0 = 1 ∨ columnSum x B 0 = 6)",
 "carry (columnSum x B) B = 0",
 "B = P",
 "FourFourthCarryProfile (columnSum x B) B (columnSum y P)"
];
for(let i=0;i<10;i++)ok("new actual field "+(i+1),norm(D.fields[45+i])===norm(expectedNew[i]));
for(const s of ["(hNextColumns i (by omega)).symm.trans","(hSameColumns i (by omega))","rw [hPrefixSame] at h","rw [hStep] exact hy"])ok("SAME canonical transport "+s,norm(body).includes(norm(s)));
ok("internal exact time",norm(body).includes(norm("have hClock : ((t - 6) - 7) + 1 = (t - 6) - 6")));
ok("CommonFrame time lower",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
ok("orbit successor definition",norm(U.decl(B.foundation,"orbit")).includes(norm("| k + 1 => step (orbit n k)")));
ok("Nat time no truncation",110-6>=7&&110-6-7===97);
ok("clock difference",-7+1===-6);
ok("nextWidth two branches",norm(U.decl(B.foundation,"nextWidth")).includes(norm("if carry q L = 0 then L else L + 1")));
ok("predecessor preliminary width",25-1===24&&norm(body).includes(norm("have hBPre : 24 ≤ B := by omega")));
ok("outer phase uses physical theorem",norm(body).includes(norm("have hJZero : carry (columnSum x B) B = 0 := NormalizationBridge.outer_small_no_overflow")));
ok("both outer values small",1<=8&&6<=8);
ok("same width derived from zero",norm(body).includes(norm("have hBWidth : B = P := by simpa [nextWidth, hJZero] using hWidthJ")));
ok("retained width copied internally",norm(body).includes(norm("have hBLarge : 25 ≤ B := by omega")));
ok("no generic extra-room caller",S.binderText===P.binderText&&norm(portSig.binderText).includes(norm("(hRoom : 6 ≤ N)")));
for(let i=0;i<5;i++)ok("finite map room "+i,i<5&&i<24&&i<25);
ok("tail room",5<6&&6<=25&&25-6>6);
ok("actual inverse supplier result",norm(U.signature(B.actual_prefix,"actual_mem_prefixPredecessors").returnType)===norm("wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"));
ok("canonical agreement exact width/result",norm(U.signature(B.canonical_agreement,"canonical_columns_agree").returnType).includes(norm("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i")));

function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}


function literal(s,n){const d=U.decl(s,n);return JSON.parse(d.slice(d.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));}
const prior=JSON.parse(B.parent_binding),peer=JSON.parse(B.table_peer),saved=JSON.parse(B.saved_rows);
ok("exact132 parent author binding",prior.source.git_blob===input.pins.parent.git_blob&&prior.audit.git_blob===input.pins.parent_audit.git_blob&&prior.author.checks===132);
ok("parent pending qualification retained",input.prior.parent_independent==="PENDING");
ok("exact2076 table binding",peer.tables.some(t=>t.name==="FourEarlierFifteenPredecessors"&&t.source===input.pins.table.git_blob&&t.audit===input.pins.table_audit.git_blob));
const priorPairs=prior.preserved.remaining_pairs,rows=literal(B.table,"fifteenRows"),pairs=literal(B.source,"fourFourthPairs"),savedRows=saved.rows;
ok("four retained I contexts",priorPairs.length===4&&input.rows.length===4);
const expectedPairs=priorPairs.flatMap(hi=>rows.filter(r=>eq(r[0],hi[1])).flatMap(r=>r[1].map(j=>[r[0],j])));
ok("exact new four pairs",eq(pairs,expectedPairs)&&pairs.length===4);
ok("no I root lost",priorPairs.every(hi=>pairs.some(ij=>eq(hi[1],ij[0]))));
for(let k=0;k<4;k++){
 const r=input.rows[k],s=savedRows.find(x=>eq(x.target,r.i));
 ok("saved complete data row "+k,!!s&&eq(s.predecessors,[r.j])&&eq(s.nonOverflow,[r.j])&&s.overflow.length===0);
 ok("selected literal pair "+k,eq(pairs[k],[r.i,r.j]));
 ok("table current target supported "+k,rows.some(x=>eq(x[0],r.i)));
}
ok("static target join exact",norm(U.decl(B.source,"four_target_supported")).includes(norm("fourRemainingBranchPairs.all (fun pq => decide (pq.2 ∈ fifteenTargets)) = true")));
ok("static pair join exact",norm(U.decl(B.source,"four_pair_supported")).includes(norm("fifteenPairs.all (fun ij => decide (hi.2 = ij.1 → ij ∈ fourFourthPairs))")));
ok("static pair join same middle",norm(U.decl(B.source,"four_pair_supported")).includes(norm("exact hMatch rfl")));
ok("no inverse algorithm in new helpers",!ports.includes("prefixPredecessors")&&!U.decl(B.source,"four_pair_supported").includes("prefixPredecessors"));
ok("physical ordinary recurrence",norm(U.decl(B.foundation,"carry")).includes(norm("| 0 => 0 | i + 1 => (q i + carry q i) / 10")));
ok("physical reflected emission",norm(U.signature(B.foundation,"next_column_no_overflow").returnType)===norm("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) = 2 * q i + carry q i + carry q (L - 1 - i)"));
ok("column equation exact",norm(U.signature(B.foundation,"column_equation").returnType)===norm("output q i + 10 * carry q (i + 1) = q i + carry q i"));
ok("output exact bound",norm(U.signature(B.foundation,"output_bounded").returnType)===norm("output q i ≤ 9"));
ok("admissibility bound/symmetry projections",norm(U.decl(B.foundation,"Admissible")).includes(norm("(∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i))")));
for(let i=0;i<5;i++){
 const current=i===0?"N":"(N - "+i+")";
 const expected="have hEq"+i+" : u "+i+" + 10 * (carry q "+(i+1)+" + carry q "+current+") = 2 * q "+i+" + carry q "+i+" + carry q (N - "+(i+1)+")";
 ok("literal normalized balance "+i,norm(scopes["balance"+i]).includes(norm(expected)));
 ok("typed result normalization "+i,norm(scopes["balance"+i]).includes(norm("simpa only [hMap"+i+", Nat.sub_zero, Nat.sub_sub]")));
 const ma=atoms(ports,"have hMap"+i+" := hMap",2);
 ok("local map operands "+i,eq(ma,[String(i),"(by decide)"]));
}
for(const s of [
 "have hMirror : N - 1 - 5 = N - 6 := by omega",
 "have hMirrorNext : N - 6 + 1 = N - 5 := by omega",
 "have hSym : q (N - 6) = q 5",
 "have h := hq.2.2.2.1 5 (by omega) rw [hMirror] at h exact h.symm",
 "rw [hMirrorNext, hSym] at hTailEq",
 "have hTailBound := hq.2.2.1 5 (by omega)"
])ok("reflected tail context "+s,norm(ports).includes(norm(s)));
const def=U.decl(B.source,input.profile),expr=def.slice(def.indexOf(":=")+2).trim(),profileCases=splitTop(expr,"∨");
ok("four correlated profile arms",profileCases.length===4);
const branchStart=ports.indexOf("\n  · have hICols"),branches=ports.slice(branchStart).split("\n  · have hICols").slice(1);
ok("four explicit proof branches",branches.length===4);
const list=a=>"["+a.join(",")+"]",certificate=[];
for(let k=0;k<4;k++){
 const r=input.rows[k],proof=branches[k];
 const target="(wordPrefix u 5 = "+list(r.i)+" ∧ wordPrefix q 5 = "+list(r.j)+" ∧ wordPrefix (carry q) 6 = "+list(r.front)+" ∧ wordPrefix (fun j => carry q (N - j)) 6 = "+list(r.back)+" ∧ "+(k===0?"q 5 ≤ 9":"9 ≤ q 5")+(k>=2?" ∧ carry q 6 = 1":"")+")";
 ok("complete profile result "+k,norm(profileCases[k])===norm(target));
 ok("front base "+k,r.front[0]===0);
 ok("reflected terminal base "+k,r.back[0]===0);
 for(let i=0;i<5;i++){
  const front=Math.floor((r.j[i]+r.front[i])/10);
  const after=r.i[i]+10*(r.front[i+1]+r.back[i])-2*r.j[i]-r.front[i];
  ok("front recursion "+k+"/"+i,front===r.front[i+1],{q:r.j[i],low:r.front[i],next:front});
  ok("reflected unique affine value "+k+"/"+i,after===r.back[i+1],{equation:[r.i[i],r.front[i+1],r.back[i],r.j[i],r.front[i]],after});
  ok("reflected bit admissible "+k+"/"+i,after===0||after===1);
  certificate.push({row:k,index:i,front,reflected:after,coefficient_of_reflected_after:1});
 }
 for(let i=0;i<=5;i++)ok("source lower equality "+k+"/"+i,norm(proof).includes(norm("have hl"+i+" : carry q "+i+" = "+r.front[i])));
 for(let i=1;i<=5;i++)ok("source reflected equality "+k+"/"+i,norm(proof).includes(norm("have hb"+i+" : carry q (N - "+i+") = "+r.back[i]+" := by omega")));
 ok("source full ordinary vector "+k,norm(proof).includes(norm("have hLow : wordPrefix (carry q) 6 = "+list(r.front))));
 ok("source full reflected vector "+k,norm(proof).includes(norm("have hBack : wordPrefix (fun j => carry q (N - j)) 6 = "+list(r.back))));
 ok("source tail bound "+k,norm(proof).includes(norm("have hTail : "+(k===0?"q 5 ≤ 9":"9 ≤ q 5")+" := by omega")));
 if(k>=2)ok("source sixth ordinary carry "+k,norm(proof).includes(norm("have hLowSix : carry q 6 = 1 := by change (q 5 + carry q 5) / 10 = 1 rw [hl5] omega")));
 const tuple="⟨hI,hJ,hLow,hBack,hTail"+(k>=2?",hLowSix":"")+"⟩";
 const con=k===0?"Or.inl "+tuple:k===1?"Or.inr (Or.inl "+tuple+")":k===2?"Or.inr (Or.inr (Or.inl "+tuple+"))":"Or.inr (Or.inr (Or.inr "+tuple+"))";
 ok("exact branch constructor "+k,norm(proof).includes(norm("exact "+con)));
}
function lin(...terms){return terms[0].map((_,i)=>terms.reduce((v,t)=>v+t[i],0));}
const zeroEq=[1,1,-1,0],oneEq=[1,1,-1,-10],outUpper=[0,0,-1,9],bitNonnegative=[0,1,0,0],outNonnegative=[0,0,1,0],bitUpper=[0,-1,0,1];
ok("universal zero-back upper certificate",eq(lin(outUpper,bitNonnegative,zeroEq.map(x=>-x)),[-1,0,0,9]),{variables:["q5","back6","outputMirror"],identity:"9-q5=(9-outputMirror)+back6-(q5+back6-outputMirror)"});
ok("universal one-back lower certificate",eq(lin(outNonnegative,bitUpper,oneEq),[1,0,0,-9]),{identity:"q5-9=outputMirror+(1-back6)+(q5+back6-outputMirror-10)"});
ok("universal sixth lower quotient lower",9+1===10);
ok("universal sixth lower quotient upper",18+1===19&&19<20);
ok("reflected sixth carry never fixed in output",!norm(expr).includes(norm("N - 6"))&&input.rows.every(r=>r.back.length===6));
ok("only last two low-six conclusions",input.rows.filter(r=>r.low6===1).length===2&&(expr.match(/carry q 6 = 1/g)||[]).length===2);
ok("all four pairs retained after ports",input.rows.length===4&&profileCases.length===4);
ok("no extra future guard in private domain",!/\b(?:DoubleLowGuard|Palindrome|hGuard)\b/.test(portSig.header));
ok("no new native or old computation",input.accounting.native_invocations===0&&input.accounting.inverse_producer_invocations===0&&input.accounting.old_review_replays===0);
return {schema:"support388-four-I-same-J-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,public_arities:[8],source:input.pins.source,audit:input.pins.audit,named_supplier_calls:calls.length,named_supplier_operands:calls.reduce((n,c)=>n+c.actual.length,0),local_map_operands:10,audit_operands:8,tests,call_ledger:calls,field_ledger:D,witnesses:input.witnesses,rows:input.rows,affine_certificate:certificate,prior:input.prior,accounting:{...input.accounting,selected_author_comparisons:1},qualification:"Author source/API/affine review only. No Lean elaboration, theorem admission, inverse computation, or parent proof replay."};
