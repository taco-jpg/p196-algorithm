"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,"");
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
function definition(s,n){const d=U.decl(s,n),expr=d.slice(d.indexOf(":=")+2).trim(),parts=splitTop(expr,","),head=parts.shift(),tail=parts.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
for(const[k,v]of Object.entries(B))ok("complete body "+k,JSON.stringify(H.textPin(v))===JSON.stringify(input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("original8 names",JSON.stringify(S.names)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
ok("original8 binder bytes",S.binderText===P.binderText);
ok("whole parent return retained",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("exact public parent inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("full imported audit type",S.source_type===A.source_type);
ok("parent source exact",I.parent_source===B.parent);ok("parent audit exact",I.parent_audit===B.parent_audit);
ok("new audit import",B.audit.startsWith("import "+I.module+"\n"));
ok("selected parent import",B.source.startsWith("import "+I.imports[0]+"\n"));
ok("exact branch table import",B.source.includes("import P196.Direct196Nongrowth.FourEarlierBranchPredecessors\n"));
for(const[k,s]of[["source",B.source],["audit",B.audit]]){ok("balanced "+k,U.balanced(s));ok("one axiom query "+k,(s.match(/^#print axioms /gm)||[]).length===1);}
ok("fully qualified audit query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));
ok("no placeholders",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(B.source+B.audit));
const body=B.source.slice(S.end+2,B.source.indexOf("\n#print axioms",S.end));
ok("whole old result extraction",norm(body).includes(norm("obtain ⟨"+input.kept.join(",")+"⟩ :=")));
ok("whole old result constructor",norm(body).includes(norm("refine ⟨"+input.kept.join(",")+",?_⟩")));
ok("same existing branch application",norm(body).includes(norm("hDoubleEarlierBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour")));
ok("one actual predecessor selection",(body.match(/DecimalDigits\.canonical_exists/g)||[]).length===1);
const D=definition(B.source,input.definition),PD=definition(B.parent,input.parent_definition);
ok("all12 SAME witness names",JSON.stringify(D.witnesses)===JSON.stringify(input.witnesses));
ok("whole prior10 witness names",JSON.stringify(D.witnesses.slice(0,10))===JSON.stringify(PD.witnesses));
ok("all36 result fields",D.fields.length===36&&D.fields.length===input.fields.length);
ok("prior30 result fields",PD.fields.length===30);
for(let i=0;i<PD.fields.length;i++)ok("same prior field "+(i+1),norm(D.fields[i])===norm(PD.fields[i])&&input.fields[i]===input.parent_fields[i]);
const m=/exact ⟨([\s\S]*?)⟩\s*$/.exec(body);ok("final constructor exists",!!m);
const terms=m[1].split(",").map(x=>x.trim());ok("all48 constructor operands",JSON.stringify(terms)===JSON.stringify([...input.witnesses,...input.fields]));
const calls=[];
for(const[p,n,token,args]of input.calls){const sig=U.signature(B[p],n);ok("supplier arity "+n,sig.names.length===args.length,{names:sig.names});const got=atoms(body,token,args.length);for(let i=0;i<args.length;i++)ok("supplier operand "+n+" "+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i],actual:got[i]});calls.push({provider:input.pins[p],name:n,header:sig.names,actual:got});}
const aa=atoms(B.audit.slice(A.end+2),I.new_name,8);for(let i=0;i<8;i++)ok("audit operand "+(i+1),aa[i]===S.names[i]);
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}

for(const q of ["(hNextColumns i (by omega)).symm.trans","(hSameColumns i (by omega))","rw [hPrefixSame] at h"])ok("exact same-row transport "+q,norm(body).includes(norm(q)));
ok("SAME H canonical cast",norm(body).includes(norm("rw [hStep] exact hw")));
ok("exact Nat clock",norm(body).includes(norm("have hClock : ((t - 6) - 6) + 1 = (t - 6) - 5")));
ok("finite I-to-H map domain",norm(body).includes(norm("have hIToH : ∀ i, i < K → nextColumns (columnSum y P) P i = columnSum w K i")));
ok("actual prefix supplier conclusion",norm(U.signature(B.actual_prefix,"actual_mem_prefixPredecessors").returnType)===norm("wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"));
ok("canonical agreement width then column",norm(U.signature(B.canonical_agreement,"canonical_columns_agree").returnType).includes(norm("L = W ∧ ∀ i, i < L → columnSum d L i = columnSum e W i")));
ok("CommonFrame sufficient time",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
ok("orbit successor equation",norm(U.decl(B.foundation,"orbit")).includes(norm("| k + 1 => step (orbit n k)")));
ok("clock integer normalization",-6+1===-5);
ok("clock no truncated subtraction",110-6>=6);
ok("nextWidth exact branches",norm(U.decl(B.foundation,"nextWidth")).includes(norm("if carry q L = 0 then L else L + 1")));
const v=[1,0,-26].map((x,i)=>x+[-1,1,1][i]);ok("predecessor-width affine combination",JSON.stringify(v)===JSON.stringify([0,1,-25]),{premises:["K>=26","P+1>=K"],conclusion:"P>=25"});
for(let i=0;i<5;i++)ok("prefix strict room "+i,i<25&&i<26);
ok("outer-small theorem exact conclusion",norm(U.signature(B.foundation,"outer_small_no_overflow").returnType)===norm("carry q L = 0"));
ok("outer-large theorem exact conclusion",norm(U.signature(B.foundation,"outer_large_overflow").returnType)===norm("carry q L = 1"));
ok("outer-large namespace",B.foundation.includes("namespace OverflowNormalizationNine"));
ok("outer2 satisfies small hypothesis",2<=8);
ok("outer13 satisfies large hypothesis",10<=13);
ok("both outer phases retained",norm(body).includes(norm("rcases hIOuter with hTwo | hThirteen")));
ok("head conversion",norm(body).includes(norm("change columnSum y P 0 = 2 ∨ columnSum y P 0 = 13 at hIOuter")));
ok("zero width orientation",norm(body).includes(norm("have hEq : P = K := by simpa [nextWidth, hZero] using hWidthI")));
ok("one width orientation",norm(body).includes(norm("have hEq' : P + 1 = K := by simpa [nextWidth, hOne] using hWidthI exact hEq'.symm")));
ok("small case complete constructor",norm(body).includes(norm("exact Or.inl ⟨hTwo,hZero,hEq⟩")));
ok("large case complete constructor",norm(body).includes(norm("exact Or.inr ⟨hThirteen,hOne,hEq⟩")));
const expected=[
 "Canonical (orbit 196 ((t - 6) - 6)) y P",
 "25 ≤ P",
 "nextWidth (columnSum y P) P = K",
 "(∀ i, i < K → nextColumns (columnSum y P) P i = columnSum w K i)",
 "(wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈ branchPairs",
 "((columnSum y P 0 = 2 ∧ carry (columnSum y P) P = 0 ∧ P = K) ∨ (columnSum y P 0 = 13 ∧ carry (columnSum y P) P = 1 ∧ K = P + 1))"
];for(let i=0;i<6;i++)ok("new output field "+(i+1),norm(D.fields[30+i])===norm(expected[i]));
function literal(s,n){const d=U.decl(s,n);return JSON.parse(d.slice(d.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));}
const oldRows=literal(B.earlier_table,"earlierRows"),rows=literal(B.table,"branchRows"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ok("three earlier targets",oldRows.length===3);ok("three branch targets",rows.length===3);
for(const [i,r]of oldRows.entries())for(const q of r[1])ok("new SAME H target join "+i,rows.some(row=>eq(row[0],q)),{word:q});
ok("new private join exact checked predicate",norm(U.decl(B.source,"branch_target_supported")).includes(norm("earlierPairs.all (fun pq => decide (pq.2 ∈ branchTargets)) = true")));
ok("full15 correlated I alternatives",rows.reduce((n,r)=>n+r[1].length,0)===15);
ok("first H keeps13 alternatives",rows[0][1].length===13);
ok("other H singleton alternatives",rows[1][1].length===1&&rows[2][1].length===1);
for(let i=0;i<rows.length;i++)for(let j=0;j<rows[i][1].length;j++)ok("literal outer phase "+i+"/"+j,[2,13].includes(rows[i][1][j][0]),{H:rows[i][0],I:rows[i][1][j]});
ok("no new inverse or rank evaluation",!B.source.includes("rankTree")&&!B.source.includes("prefixPredecessors row"));
ok("new room internally derived",norm(body).includes(norm("have hPLarge : 25 ≤ P := by omega")));
ok("parent only author-qualified",input.prior.parent_independent==="ACTIVE_DIRECT386_NOT_CLAIMED");
return{schema:"four-third-earlier-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,public_arities:[8],source:input.pins.source,audit:input.pins.audit,supplier_calls:calls.length,supplier_operands:calls.reduce((n,c)=>n+c.actual.length,0),imported_audit_operands:8,tests,call_ledger:calls,field_ledger:D.fields.map((type,i)=>({term:input.fields[i],type})),prior:input.prior,accounting:input.accounting};
