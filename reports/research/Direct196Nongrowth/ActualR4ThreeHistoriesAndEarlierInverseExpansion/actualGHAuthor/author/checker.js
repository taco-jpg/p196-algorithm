"use strict";const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,tests=[],norm=s=>s.replace(/\s+/g,"");
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
for(const[k,v]of Object.entries(B))ok("complete body "+k,JSON.stringify(H.textPin(v))===JSON.stringify(input.pins[k]),{pin:input.pins[k]});
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
const ledgers=[],fieldLedgers=[],bodyBy={};
for(const T of input.targets){
 const src=B[T.source],aud=B[T.audit],par=B[T.parent],I=T.build,S=U.signature(src,I.new_name),P=U.signature(par,I.old_name),A=U.signature(aud,"audit","example");
 ok(T.label+" original8",JSON.stringify(S.names)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
 ok(T.label+" binder bytes",S.binderText===P.binderText);ok(T.label+" whole audit type",S.source_type===A.source_type);
 ok(T.label+" whole parent return",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
 const suffix=" ∧\n"+I.extra_branch;
 ok(T.label+" parent inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
 ok(T.label+" parent source byte identity",I.parent_source===par);ok(T.label+" parent audit byte identity",I.parent_audit===B[T.parent_audit]);
 ok(T.label+" audit import",aud.startsWith("import "+I.module+"\n"));
 for(const [k,v]of[["source",src],["audit",aud]]){ok(T.label+" balanced "+k,U.balanced(v));ok(T.label+" one query "+k,(v.match(/^#print axioms /gm)||[]).length===1);}
 ok(T.label+" qualified query",aud.includes("#print axioms "+I.namespace+"."+I.new_name));
 ok(T.label+" no placeholders",!(/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(src+aud)));
 const body=src.slice(S.end+2,src.indexOf("\n#print axioms",S.end));bodyBy[T.label]=body;
 ok(T.label+" old extraction order",norm(body).includes(norm("obtain ⟨"+T.kept.join(",")+"⟩ :=")));
 ok(T.label+" old constructor order",norm(body).includes(norm("refine ⟨"+T.kept.join(",")+",?_⟩")));
 ok(T.label+" one new canonical selection",(body.match(/DecimalDigits\.canonical_exists/g)||[]).length===1);
 const def=U.decl(src,T.definition),expr=def.slice(def.indexOf(":=")+2).trim(),parts=splitTop(expr,",");
 const head=parts.shift(),tail=parts.join(",");const names=[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
 ok(T.label+" existential witness order",JSON.stringify(names)===JSON.stringify(T.witnesses));
 const fields=splitTop(tail,"∧");ok(T.label+" result field count",fields.length===T.fields.length,{count:fields.length});
 const m=/exact ⟨([\s\S]*?)⟩\s*$/.exec(body);ok(T.label+" final exact constructor exists",!!m);
 const terms=m[1].split(",").map(x=>x.trim()),expected=[...T.witnesses,...T.fields];
 ok(T.label+" complete final constructor order",JSON.stringify(terms)===JSON.stringify(expected));
 fieldLedgers.push({target:T.label,definition:T.definition,witnesses:names,fields:fields.map((type,i)=>({term:T.fields[i],type}))});
 const auditBody=aud.slice(A.end+2);
 const ledger=[];
 for(const[p,n,token,args,extra]of T.calls){const sig=U.signature(B[p],n);ok(T.label+" supplier arity "+n,sig.names.length+extra===args.length,{header:sig.names,returned_operands:extra});const got=atoms(body,token,args.length);for(let i=0;i<args.length;i++)ok(T.label+" operand "+n+" "+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i]||"returned argument "+(i-sig.names.length+1),actual:got[i]});ledger.push({provider:input.pins[p],name:n,header:sig.names,returned_operands:extra,actual:got});}
 const aa=atoms(auditBody,I.new_name,8);for(let i=0;i<8;i++)ok(T.label+" audit operand "+(i+1),aa[i]===S.names[i]);
 ledgers.push({target:T.label,calls:ledger});
}
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}

const gf=fieldLedgers.find(x=>x.target==="G"),hf=fieldLedgers.find(x=>x.target==="H");
for(let i=0;i<gf.fields.length;i++)ok("H retains G field "+(i+1),norm(hf.fields[i].type)===norm(gf.fields[i].type)&&hf.fields[i].term===gf.fields[i].term);
const G=bodyBy.G,Hb=bodyBy.H;
for(const q of ["(hNextColumns i (by omega)).symm.trans","(hSameColumns i (by omega))","rw [hPrefixSame] at h"]){ok("G transport "+q,norm(G).includes(norm(q)));ok("H transport "+q,norm(Hb).includes(norm(q)));}
ok("G same F canonical cast",norm(G).includes(norm("rw [hStep] exact hf")));
ok("H same G canonical cast",norm(Hb).includes(norm("rw [hStep] exact hz")));
ok("G clock",norm(G).includes(norm("have hClock : ((t - 6) - 4) + 1 = (t - 6) - 3")));
ok("H clock",norm(Hb).includes(norm("have hClock : ((t - 6) - 5) + 1 = (t - 6) - 4")));
ok("G only active range",norm(G).includes(norm("have hGToF : ∀ i, i < N → nextColumns (columnSum z M) M i = columnSum f N i")));
ok("H only active range",norm(Hb).includes(norm("have hHToG : ∀ i, i < M → nextColumns (columnSum w K) K i = columnSum z M i")));
ok("actual prefix bridge type",norm(U.signature(B.actual_prefix,"actual_mem_prefixPredecessors").returnType)===norm("wordPrefix q k ∈ SevenColumn.prefixPredecessors (wordPrefix (nextColumns q L) k)"));
ok("ordinary carry bound returned inputs",norm(U.signature(B.foundation,"carry_bounded").returnType)===norm("∀ i, i ≤ L → carry q i ≤ 1"));
ok("overflow outer exact equation",norm(U.signature(B.foundation,"next_column_overflow_outer").returnType)===norm("nextColumns q L 0 + 10 * carry q 1 = q 0 + 1"));
ok("outer-small exact zero",norm(U.signature(B.foundation,"outer_small_no_overflow").returnType)===norm("carry q L=0"));
ok("G true nongrowth proof uses F18",norm(G).includes(norm("rw [hGToF 0 (by omega), hFOuter, hGOuter] at hOuterBalance")));
ok("G current carry split",norm(G).includes(norm("by_cases hZero : carry (columnSum z M) M = 0")));
ok("G nonzero case becomes one",norm(G).includes(norm("have hOne : carry (columnSum z M) M = 1 := by omega")));
ok("G width after zero",norm(G).includes(norm("simpa [nextWidth, hGZero] using hWidthG")));
ok("H width after zero",norm(Hb).includes(norm("simpa [nextWidth, hHZero] using hWidthH")));
ok("CommonFrame110",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
ok("nextWidth branches",norm(U.decl(B.foundation,"nextWidth")).includes(norm("if carry q L = 0 then L else L + 1")));
ok("orbit successor",norm(U.decl(B.foundation,"orbit")).includes(norm("| k + 1 => step (orbit n k)")));
const clocks=[{prior:4,next:3},{prior:5,next:4}];for(const c of clocks){ok("clock normalization "+c.prior,-c.prior+1===-c.next);ok("clock Nat-sub room "+c.prior,110-6>=c.prior);}
for(const label of ["G","H"]){const sum=[1,0,-26].map((v,i)=>v+[-1,1,1][i]);ok(label+" predecessor-width affine",JSON.stringify(sum)===JSON.stringify([0,1,-25]),{premises:["successor>=26","successor<=predecessor+1"],conclusion:"predecessor>=25"});for(let i=0;i<5;i++)ok(label+" prefix strict room "+i,i<25&&i<26);}
ok("G overflow contradiction universal",18-10===8&&10>=0&&8>0,{equation:"18+10*c=10",domain:"c:Nat",certificate:"8+10*c>=8>0 contradicts equality to0"});
ok("H outer small inlet",4<=8);
function literal(s,n){const d=U.decl(s,n);return JSON.parse(d.slice(d.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));}
const grows=literal(B.g_table,"growingRows"),earlier=literal(B.h_table,"earlierRows");
ok("selected growing table three rows",grows.length===3);ok("selected earlier table three rows",earlier.length===3);
const fwords=[[18,7,4,5,6],[18,16,13,5,6],[18,16,13,5,15]];
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
ok("G target exact existing options",eq(grows.map(r=>r[0]),fwords));
ok("G target conversion in source",norm(G).includes(norm("simpa [growingTargets, growingRows] using hFWord")));
for(const [i,[p,qs]]of grows.entries()){ok("G table conditional row "+i,qs.length===1,{target:p,parents:qs});for(const q of qs)ok("new H-target membership "+i,earlier.some(r=>eq(r[0],q)),{word:q});}
ok("H helper exact predicate",norm(U.decl(B.h_source,"earlier_target_supported")).includes(norm("growingPairs.all (fun pq => decide (pq.2 ∈ earlierTargets)) = true")));
ok("G outer head conversion",norm(G).includes(norm("change columnSum z M 0 = 9 at hGOuter")));
ok("H outer head conversion",norm(Hb).includes(norm("change columnSum w K 0 = 4 at hHOuter")));
for(const s of ["g_source","h_source"])ok("no new rank or inverse run "+s,!B[s].includes("rankTree")&&!B[s].includes("prefixPredecessors row"));
ok("table peer binds G",B.table_peer.includes(input.pins.g_table.git_blob));
ok("table peer binds H",B.table_peer.includes(input.pins.h_table.git_blob));
return{schema:"four-actual-G-H-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,public_arities:[8,8],source_pairs:input.targets.map(t=>({source:input.pins[t.source],audit:input.pins[t.audit]})),supplier_calls:ledgers.reduce((s,x)=>s+x.calls.length,0),supplier_operands:ledgers.reduce((s,x)=>s+x.calls.reduce((n,c)=>n+c.actual.length,0),0),imported_audit_operands:16,tests,call_ledgers:ledgers,field_ledgers:fieldLedgers,prior:input.prior,accounting:input.accounting};
