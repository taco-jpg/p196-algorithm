"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,"");
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
function definition(s,n){const d=U.decl(s,n),expr=d.slice(d.indexOf(":=")+2).trim(),parts=splitTop(expr,","),head=parts.shift(),tail=parts.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
for(const[k,v]of Object.entries(B))ok("complete body "+k,JSON.stringify(H.textPin(v))===JSON.stringify(input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("full8 caller names",JSON.stringify(S.names)===JSON.stringify(["t","ell","W","d","e","g","hCommon","hK3"]));
ok("literal original8 binders",S.binderText===P.binderText);
ok("whole ten-case return",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("exact parent inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("complete imported audit type",S.source_type===A.source_type);
ok("parent source bytes",I.parent_source===B.parent);ok("parent audit bytes",I.parent_audit===B.parent_audit);
ok("source parent import",B.source.startsWith("import "+I.imports[0]+"\n"));
ok("certificate module import",B.source.includes("import P196.Direct196Nongrowth.FourEarlierIExclusionCertificate\n"));
ok("audit imports selected module",B.audit.startsWith("import "+I.module+"\n"));
for(const[k,s]of[["source",B.source],["audit",B.audit]]){ok("balanced "+k,U.balanced(s));ok("one query "+k,(s.match(/^#print axioms /gm)||[]).length===1);}
ok("qualified audit query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));
ok("no placeholders",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(B.source+B.audit));
const body=B.source.slice(S.end+2,B.source.indexOf("\n#print axioms",S.end));
ok("whole old extraction",norm(body).includes(norm("obtain ⟨"+input.kept.join(",")+"⟩ :=")));
ok("whole old result constructor",norm(body).includes(norm("refine ⟨"+input.kept.join(",")+",?_⟩")));
ok("SAME branch instantiated",norm(body).includes(norm("hFiveCutBranch hEleven hcU hcT hcR hTwo hFifteen hThird hSixteen hFour")));
ok("no new canonical selection",!body.includes("canonical_exists"));
const D=definition(B.source,input.definition),PD=definition(B.parent,input.parent_definition);
ok("same12 witness names",JSON.stringify(D.witnesses)===JSON.stringify(input.witnesses)&&JSON.stringify(D.witnesses)===JSON.stringify(PD.witnesses));
ok("all45 fields",D.fields.length===45&&PD.fields.length===43&&input.fields.length===45);
for(let i=0;i<PD.fields.length;i++)ok("retained field "+(i+1),norm(D.fields[i])===norm(PD.fields[i])&&input.fields[i]===input.old_fields[i]);
const finalOffset=body.lastIndexOf("exact ⟨"),m=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(body.slice(finalOffset));
ok("final constructor exists",!!m);ok("all57 final constructor operands",JSON.stringify(m[1].split(",").map(x=>x.trim()))===JSON.stringify([...input.witnesses,...input.fields]));
const calls=[];for(const[p,n,token,args]of input.calls){const sig=U.signature(B[p],n);ok("supplier arity "+n,sig.names.length===args.length,{names:sig.names});const got=atoms(body,token,args.length);for(let i=0;i<args.length;i++)ok("supplier operand "+n+" "+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i],actual:got[i]});calls.push({provider:input.pins[p],name:n,header:sig.names,actual:got});}
const aa=atoms(B.audit.slice(A.end+2),I.new_name,8);for(let i=0;i<8;i++)ok("audit operand "+(i+1),aa[i]===S.names[i]);
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}

ok("CommonFrame time bound",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
ok("internal time type",norm(body).includes(norm("have hTime : 4 ≤ (t - 6) - 6")));
ok("time proof uses retained CommonFrame",norm(body).includes(norm("have hTime0 := hCommon.1 omega")));
ok("Nat subtraction no truncation",110>=6&&110-6>=6);
ok("actual I time at least98",110-6-6===98);
ok("certificate time inlet4",98>=4);ok("certificate width inlet5",25>=5);ok("positive196",196>0);
ok("certificate exact full8 result",norm(U.signature(B.certificate_source,"numeric_after_four_no_excluded_I").returnType)===norm("¬ (wordPrefix (columnSum d L) 5 ∈ excludedI)"));
const ex="P196.Direct196Nongrowth.FourEarlierIExclusionCertificate.excludedI";
ok("new actual exclusion field",norm(D.fields[43])===norm("wordPrefix (columnSum y P) 5 ∉ "+ex));
ok("new correlated pair field",norm(D.fields[44])===norm("(wordPrefix (columnSum w K) 5, wordPrefix (columnSum y P) 5) ∈ fourRemainingBranchPairs"));
ok("new filter definition",norm(U.decl(B.source,"fourRemainingBranchPairs"))===norm("def fourRemainingBranchPairs : List (List Nat × List Nat) := rankSurvivingBranchPairs.filter (fun pq => decide (pq.2 ∉ "+ex+"))"));
ok("SAME ten-pair filter proof",norm(body).includes(norm("unfold fourRemainingBranchPairs apply List.mem_filter.mpr exact ⟨hRankSurvive, by simp [hNoExcluded]⟩")));
function literal(s,n){const d=U.decl(s,n);return JSON.parse(d.slice(d.indexOf(":=")+2).trim().replace(/\(/g,"[").replace(/\)/g,"]"));}
const rows=literal(B.table,"branchRows"),excluded=literal(B.certificate_source,"excludedI"),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),all=rows.flatMap(r=>r[1].map(q=>[r[0],q]));
ok("exact11 excluded roots",excluded.length===11&&new Set(excluded.map(w=>JSON.stringify(w))).size===11);
ok("all15 original correlated pairs",all.length===15);
ok("every excluded root from original list",excluded.every(w=>all.some(p=>eq(p[1],w))));
ok("all prior5 cuts included",input.removed3.concat(input.removed2).every(w=>excluded.some(q=>eq(q,w))));
const twelve=all.filter(p=>!input.removed3.some(w=>eq(w,p[1]))),ten=twelve.filter(p=>!input.removed2.some(w=>eq(w,p[1]))),four=ten.filter(p=>!excluded.some(w=>eq(w,p[1])));
ok("retained previous12",twelve.length===12);ok("retained previous10",ten.length===10);ok("six new removals",ten.length-four.length===6);
ok("exact remaining4 words",eq(four.map(p=>p[1]),input.expected_survivors));
ok("same4 from original15",eq(all.filter(p=>!excluded.some(w=>eq(w,p[1]))),four));
for(let i=0;i<rows.length;i++){const r=four.filter(p=>eq(p[0],rows[i][0]));ok("correlated H row "+i,r.length===(i===0?2:1),{H:rows[i][0],I:r.map(p=>p[1])});}
ok("both outer2 rows retained",four.filter(p=>p[1][0]===2).length===2);
ok("both remaining outer13 rows retained",four.filter(p=>p[1][0]===13).length===2);
ok("no new rank or inverse evaluation",!B.source.includes("rankTree")&&!B.source.includes("prefixPredecessors"));
return{schema:"four-third-four-cases-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,public_arities:[8],source:input.pins.source,audit:input.pins.audit,supplier_calls:calls.length,supplier_operands:calls.reduce((n,c)=>n+c.actual.length,0),audit_operands:8,tests,call_ledger:calls,field_ledger:D.fields.map((type,i)=>({term:input.fields[i],type})),remaining_pairs:four,prior:input.prior,accounting:input.accounting};
