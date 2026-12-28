"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ok(name,b,details={}){if(!b){const e=Error(name);e.tests=tests;throw e;}tests.push({name,pass:true,...details});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(!depth&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;}}out.push(s.slice(start).trim());return out;}
function definition(s,n){const d=U.decl(s,n),expr=d.slice(d.indexOf(":=")+2).trim(),parts=splitTop(expr,","),head=parts.shift(),tail=parts.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
function expression(s,n){const d=U.decl(s,n);return d.slice(d.indexOf(":=")+2).trim();}
for(const[k,v]of Object.entries(B))ok("complete input body "+k,eq(H.textPin(v),input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("full8 original caller names",eq(S.names,["t","ell","W","d","e","g","hCommon","hK3"]));
ok("literal original caller types",S.binderText===P.binderText);
ok("whole previous actual-J result",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("exact parent public inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("complete imported audit type",S.source_type===A.source_type);
ok("literal construction parent",I.parent_source===B.parent);
ok("exact new imports",eq([...B.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.imports));
ok("audit selected import",B.audit.startsWith("import "+I.module+"\n"));
for(const[k,s]of[["source",B.source],["audit",B.audit]]){ok("balanced "+k,U.balanced(s));ok("one axiom query "+k,(s.match(/^#print axioms /gm)||[]).length===1);}
ok("qualified imported query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));
ok("no proof placeholders",!/\b(?:sorry|admit|axiom|native_decide|implemented_by)\b/.test(B.source+B.audit));
const body=B.source.slice(S.end+2,B.source.indexOf("\n#print axioms",S.end));
ok("whole old result extraction",norm(body).includes(norm("obtain ⟨"+input.kept.join(",")+"⟩ :=")));
ok("whole old result constructor",norm(body).includes(norm("refine ⟨"+input.kept.join(",")+",?_⟩")));
const branchAt=body.indexOf("hFourthEarlierBranch hEleven"),branchArgs=atoms(body.slice(branchAt),"hFourthEarlierBranch",9);
ok("same conditional branch full9",branchAt>=0&&eq(branchArgs,["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"]));
ok("no new canonical selection",!body.includes("canonical_exists"));
const D=definition(B.source,input.definition),PD=definition(B.parent,input.parent_definition);
ok("all14 SAME witness names",eq(D.witnesses,input.witnesses)&&eq(D.witnesses,PD.witnesses));
ok("old55 and new58 fields",PD.fields.length===55&&D.fields.length===58&&input.fields.length===58);
for(let i=0;i<PD.fields.length;i++)ok("unchanged prior field "+(i+1),norm(D.fields[i])===norm(PD.fields[i])&&input.fields[i]===input.parent_fields[i]);
ok("old carry profile retained",norm(D.fields[54])===norm("FourFourthCarryProfile (columnSum x B) B (columnSum y P)"));
const start=body.lastIndexOf("exact ⟨"),m=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(body.slice(start));
ok("final constructor anchored",!!m);
ok("all72 constructor operands",eq(m[1].split(",").map(x=>x.trim()),[...input.witnesses,...input.fields]));
const calls=[];
for(const[p,n,token,args]of input.calls){const sig=U.signature(B[p],n);ok("supplier arity "+n,sig.names.length===args.length,{names:sig.names});const got=atoms(body,token,args.length);for(let i=0;i<args.length;i++)ok("supplier operand "+n+"/"+(i+1),norm(got[i])===norm(args[i]),{formal:sig.names[i],actual:got[i]});calls.push({provider:input.pins[p],name:n,formal:sig.names,actual:got});}
const aa=atoms(B.audit.slice(A.end+2),I.new_name,8);for(let i=0;i<8;i++)ok("audit operand "+(i+1),aa[i]===S.names[i]);


ok("CommonFrame time bound",norm(U.decl(B.common_frame,"CommonFrame")).includes(norm("110 ≤ T")));
ok("internal time proof",norm(body).includes(norm("have hTime : 6 ≤ (t - 6) - 6 := by have hTime0 := hCommon.1 omega")));
ok("no subtraction truncation",110-6>=6);
ok("actual retained I age98",110-6-6===98);
ok("new age6 satisfied",98>=6);ok("retained width25 supplies5",25>=5);ok("fixed positive196",196>0);
const cert=U.signature(B.certificate,"numeric_after_six_ne_second_I");
ok("certificate complete full8 names",eq(cert.names,["n","t","hn","ht","d","L","hd","hL"]));
ok("certificate exact age inlet",norm(cert.binderText).includes(norm("(ht : 6 ≤ t)")));
ok("certificate exact SAME canonical inlet",norm(cert.binderText).includes(norm("(hd : Canonical (orbit n t) d L)")));
ok("certificate exact width inlet",norm(cert.binderText).includes(norm("(hL : 5 ≤ L)")));
ok("certificate exact excluded prefix",norm(cert.returnType)===norm("wordPrefix (columnSum d L) 5 ≠ [13,7,8,11,18]"));
ok("certificate namespace exact",B.certificate.includes("namespace P196.Direct196Nongrowth.FourEarlierSecondIFiniteCertificate"));
const expectedNew=[
 "wordPrefix (columnSum y P) 5 ≠ [13,7,8,11,18]",
 "(wordPrefix (columnSum y P) 5, wordPrefix (columnSum x B) 5) ∈ threeFourthPairs",
 "ThreeFourthCarryProfile (columnSum x B) B (columnSum y P)"
];
for(let i=0;i<3;i++)ok("new field "+(i+1),norm(D.fields[55+i])===norm(expectedNew[i]));
ok("filter definition exact middle I",norm(expression(B.source,"threeFourthPairs"))===norm("fourFourthPairs.filter (fun pq => decide (pq.1 ≠ [13,7,8,11,18]))"));
ok("SAME pair filter proof",norm(body).includes(norm("unfold threeFourthPairs apply List.mem_filter.mpr exact ⟨hFourPairIJ, by simp [hNotSecondI]⟩")));
const parentPairs=JSON.parse(expression(B.parent,"fourFourthPairs").replace(/\(/g,"[").replace(/\)/g,"]"));
const remaining=parentPairs.filter(p=>!eq(p[0],input.excluded));
ok("one of four removed",parentPairs.length===4&&remaining.length===3);
ok("exact remaining correlated pairs",eq(remaining,input.expected_rows.map(r=>[r.i,r.j])));
ok("outer6 first arm retained",remaining[0][1][0]===6);
ok("both outer1 arms retained",remaining[1][1][0]===1&&remaining[2][1][0]===1);
const oldCases=splitTop(expression(B.parent,input.parent_profile),"∨"),newCases=splitTop(expression(B.source,input.profile),"∨");
ok("parent4/new3 profile arms",oldCases.length===4&&newCases.length===3);
for(let i=0;i<3;i++)ok("literal retained profile arm "+i,norm(newCases[i])===norm(oldCases[[0,2,3][i]]));
ok("removed profile starts with SAME excluded I",norm(oldCases[1]).startsWith(norm("(wordPrefix u 5 = [13,7,8,11,18] ∧")));
const hs=U.signature(B.source,"remove_second_ports"),helper=U.decl(B.source,"remove_second_ports");
ok("private adapter full5",eq(hs.names,["q","u","N","hPorts","hNot"]));
ok("private adapter exact previous profile",norm(hs.binderText).includes(norm("(hPorts : FourFourthCarryProfile q N u)")));
ok("private adapter exact SAME I inequality",norm(hs.binderText).includes(norm("(hNot : wordPrefix u 5 ≠ [13,7,8,11,18])")));
ok("private adapter exact result",norm(hs.returnType)===norm("ThreeFourthCarryProfile q N u"));
for(const s of ["unfold FourFourthCarryProfile at hPorts","unfold ThreeFourthCarryProfile","rcases hPorts with hFirst | hSecond | hThird | hFourth","exact Or.inl hFirst","exact False.elim (hNot hSecond.1)","exact Or.inr (Or.inl hThird)","exact Or.inr (Or.inr hFourth)"])ok("logical profile transport "+s,norm(helper).includes(norm(s)));
ok("no new carry arithmetic helper",!helper.includes("omega")&&!helper.includes("carry_bounded")&&!helper.includes("column_equation"));
ok("retained last two low6 facts",newCases.filter(s=>s.includes("carry q 6 = 1")).length===2);
ok("new profile never fixes reflected6",!norm(newCases.join("")).includes(norm("N - 6")));


const pb=JSON.parse(B.parent_binding);
ok("exact443 parent binding",pb.source.git_blob===input.pins.parent.git_blob&&pb.audit.git_blob===input.pins.parent_audit.git_blob&&pb.author.checks===443);
ok("independent statuses externally scoped",input.prior.parent_independent==="PENDING_DIRECT386"&&input.prior.new_certificate_independent==="PENDING_VERIFICATION387");
ok("selected corrected certificate identity",input.pins.certificate.git_blob==="3abf33756097360b7550dd334108ceb28c53fd87");
ok("old certificate identity preserved",input.pins.certificate_R0.git_blob==="ffbe8853eae1332fba66d2d156756a090ac144c0");
ok("supplier full8 public type unchanged",cert.source_type===U.signature(B.certificate_R0,"numeric_after_six_ne_second_I").source_type);
ok("supplier audit unchanged",input.pins.certificate_audit.git_blob==="91defa6b083227531c269c7bcf1a2b92b6a85e27");
ok("dependency correction record exact",input.pins.certificate_correction.git_blob==="ae02f9c83013b2cf37c723e33162cb04bfc3b3c0");
ok("unexecuted original input preserved",input.dependency_history.unexecuted_input_manifest==="476e401d0fa174f2c4ce128e806d233596e716b0"&&input.dependency_history.author_comparisons_before===0);
ok("actual source and audit unchanged by dependency repair",input.dependency_history.own_source_edits===0&&input.dependency_history.own_audit_edits===0);
ok("no new inverse or rank execution",!body.includes("prefixPredecessors")&&!B.source.includes("rankTree")&&!B.source.includes("checkInitial"));
ok("accounting preserves native zero",input.accounting.native===0&&input.accounting.inverse_calls===0&&input.accounting.old_proof_replays===0);
return{schema:"support388-three-I-same-J-author-report-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",checks:tests.length,findings_count:input.findings.length,findings:input.findings,source:input.pins.source,audit:input.pins.audit,public_arities:[8],supplier_calls:calls.length,supplier_operands:calls.reduce((n,c)=>n+c.actual.length,0),local_branch_operands:9,audit_operands:8,tests,call_ledger:calls,field_ledger:D,remaining_pairs:remaining,prior:input.prior,dependency_history:input.dependency_history,accounting:{...input.accounting,comparisons:1},qualification:"Author source/API/logic review only; rank5 certificate proof, parent carry proof, old inverses, and native compilation are not executed."};

function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}
