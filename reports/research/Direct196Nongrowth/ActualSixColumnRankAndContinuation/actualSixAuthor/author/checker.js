"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ok(name,b,detail={}){if(!b){const e=Error(name);e.tests=tests;e.detail=detail;throw e;}tests.push({name,pass:true,...detail});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}out.push(s.slice(start).trim());return out;}
function defParts(raw,name){const d=U.decl(raw,name,"def"),v=d.slice(d.indexOf(":=")+2).trim(),xs=splitTop(v,","),head=xs.shift(),tail=xs.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing call "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}
for(const[k,v]of Object.entries(B))ok("whole input body "+k,eq(H.textPin(v),input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("original eight caller names",eq(S.names,input.expected_new_callers));
ok("literal original eight caller types",S.binderText===P.binderText);
ok("entire parent result plus one branch",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("literal parent public inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("complete audit public type",S.source_type===A.source_type);
ok("exact selected parent body",I.parent_source===B.parent);
ok("two exact source imports",eq(B.source.split("\n").filter(l=>l.startsWith("import ")),I.imports.map(x=>"import "+x)));
ok("full source namespace",B.source.includes("namespace "+I.namespace+"\n")&&B.source.trimEnd().endsWith("end "+I.namespace));
const old=defParts(B.parent,"ActualThreeFourthEarlierChain"),cur=defParts(B.source,"ActualFirstJSixTargetChain");
ok("same fourteen witnesses",eq(cur.witnesses,old.witnesses)&&eq(cur.witnesses,input.constructor.witnesses));
ok("old58 and new59 fields",old.fields.length===58&&cur.fields.length===59);
for(let i=0;i<old.fields.length;i++)ok("retained field "+(i+1),cur.fields[i]===old.fields[i]);
ok("exact new conditional membership",norm(cur.fields[58])===norm(input.appended_field));
ok("literal entire chain inverse",input.new_chain.trimEnd().slice(0,-(" ∧\n"+input.appended_field).length).replace("def ActualFirstJSixTargetChain","def ActualThreeFourthEarlierChain")===input.old_chain.trimEnd());
ok("canonical SAME J time retained",norm(old.fields[45])===norm("Canonical (orbit 196 ((t - 6) - 7)) x B"));
ok("J width25 retained",norm(old.fields[46])===norm("25 ≤ B"));
ok("same final three carry profile",norm(old.fields[57])===norm("ThreeFourthCarryProfile (columnSum x B) B (columnSum y P)"));
const body=B.source.slice(S.end);
ok("complete generated proof retained",body.startsWith(":= "+I.proof));
const obtain=/obtain ⟨([^⟩]+)⟩ :=/.exec(I.proof);
ok("whole parent constructor operands",eq(obtain[1].split(",").map(x=>x.trim()),input.constructor.kept));
const refine=/refine ⟨([^⟩]+)⟩/.exec(I.proof);
ok("whole parent constructor returned",eq(refine[1].split(",").map(x=>x.trim()),[...input.constructor.kept,"?_"]));
const allObtains=[...I.proof.matchAll(/obtain ⟨([^⟩]+)⟩ :=/g)];
ok("same chain destructuring",eq(allObtains[1][1].split(",").map(x=>x.trim()),[...input.constructor.witnesses,...input.constructor.old_fields]));
const final=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(I.proof.slice(I.proof.lastIndexOf("exact ⟨")));
ok("same final existential constructor",eq(final[1].split(",").map(x=>x.trim()),[...input.constructor.witnesses,...input.constructor.fields]));
ok("seventy-three returned witness and fact operands",final[1].split(",").length===73);

const calls=[
 {label:"whole actual parent",token:I.old_name+"\n",args:input.expected_new_callers},
 {label:"inherited branch",token:"hThreeCaseBranch ",args:["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"]},
 {label:"same first I helper",token:"exact first_I_six_target ",args:["(columnSum x B)","(columnSum y P)","B","hThreePorts","hFirst"]},
 {label:"same first J helper",token:"exact first_six_target ",args:["q","hFirstPorts.2.1","hFirstPorts.2.2.2.2"]}
];
let operands=0;
for(const c of calls){const args=atoms(B.source,c.token,c.args.length);ok("complete call "+c.label,eq(args.map(norm),c.args.map(norm)));for(let i=0;i<args.length;i++)ok("operand "+c.label+" "+(i+1),norm(args[i])===norm(c.args[i]));operands+=args.length;}
ok("twenty-five actual and local operands",operands===25);
const auditArgs=atoms(B.audit,"exact "+I.new_name+" ",8);
ok("complete audit application",eq(auditArgs,input.expected_new_callers));
for(let i=0;i<8;i++)ok("audit operand "+(i+1),auditArgs[i]===input.expected_new_callers[i]);
ok("fully qualified audit axiom query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));
const H3=U.signature(B.source,"first_six_target"),H5=U.signature(B.source,"first_I_six_target");
ok("full3 interval helper",eq(H3.names,["q","hPrefix","hFive"]));
ok("full5 same-profile helper",eq(H5.names,["q","u","N","hPorts","hFirst"]));
ok("full3 literal type",norm(H3.source_type)===norm("(q : Nat → Nat) (hPrefix : wordPrefix q 5 = [6,13,13,10,14]) (hFive : q 5 ≤ 9) : wordPrefix q 6 ∈ FirstJSixColumnPredecessors.frontierTargets"));
ok("full5 literal type",norm(H5.source_type)===norm("(q u : Nat → Nat) (N : Nat) (hPorts : ThreeFourthCarryProfile q N u) (hFirst : wordPrefix u 5 = [13,7,8,2,9]) : wordPrefix q 6 ∈ FirstJSixColumnPredecessors.frontierTargets"));
const profile=U.decl(B.parent,"ThreeFourthCarryProfile","def");
ok("first I exact inlet",norm(profile).includes(norm("wordPrefix u 5 = [13,7,8,2,9]")));
ok("first J exact prefix",norm(profile).includes(norm("wordPrefix q 5 = [6,13,13,10,14]")));
ok("first J exact carry words",norm(profile).includes(norm("wordPrefix (carry q) 6 = [0,0,1,1,1,1] ∧ wordPrefix (fun j => carry q (N - j)) 6 = [0,1,1,1,1,0] ∧ q 5 ≤ 9")));
ok("first profile projections preserve prefix and bound",B.source.includes("first_six_target q hFirstPorts.2.1 hFirstPorts.2.2.2.2"));
ok("other first-prefix contradiction",norm(B.source).includes(norm("have hBad : ([13,7,8,2,9] : List Nat) = [2,7,1,8,2] := hFirst.symm.trans hSecondPorts.1")));
ok("other second-prefix contradiction",norm(B.source).includes(norm("have hBad : ([13,7,8,2,9] : List Nat) = [2,7,1,8,4] := hFirst.symm.trans hThirdPorts.1")));
ok("no other branch selected globally",I.proof.includes("intro hFirst")&&!S.binderText.includes("hFirst"));
const tablePart=B.table.slice(B.table.indexOf("def frontierRows"),B.table.indexOf("\ndef frontierTargets"));
const targets=[...tablePart.matchAll(/^\s*\(\[([0-9, ]+)\],/gm)].map(m=>m[1].split(",").map(s=>Number(s.trim())));
ok("exact ten stored target definitions",eq(targets,input.expected_targets));
ok("target selector is map fst",norm(B.table).includes(norm("def frontierTargets : List (List Nat) := frontierRows.map Prod.fst")));
for(let j=0;j<targets.length;j++){
 ok("stored target prefix "+j,eq(targets[j].slice(0,5),input.expected_first_arm.j));
 ok("stored target sixth coefficient "+j,targets[j].length===6&&targets[j][5]===j);
}
ok("closed Nat interval has endpoints0/9",targets[0][5]===0&&targets[9][5]===9);
for(let j=1;j<targets.length;j++)ok("closed interval adjacency "+j,targets[j][5]===targets[j-1][5]+1);
ok("wordPrefix uses segment",norm(U.decl(B.actual_prefix,"wordPrefix","def"))===norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
ok("segment successor takes SAME q start",norm(U.decl(B.actual_prefix,"segment","def")).includes(norm("| n + 1 => q start :: segment q (start + 1) n")));
ok("literal five coefficient decomposition",norm(B.source).includes(norm("have hColumns : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧ q 3 = 10 ∧ q 4 = 14 := by simpa [wordPrefix, segment] using hPrefix")));
ok("literal six coefficient expansion",norm(B.source).includes(norm("have hSix : wordPrefix q 6 = [6,13,13,10,14,q 5] := by simp [wordPrefix, segment, h0, h1, h2, h3, h4]")));
const interval="have hCases : "+Array.from({length:10},(_,i)=>"q 5 = "+i).join(" ∨ ")+" := by omega";
ok("all-Nat interval contract",norm(B.source).includes(norm(interval)));
ok("membership only unfolds stored target definitions",norm(B.source).includes(norm("simpa [FirstJSixColumnPredecessors.frontierTargets, FirstJSixColumnPredecessors.frontierRows] using hCases")));
ok("no new rank/inverse/canonical construction call",!/\b(rank_long|numeric196_time_le_rank|canonical_exists|actual_mem_prefixPredecessors|predecessor_supported|checked_rows)\b/.test(I.proof));
ok("first reflected-after bit remains absent from new field",!input.appended_field.includes("carry"));
ok("other two cases remain in original profile",profile.includes("[2,7,1,8,2]")&&profile.includes("[2,7,1,8,4]"));
const peer=JSON.parse(B.parent_peer);
ok("closed parent peer bound to exact source",peer.source.git_blob===input.pins.parent.git_blob);
ok("closed parent peer bound to exact audit",peer.audit.git_blob===input.pins.parent_audit.git_blob);
ok("parent peer reused only",peer.checks===536&&peer.findings===9);
ok("source-only qualification",input.qualification.status==="SOURCE_ONLY_UNCOMPILED"&&!input.qualification.first_arm_excluded);
ok("one construction zero candidate edits",input.accounting.constructions===1&&input.accounting.source_changes===0&&input.accounting.audit_changes===0);
const findings=[
 "Original eight public callers and whole parent return remain literal.",
 "The same fourteen actual witnesses and all58 old chain fields are preserved.",
 "The new59th field is conditional on the existing first I prefix; it is not a new caller premise.",
 "The complete first I/J profile supplies the same Jprefix and J5<=9.",
 "The helper's first-profile projections select the existing Jprefix and upper bound exactly.",
 "Other profile arms contradict only the local first-I antecedent; neither is removed from the theorem.",
 "wordPrefix6 extends the same five coefficients by the free q5 value.",
 "The ten target definitions have exactly that fixed prefix and consecutive sixth values0 through9.",
 "The all-Nat interval proof introduces no following reflected-carry assignment.",
 "All25 new actual/local proof operands and eight imported audit operands are checked.",
 "The same canonical J time and width>=25 remain retained; no witness reconstruction occurs.",
 "No inverse, orbit, rank induction, parent proof, or native computation is replayed.",
 "The closed parent536/9 receipt is bound separately; the new table is used only through target definitions.",
 "This is an author source/API comparison. Lean compilation, independent target review, and table native status are not claimed."
];
return {schema:"support388-first-J-six-target-author-report-v1",status:"PASS",checks:tests.length,findings_count:findings.length,findings,tests,
 source:input.pins.source,audit:input.pins.audit,stats:{public_arity:8,private_arities:[3,5],same_witnesses:14,retained_fields:58,current_fields:59,target_count:10,source_operands:25,audit_operands:8},qualification:input.qualification};
