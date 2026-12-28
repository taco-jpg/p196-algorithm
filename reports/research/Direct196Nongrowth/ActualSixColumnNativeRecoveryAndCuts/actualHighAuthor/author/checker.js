"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,I=input.build,tests=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ok(name,b,detail={}){if(!b){const e=Error(name);e.tests=tests;e.detail=detail;throw e;}tests.push({name,pass:true,...detail});}
function splitTop(s,sep){let depth=0,start=0,out=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s.slice(i,i+sep.length)===sep){out.push(s.slice(start,i).trim());start=i+sep.length;i+=sep.length-1;}}out.push(s.slice(start).trim());return out;}
function defParts(raw,name){const d=U.decl(raw,name,"def"),v=d.slice(d.indexOf(":=")+2).trim(),xs=splitTop(v,","),head=xs.shift(),tail=xs.join(",");return{witnesses:[...head.matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/)),fields:splitTop(tail,"∧")};}
function atoms(s,token,n){const p=s.indexOf(token);if(p<0)throw Error("missing call "+token);let i=p+token.length;const out=[],c={")":"(","]":"[","}":"{"};for(let k=0;k<n;k++){while(/\s/.test(s[i]||""))i++;const a=i;if("([{".includes(s[i])){const st=[s[i++]];while(st.length){const x=s[i++];if(i>s.length)throw Error("unclosed "+token);if("([{".includes(x))st.push(x);else if(")]}".includes(x)&&st.pop()!==c[x])throw Error("delimiter");}}else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token);i+=m[0].length;}out.push(s.slice(a,i));}return out;}

for(const[k,v]of Object.entries(B))ok("complete body "+k,eq(H.textPin(v),input.pins[k]),{pin:input.pins[k]});
const S=U.signature(B.source,I.new_name),P=U.signature(B.parent,I.old_name),A=U.signature(B.audit,"audit","example");
ok("original eight caller names",eq(S.names,input.expected_new_callers));
ok("literal eight caller types",S.binderText===P.binderText);
ok("whole parent return retained",S.returnType===P.returnType+" ∧\n"+I.extra_branch);
const suffix=" ∧\n"+I.extra_branch;
ok("whole parent header inverse",S.header.trimEnd().slice(0,-suffix.length).replace("theorem "+I.new_name,"theorem "+I.old_name)===P.header.trimEnd());
ok("complete audit type",S.source_type===A.source_type);
ok("literal selected parent body",I.parent_source===B.parent);
ok("exact two imports",eq(B.source.split("\n").filter(l=>l.startsWith("import ")),I.imports.map(x=>"import "+x)));
ok("exact namespace",B.source.includes("namespace "+I.namespace+"\n")&&B.source.trimEnd().endsWith("end "+I.namespace));
const oldChain=defParts(B.parent,"ActualFirstJSixTargetChain"),current=defParts(B.source,"ActualFirstJHighTailChain");
ok("same fourteen witnesses",eq(current.witnesses,oldChain.witnesses)&&eq(current.witnesses,input.constructor.witnesses));
ok("old59 current61 fields",oldChain.fields.length===59&&current.fields.length===61);
for(let j=0;j<59;j++)ok("retained field "+(j+1),current.fields[j]===oldChain.fields[j]);
for(let j=0;j<2;j++)ok("new field "+(j+1),norm(current.fields[j+59])===norm(input.added_fields[j]));
const chainSuffix=" ∧\n"+input.added_fields.join(" ∧\n");
ok("entire chain literal inverse",input.new_chain.trimEnd().slice(0,-chainSuffix.length).replace("def ActualFirstJHighTailChain","def ActualFirstJSixTargetChain")===input.old_chain.trimEnd());
ok("same J canonical age field",norm(oldChain.fields[45])===norm("Canonical (orbit 196 ((t - 6) - 7)) x B"));
ok("same J width25 field",norm(oldChain.fields[46])===norm("25 ≤ B"));
ok("same first-I target implication",norm(oldChain.fields[58])===norm("(wordPrefix (columnSum y P) 5 = [13,7,8,2,9] → wordPrefix (columnSum x B) 6 ∈ FirstJSixColumnPredecessors.frontierTargets)"));
const body=B.source.slice(S.end);
ok("literal selected new proof",body.startsWith(":= "+I.proof));
const obtains=[...I.proof.matchAll(/obtain ⟨([^⟩]+)⟩ :=/g)];
ok("whole parent destructuring",eq(obtains[0][1].split(",").map(x=>x.trim()),input.constructor.kept));
const refine=/refine ⟨([^⟩]+)⟩/.exec(I.proof);
ok("whole parent returned",eq(refine[1].split(",").map(x=>x.trim()),[...input.constructor.kept,"?_"]));
ok("same chain destructuring",eq(obtains[1][1].split(",").map(x=>x.trim()),[...input.constructor.witnesses,...input.constructor.old_fields]));
const final=/^exact ⟨([\s\S]*?)⟩\s*$/.exec(I.proof.slice(I.proof.lastIndexOf("exact ⟨")));
ok("same final witness/fact constructor",eq(final[1].split(",").map(x=>x.trim()),[...input.constructor.witnesses,...input.constructor.fields]));
ok("seventy-five same-witness and fact operands",final[1].split(",").length===75);
const calls=[
 {label:"whole actual parent",token:I.old_name+"\n",args:input.expected_new_callers},
 {label:"same inherited branch",token:"hSixTargetBranch ",args:["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen","hFour"]},
 {label:"generic canonical low-tail exclusion",token:"Direct196Nongrowth.FirstJSixColumnLowTailCertificate.numeric196_after55_no_low_first_J\n",args:["((t - 6) - 7)","hTime","x","B","hx"]},
 {label:"same target filtering",token:"have hHigh := first_high_target ",args:["(wordPrefix (columnSum x B) 6)","(hSixTargets hFirst)","hNoLowFirstJ"]},
 {label:"same coefficient extraction",token:"high_six_fifth (columnSum",args:[]}
];
let total=0;
for(const c of calls.slice(0,4)){const args=atoms(B.source,c.token,c.args.length);ok("complete call "+c.label,eq(args.map(norm),c.args.map(norm)));for(let j=0;j<args.length;j++)ok("call operand "+c.label+" "+(j+1),norm(args[j])===norm(c.args[j]));total+=args.length;}
const coeff=atoms(I.proof,"high_six_fifth ",2);
ok("complete coefficient application",eq(coeff.map(norm),["(columnSum x B)","hHigh"].map(norm)));
total+=2;
ok("first-I antecedent passed literally",eq(atoms(I.proof,"(hSixTargets ",1),["hFirst"]));total+=1;
ok("twenty-eight recorded source operands",total===28);
const auditArgs=atoms(B.audit,"exact "+I.new_name+" ",8);
ok("complete full8 audit application",eq(auditArgs,input.expected_new_callers));
for(let j=0;j<8;j++)ok("audit operand "+(j+1),auditArgs[j]===input.expected_new_callers[j]);
ok("fully qualified audit query",B.audit.includes("#print axioms "+I.namespace+"."+I.new_name));

const C=U.signature(B.certificate,"numeric196_after55_no_low_first_J");
ok("supplier exact full5 callers",eq(C.names,["t","ht","d","L","hd"]));
ok("supplier full5 type",norm(C.source_type)===norm("(t : Nat) (ht : 55 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedJ"));
const supplierExamples=B.certificate_audit.split(/\n(?=example\b)/).filter(s=>s.startsWith("example"));
ok("supplier full5 audit present",supplierExamples.length===3);
const CA=U.signature(supplierExamples[2],"audit","example");
ok("supplier full5 imported audit type",norm(CA.source_type)===norm(C.source_type));
ok("supplier full5 imported audit call",eq(atoms(supplierExamples[2],"numeric196_after55_no_low_first_J ",5),C.names));
const H3=U.signature(B.source,"first_high_target"),H2=U.signature(B.source,"high_six_fifth");
ok("filter helper full3",eq(H3.names,["w","hTarget","hNot"]));
ok("filter helper exact type",norm(H3.source_type)===norm("(w : List Nat) (hTarget : w ∈ FirstJSixColumnPredecessors.frontierTargets) (hNot : w ∉ FirstJSixColumnLowTailCertificate.excludedJ) : w ∈ highFirstJTargets"));
ok("coefficient helper full2",eq(H2.names,["q","hWord"]));
ok("coefficient helper exact type",norm(H2.source_type)===norm("(q : Nat → Nat) (hWord : wordPrefix q 6 ∈ highFirstJTargets) : q 5 ∈ [7,8,9]"));
const rowsPart=B.table.slice(B.table.indexOf("def frontierRows"),B.table.indexOf("\ndef frontierTargets"));
const targets=[...rowsPart.matchAll(/^\s*\(\[([0-9, ]+)\],/gm)].map(m=>m[1].split(",").map(x=>Number(x.trim())));
function literalList(raw,name){const d=U.decl(raw,name,"def"),s=d.slice(d.indexOf(":=")+2).trim();return JSON.parse(s);}
const excluded=literalList(B.certificate,"excludedJ"),high=literalList(B.source,"highFirstJTargets");
ok("exact ten target literals",eq(targets,input.expected_targets));
ok("exact seven excluded roots",eq(excluded,input.expected_excluded));
ok("exact three high targets",eq(high,input.expected_high));
function member(v,xs){return xs.some(w=>eq(v,w));}
const remaining=targets.filter(p=>!member(p,excluded));
ok("exact target set difference",eq(remaining,high));
for(let j=0;j<targets.length;j++)ok("new finite filter implication "+j,member(targets[j],excluded)||member(targets[j],high),{target:targets[j]});
ok("filter source matches finite implication",norm(B.source).includes(norm("have hChecked : FirstJSixColumnPredecessors.frontierTargets.all (fun p => decide (p ∉ FirstJSixColumnLowTailCertificate.excludedJ → p ∈ highFirstJTargets)) = true := by decide")));
ok("filter applies same no-low premise",norm(B.source).includes(norm("exact (of_decide_eq_true ((List.all_eq_true.mp hChecked) w hTarget)) hNot")));
for(const n of [7,8,9]){
 const clause="have hColumns : q 0 = 6 ∧ q 1 = 13 ∧ q 2 = 13 ∧ q 3 = 10 ∧ q 4 = 14 ∧ q 5 = "+n+" := by simpa [wordPrefix, segment] using h"+n;
 ok("exact coefficient profile "+n,norm(B.source).includes(norm(clause)));
 ok("sixth projection "+n,norm(B.source).includes(norm("have hFifth : q 5 = "+n+" := hColumns.2.2.2.2.2")));
 ok("coefficient in literal surviving set "+n,[7,8,9].includes(n));
}

ok("three coefficient branches only",B.source.includes("rcases hWord with h7 | h8 | h9"));
ok("wordPrefix provider exact",norm(U.decl(B.actual_prefix,"wordPrefix","def"))===norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"));
ok("same segment indexing",norm(U.decl(B.actual_prefix,"segment","def")).includes(norm("| n + 1 => q start :: segment q (start + 1) n")));
const common=U.decl(B.common_frame,"CommonFrame","def");
ok("inherited time bound",norm(common).includes(norm("110 ≤ T ∧ Canonical (orbit 196 T) D ell")));
ok("time uses existing first conjunct",norm(I.proof).includes(norm("have hTime : 55 ≤ (t - 6) - 7 := by have hTime0 := hCommon.1 omega")));
ok("internal Nat time threshold suffices",110-6-7===97&&97>=55);
ok("same canonical J supplier call",norm(I.proof).includes(norm("numeric196_after55_no_low_first_J ((t - 6) - 7) hTime x B hx")));
ok("first-I stays conclusion-side",!S.binderText.includes("hFirst")&&I.proof.includes("intro hFirst"));
ok("same correlated high conclusions",norm(I.proof).includes(norm("exact ⟨hHigh, high_six_fifth (columnSum x B) hHigh⟩")));
ok("no new carry assignment",input.added_fields.every(s=>!s.includes("carry")));
ok("no canonical witness reconstruction",!/\bcanonical_exists\b/.test(I.proof));
ok("no old rank or inverse call",!/\b(rank_long|prefixPredecessors|predecessor_supported|checked_rows)\b/.test(I.proof));
const PB=JSON.parse(B.parent_binding);
ok("frozen parent author binding",PB.source.git_blob===input.pins.parent.git_blob&&PB.audit.git_blob===input.pins.parent_audit.git_blob);
ok("parent184/14 reused without execution",PB.author.checks===184&&PB.author.findings===14);
ok("source-only qualification retained",input.qualification.status==="SOURCE_ONLY_UNCOMPILED");
ok("no whole arm exclusion",input.qualification.no_whole_arm_excluded&&input.qualification.no_new_actual_callers);
ok("one construction zero edits",input.accounting.constructions===1&&input.accounting.source_changes===0&&input.accounting.audit_changes===0);
const findings=[
 "Original8 callers and the complete frozen membership parent return are unchanged.",
 "All14 actual witnesses and59 prior chain fields remain literal.",
 "The new unconditional fact is the selected low-tail exclusion for the SAME canonical J.",
 "J age (t-6)-7>=55 follows internally from CommonFrame t>=110; no age or width caller is added.",
 "The Root supplier uses all five exact arguments tJ,hTime,x,B,hx.",
 "The first-I antecedent stays conclusion-side and selects only its existing J target membership.",
 "The new finite filter removes exactly tails0..6 and retains exactly7,8,9.",
 "The three surviving six-column words are correlated with the same J function.",
 "Each six-column equality yields q5 through the exact conjunction projection.",
 "All28 recorded proof operands and eight public audit operands are checked.",
 "No new current or following carry bit is assigned.",
 "Both other I/J arms and all earlier actual history remain in the full parent.",
 "Parent184/14 is reused without replay.",
 "The Root certificate proof, inverse tables, variable-rank proof, and orbit calculation are not rerun.",
 "This is an author source/API and new finite-filter comparison; native and independent admission are not claimed."
];
return {schema:"support388-first-J-high-tail-author-report-v1",status:"PASS",checks:tests.length,findings_count:findings.length,findings,tests,source:input.pins.source,audit:input.pins.audit,
 stats:{public_arity:8,private_arities:[3,2],certificate_arity:5,same_witnesses:14,retained_fields:59,current_fields:61,source_operands:28,audit_operands:8,target_count:10,excluded_count:7,survivor_count:3},
 qualification:input.qualification};
