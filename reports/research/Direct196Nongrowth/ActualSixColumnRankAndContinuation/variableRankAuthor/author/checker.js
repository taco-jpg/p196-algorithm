"use strict";
const {H,U}=new Function(input.utility+"return {H,U};")();
const B=input.bodies,tests=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function ok(name,b,detail={}){if(!b){const e=Error(name);e.tests=tests;e.detail=detail;throw e;}tests.push({name,pass:true,...detail});}
function atoms(s,token,n,occurrence=0){
 let p=-1;for(let k=0;k<=occurrence;k++){p=s.indexOf(token,p+1);if(p<0)throw Error("missing call "+token+" occurrence "+occurrence);}
 let i=p+token.length;const out=[],close={")":"(","]":"[","}":"{"};
 for(let k=0;k<n;k++){
  while(/\s/.test(s[i]||""))i++;const a=i;
  if("([{".includes(s[i])){const stack=[s[i++]];while(stack.length){if(i>=s.length)throw Error("unclosed "+token);const c=s[i++];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("delimiter "+token);}}
  else{const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^\d+/.exec(s.slice(i));if(!m)throw Error("atom "+token+" at "+s.slice(i,i+40));i+=m[0].length;}
  while(true){const m=/^\.[A-Za-z_0-9]+/.exec(s.slice(i));if(!m)break;i+=m[0].length;}out.push(s.slice(a,i));
 }return out;
}
function has(name,text){ok(name,norm(B.source).includes(norm(text)));}
for(const[key,raw]of Object.entries(B))ok("whole body pin "+key,eq(H.textPin(raw),input.pins[key]),{pin:input.pins[key]});
ok("one target import",eq(B.source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Sprint.Agent02.Long196"]));
ok("exact namespace",B.source.includes("namespace "+input.namespace+"\n")&&B.source.trimEnd().endsWith("end "+input.namespace));
const code=B.source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
ok("no placeholders or new decision computation",!/\b(sorry|admit|axiom|decide|native_decide|unsafe)\b/.test(code));
ok("no new induction or evaluation",!/\binduction\b|\bset_option\b|#eval|#reduce/.test(code));
ok("exactly two public theorems",eq([...code.matchAll(/^theorem\s+([A-Za-z_0-9]+)/gm)].map(m=>m[1]),input.public_names));
const auditBlocks=B.audit.split(/\n(?=example\b)/).filter(x=>x.startsWith("example"));
ok("two complete imported examples",auditBlocks.length===2);
let publicOperands=0;
for(let j=0;j<input.expected_publics.length;j++){
 const spec=input.expected_publics[j],s=U.signature(B.source,spec.name),a=U.signature(auditBlocks[j],"audit","example");
 ok("public caller ledger "+spec.name,eq(s.names,spec.names),{arity:s.names.length,names:s.names});
 ok("full exact public type "+spec.name,norm(s.source_type)===norm(spec.type));
 ok("imported audit full type "+spec.name,norm(a.source_type)===norm(s.source_type));
 const args=atoms(auditBlocks[j],"@"+input.namespace+"."+spec.name+" ",s.names.length);
 ok("audit full application "+spec.name,eq(args,s.names));
 for(let i=0;i<args.length;i++)ok("audit operand "+spec.name+" "+(i+1),args[i]===s.names[i]);
 publicOperands+=args.length;
}
ok("audit exact source import",B.audit.startsWith("import P196.Direct196Nongrowth.Actual196VariableWidthRank\n"));
ok("two fully qualified axiom reports",eq([...B.audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),input.public_names.map(n=>input.namespace+"."+n)));
ok("no source axiom reports",!/^#print/m.test(B.source));
const contracts=[
 ["longRows","def longPred (width : Nat) (p : Word) : List Word :=\n  if p.length = width then prefixPredecessors p else []"],
 ["prefixR","def RowsClosed (k : Nat) (R : List Nat → Option Nat) : Prop :=\n  ∀ w r, (∀ x ∈ w, x < 19) → R w = some r →\n    ∀ q ∈ longPred k w, ∃ s, R q = some s ∧ s < r"],
 ["prefixCertificate","def CheckedRows (tree : RankTree) (pred : Word → List Word) : Prop :=\n  tree.All (fun p r => checkRow tree pred p r = true)"],
 ["palBridge","L = W ∧ ∀ i, i < L → d i = e i"],
 ["long_source","def N50 : Nat := 925153265399993573340628"],
 ["long_source","theorem orbit196_50 : orbit 196 50 = N50"],
 ["long_source","theorem canonical50 : Canonical N50 d50 24"],
 ["long_source","def q50 : Nat → Nat := columnSum d50 24"],
 ["foundation","def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i"],
 ["foundation","def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)"]
];
for(const[key,s]of contracts)ok("retained provider contract "+key+" "+s.slice(0,65),norm(B[key]).includes(norm(s)));
ok("old CycleFormats premise is longPred-specific",norm(U.signature(B.cycleFormats,"rowsClosed_of_checked").source_type)===norm("{k : Nat} {tree : RankTree} (h : CheckedRows tree (longPred k)) : RowsClosed k (lookup tree)"));
ok("CycleFormats is not imported",!B.source.includes("import P196.Sprint.Agent19.CycleFormats"));

const edges=[
 ["long_source","P196.Agent124ForwardInvariant.Agent124Forward"],
 ["forward_source","P196.Agent117P2641.Agent124PrefixL"],
 ["prefixL","P196.Agent117P2641.Agent124LeadOne"],
 ["leadOne","P196.Agent117P2641.Agent124PrefixR"],
 ["prefixR","P196.Agent104P620Witness.Agent124PrefixK"],
 ["prefixK","P196.Agent104P620Witness.PalindromeBridge"],
 ["prefixK","P196.Agent104P620Witness.FastRowsBase"],
 ["fastRows","P196.Agent104P620Witness.LongRowsBase"],
 ["longRows","P196.Agent104P620Witness.PrefixCertificate"],
 ["palBridge","P196.Foundations.LychrelDigitSums"]
];
for(const[key,path]of edges)ok("literal import edge "+key+" -> "+path,B[key].split("\n").includes("import "+path));
let importedOperands=0;
for(const c of input.calls){
 const s=U.signature(B[c.body],c.name),a=atoms(B.source,c.token,c.args.length,c.occurrence||0);
 ok("supplier header "+c.name+" "+(c.occurrence||0),eq(s.names,c.formal),{formal:c.formal});
 ok("complete application "+c.name+" "+(c.occurrence||0),eq(a.map(norm),c.args.map(norm)),{operands:a});
 for(let j=0;j<a.length;j++)ok("supplier operand "+c.name+" "+(c.occurrence||0)+" "+(j+1),norm(a[j])===norm(c.args[j]));
 if(c.name==="rank_long")ok("rank_long returned operands",norm(s.returnType)===norm("∀ t r, R (wordPrefix (iterPairs q L t).2 k) = some r → t ≤ r"));
 if(c.name==="iterPairs_width_ge"){
  const p=B.forward_source.indexOf("theorem iterPairs_width_ge"),q=B.forward_source.indexOf("\n  |",p);
  ok("width equation-style header",norm(B.forward_source.slice(p,q))===norm("theorem iterPairs_width_ge (q : Nat → Nat) (L : Nat) : ∀ s, L ≤ (iterPairs q L s).1"));
 }
 importedOperands+=a.length;
}
ok("ten existing imported calls",input.calls.length===10);
ok("fifty-six imported operands",importedOperands===56);
ok("full3 new closure application",eq(atoms(B.source,"(checked_prefix_rows_closed ",3),["tree","k","hRows"]));
has("closure retains arbitrary word and rank","intro w r _ hRank q hPred");
has("only the length guard removed","unfold longPred at hPred\n    split at hPred\n    · exact hPred\n    · contradiction");
has("row closure reused without new rank proof","exact @checkedRows_closed tree SevenColumn.prefixPredecessors hRows w q r hRank hPrefix");
has("local time split","have hTime : 50 + (t - 50) = t := by omega");
has("actual orbit split orientation","orbit 196 t = orbit 196 (50 + (t - 50)) := congrArg (orbit 196) hTime.symm");
has("existing orbit50 equality rewritten","_ = orbit N50 (t - 50) := by rw [orbit196_50]");
has("same canonical numeral","have hd' : Canonical (orbit N50 (t - 50)) d L := by rw [← hOrbit] exact hd");
has("canonical width substitution","obtain ⟨hWidth, hDigits⟩ := @SevenColumnKernel.PalindromeBridge.canonical_unique (orbit N50 (t - 50)) d e L (iterPairs q50 24 (t - 50)).1 hd' he subst L");
has("both actual digit positions transported","unfold columnSum reflected rw [hDigits i hi, hDigits ((iterPairs q50 24 (t - 50)).1 - 1 - i) (by omega)]");
has("representation transferred to SAME d","_ = (iterPairs q50 24 (t - 50)).2 i := hRep i hi");
has("prefix width derived internally","have hLong : k ≤ (iterPairs q50 24 (t - 50)).1 := Nat.le_trans hk24 (iterPairs_width_ge q50 24 (t - 50))");
has("both long projectK rewrites","rw [projectK_long k (columnSum d (iterPairs q50 24 (t - 50)).1) (iterPairs q50 24 (t - 50)).1 hLong, projectK_long k (iterPairs q50 24 (t - 50)).2 (iterPairs q50 24 (t - 50)).1 hLong] at hProjection");
has("lookup transport orientation","have hRankIter : lookup tree (wordPrefix (iterPairs q50 24 (t - 50)).2 k) = some r := by rw [← hProjection] exact hRank");
has("existing q50 admissibility","have hAdmissible : Admissible 24 q50 := canonical_admissible N50 d50 24 canonical50");
has("complete existing rank theorem application","exact @Sprint.Agent02.rank_long k (by omega) (lookup tree) (checked_prefix_rows_closed tree k hRows) q50 24 hAdmissible hk24 (t - 50) r hRankIter");

function sum(terms){const out={};for(const[w,v]of terms)for(const[k,a]of Object.entries(v))out[k]=(out[k]||0)+w*a;return Object.fromEntries(Object.entries(out).filter(([,v])=>v!==0).sort());}
const affine=[
 {name:"trajectory width",terms:[[1,{W:1,c:-24}],[1,{k:-1,c:24}]],target:{W:1,k:-1}},
 {name:"mirror index",terms:[[1,{W:1,r:-1,i:-1,c:-1}],[1,{i:1}]],target:{W:1,r:-1,c:-1}},
 {name:"positive k",terms:[[1,{k:1,c:-1}]],target:{k:1,c:-1}}
];
for(const c of affine)ok("symbolic transport "+c.name,eq(sum(c.terms),Object.fromEntries(Object.entries(c.target).sort())));
ok("no additional caller width",!input.expected_publics[1].names.includes("hL"));
ok("arbitrary elapsed time",input.expected_publics[1].names.includes("t")&&input.expected_publics[1].type.includes("(ht : 50 ≤ t)"));
ok("source-only and native-compatibility qualification",input.status.source==="SOURCE_ONLY_UNCOMPILED"&&input.status.current_Long196_native_compatibility==="UNBOUND");
ok("one construction no source edits",input.construction.builds===1&&input.construction.source_edits===0&&input.construction.audit_edits===0);
const findings=[
 "The new closure removes only the existing longPred length guard and reuses checkedRows_closed.",
 "The complete prefix checked-row premise is preserved; no short-row certificate is added.",
 "Both complete public types and all fifteen audit operands match the selected source.",
 "Ten existing supplier calls have all fifty-six recorded operands; the new closure is called with its three arguments.",
 "The time split transports the SAME canonical orbit196 t representation to orbit N50 (t-50).",
 "Canonical uniqueness is already in Long196's transitive imports; no additional PrefixObstruction dependency is introduced.",
 "The canonical width is substituted before both ordinary and reflected digits are transported to pair-columns.",
 "The reflected index is strictly in range because the original index is strictly below the SAME width.",
 "Existing trajectory width monotonicity derives k <= width internally from k <= 24.",
 "projectK_congr and both existing projectK_long rewrites transfer the exact lookup to the iterPairs word.",
 "Existing rank_long is applied at t-50; its induction and the orbit50 calculation are not replayed.",
 "CycleFormats has a different checked-row premise and its concrete cycle modules are not imported.",
 "Three elementary arithmetic consequences are checked as symbolic coefficient identities, without enumeration.",
 "This is an author source/interface comparison, not Lean elaboration, kernel checking, native execution, independent review, or a current-object compatibility binding."
];
return {schema:"p196-variable-width-rank-author-report-v1",status:"PASS",checks:tests.length,findings_count:findings.length,findings,tests,
 scope:{public_arities:[3,12],existing_imported_calls:10,existing_imported_operands:56,new_closure_call_operands:3,audit_calls:2,audit_operands:publicOperands,symbolic_transport_checks:3},
 pins:{source:input.pins.source,audit:input.pins.audit},qualification:input.status};
