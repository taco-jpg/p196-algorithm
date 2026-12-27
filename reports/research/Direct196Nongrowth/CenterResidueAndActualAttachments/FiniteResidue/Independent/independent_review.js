"use strict";
const H=new Function(input.hash_code+";return {utf8,sha256,gitBlob};")();
const P=new Function(input.parser_code+";return {decl,compact,trimComments,topAt,closeAt,binders};")();
const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
const checks=[],findings=[];
function ck(name,pass,detail){checks.push({name,pass:!!pass,detail:detail===undefined?null:detail});if(!pass)throw Error("CHECK_FAILED "+name);}
function eq(name,a,b){ck(name,P.compact(a)===P.compact(b),{actual:a,expected:b});}
function has(name,s,t){ck(name,P.compact(s).includes(P.compact(t)),t);}
const {source:s,audit:a,witness:w,foundation:f}=input.bodies;
for(const [name,raw]of Object.entries(input.bodies)){const p=pin(raw);ck("complete body "+name,JSON.stringify(p)===JSON.stringify(input.pins[name]),p);}
ck("single direct witness import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness"]));
ck("witness imports exact Foundation",w.startsWith("import P196.Foundations.LychrelDigitSums\n"));
ck("explicit witness namespace",w.includes("namespace P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness"));
ck("source opens public witness",s.includes("open P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness"));
ck("audit opens public witness",a.includes("open P196.Direct196Nongrowth.GroupThreeFiniteCenterWitness"));
ck("no new axioms/holes/native shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by)\b/.test(P.trimComments(s)));
for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])has("unchanged source option "+option,s,"set_option "+option);
ck("three public theorems",s.match(/^theorem /gm).length===3);
ck("one private transport helper",s.match(/^private theorem /gm).length===1);
const names=["exact_center_word_residues","center_words_not_late_actual","exact_seeds_not_late_actual"],arities=[0,4,2],types=[];
let auditCursor=0;
for(let i=0;i<3;i++){
 const d=P.decl(s,"theorem "+names[i]),e=P.decl(a,"example",auditCursor);
 auditCursor=e.start+"example".length+e.header.length;
 ck("arity "+names[i],d.names.length===arities[i],d.names);
 eq("literal complete audit domain "+names[i],d.domain,e.domain);
 eq("literal complete audit result "+names[i],d.result,e.result);
 const target="P196.Direct196Nongrowth.GroupThreeFiniteCenterResidue."+names[i];
 eq("direct term audit application "+names[i],e.body,target+(d.names.length?" "+d.names.join(" "):""));
 ck("source axiom command "+names[i],s.includes("#print axioms "+names[i]));
 ck("audit axiom command "+names[i],a.includes("#print axioms "+target));
 types.push({name:names[i],arguments:d.names.length,domain:d.domain,result:d.result,proof:d.body});
}
ck("total explicit arguments six",types.reduce((n,t)=>n+t.arguments,0)===6);
const helper=P.decl(s,"private theorem actual_column_value_mod11");
eq("helper full domain",helper.domain,
"(k L : Nat) (d q : Nat → Nat) (hk : 5 ≤ k) (hc : Canonical (orbit 196 k) d L) (hrep : ∀ i, i < L → columnSum d L i = q i)");
eq("helper exact result",helper.result,"value q L % 11 = 0");
const mod=P.decl(f,"theorem orbit_mod11_eq_zero_of_six_le");
eq("accepted modular complete domain",mod.domain,"(n k : Nat) (hn : 0 < n) (hk : 6 ≤ k)");
eq("accepted modular complete result",mod.result,"orbit n k % 11 = 0");
const modAt=f.indexOf("theorem orbit_mod11_eq_zero_of_six_le");
ck("modular theorem is public AstraModular",f.lastIndexOf("namespace AstraModular",modAt)>f.lastIndexOf("end AstraModular",modAt)&&!f.slice(modAt-8,modAt).includes("private"));
const step=P.decl(f,"theorem step_eq_word_value");
eq("accepted step-value full domain",step.domain,
"(n : Nat) (d q : Nat → Nat) (L : Nat) (hcan : Canonical n d L) (hrep : ∀ i, i < L → columnSum d L i = q i)");
eq("accepted step-value result",step.result,"Lychrel196.step n = value q L");
const stepAt=f.indexOf("theorem step_eq_word_value");
ck("step-value theorem public FoldedDecimal",f.lastIndexOf("namespace FoldedDecimal",stepAt)>f.lastIndexOf("end FoldedDecimal",stepAt)&&!f.slice(stepAt-8,stepAt).includes("private"));
has("source opens exact public providers",s,"open Lychrel196 DecimalDigits FoldedDecimal");
has("exact orbit recursion",f,"def orbit (n : Nat) : Nat → Nat | 0 => n | k + 1 => step (orbit n k)");
has("next-time theorem invocation",helper.body,"AstraModular.orbit_mod11_eq_zero_of_six_le 196 (k+1) (by decide) (by omega)");
ck("positive initial seed",196>0);
ck("threshold offset",5+1===6,{word_time_minimum:5,next_time_minimum:6,no_optimality_claim:true});
has("definitional successor normalization",helper.body,"change step (orbit 196 k) % 11 = 0 at hz");
has("same canonical word representation",helper.body,"rw [step_eq_word_value (orbit 196 k) d q L hc hrep] at hz");
has("transport retains universal finite agreement",helper.domain,"∀ i, i < L → columnSum d L i = q i");
ck("no chosen digit split in helper",!helper.domain.includes("digitsX")&&!helper.domain.includes("qX"));
eq("first public claim exact",types[0].result,"value qX0 25 % 11 = 2 ∧ value qX1 25 % 11 = 5");
eq("residue proof ordinary decide",types[0].proof,"by decide");
eq("word exclusion domain exactly four inputs",types[1].domain,"(k : Nat) (d : Nat → Nat) (hk : 5 ≤ k) (hc : Canonical (orbit 196 k) d 25)");
eq("word exclusion exact two universals",types[1].result,
"(¬ (∀ i, i < 25 → columnSum d 25 i = qX0 i)) ∧ (¬ (∀ i, i < 25 → columnSum d 25 i = qX1 i))");
for(let i=0;i<2;i++){
 has("universal contradiction helper "+i,types[1].proof,"actual_column_value_mod11 k 25 d qX"+i+" hk hc hrep");
 has("residue projection "+i,types[1].proof,"have hr := exact_center_word_residues."+(i+1));
}
ck("two direct contradiction branches",types[1].proof.match(/intro hrep/g).length===2&&types[1].proof.match(/\bomega\b/g).length===2);
const seedStrings=["1002004003009699159949359","1030004003009699159942959"];
eq("seed exclusion domain",types[2].domain,"(k : Nat) (hk : 6 ≤ k)");
eq("seed exclusion exact result",types[2].result,"orbit 196 k ≠ "+seedStrings[0]+" ∧ orbit 196 k ≠ "+seedStrings[1]);
has("seed theorem same-time application",types[2].proof,"AstraModular.orbit_mod11_eq_zero_of_six_le 196 k (by decide) hk");
for(const seed of seedStrings)has("seed branch exact arithmetic "+seed,types[2].proof,"have hbad : "+seed+" % 11 ≠ 0 := by decide");
ck("seed equality rewrite is material",types[2].proof.match(/simpa only \[heq\] using hz/g).length===2);
ck("full25 restrictions only, no prefix family promotion",!types[1].domain.includes("wordPrefix")&&!types[1].result.includes("wordPrefix")&&!types[1].domain.includes("Group"));
has("fixed-width polynomial semantics",f,"def value (d : Nat → Nat) : Nat → Nat | 0 => 0 | L + 1 => value d L + d L * 10 ^ L");
has("exact reflected index",f,"def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat := d (L - 1 - i)");
has("actual folded digit semantics",f,"def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat := d i + reflected d L i");
const arithmetic=[];
for(let which=0;which<2;which++){
 const name="digitsX"+which,begin=w.indexOf("def "+name+" : Nat → Nat"),end=w.indexOf("\ndef qX"+which,begin);
 ck("public digits body "+which,begin>=0&&end>begin);
 const literal=w.slice(begin,end),rows=[...literal.matchAll(/^\s*\|\s*(\d+)\s*=>\s*(\d+)\s*$/gm)].map(m=>[Number(m[1]),Number(m[2])]);
 ck("exact25 digit clauses "+which,rows.length===25,rows);
 ck("zero tail "+which,/\|\s*_\s*=>\s*0\s*$/.test(literal.trim()));
 const digits=rows.map(r=>r[1]);
 for(let i=0;i<25;i++){ck("actual decimal digit "+which+":"+i,rows[i][0]===i&&digits[i]>=0&&digits[i]<=9,{index:rows[i][0],digit:digits[i]});}
 ck("nonzero leading digit "+which,digits[24]>0);
 has("public folded definition "+which,w,"def qX"+which+" : Nat → Nat := columnSum "+name+" 25");
 const columns=digits.map((v,i)=>v+digits[24-i]);
 for(let i=0;i<25;i++)ck("folded reflection "+which+":"+i,columns[i]===columns[24-i]&&columns[i]>=0&&columns[i]<=18,columns[i]);
 const seed=digits.reduce((v,d,i)=>v+BigInt(d)*10n**BigInt(i),0n);
 ck("literal digits realize named seed "+which,seed.toString()===seedStrings[which],seed.toString());
 const stringDigits=[...seedStrings[which]].reverse().map(Number);
 ck("independent decimal-string digits "+which,JSON.stringify(digits)===JSON.stringify(stringDigits));
 const word=columns.reduce((v,q,i)=>v+BigInt(q)*10n**BigInt(i),0n);
 let horner=0n;for(let i=24;i>=0;i--)horner=10n*horner+BigInt(columns[i]);
 ck("independent Horner word value "+which,word===horner,word.toString());
 const reversed=BigInt([...seedStrings[which]].reverse().join(""));
 ck("word is ordinary next integer "+which,word===seed+reversed,{seed:seed.toString(),reverse:reversed.toString(),word:word.toString()});
 const alternating=columns.reduce((s,v,i)=>s+(i%2?-v:v),0),alternatingResidue=((alternating%11)+11)%11,wordResidue=Number(word%11n),seedResidue=Number(seed%11n);
 ck("independent alternating-sum residue "+which,alternatingResidue===wordResidue,{alternating,alternatingResidue,wordResidue});
 ck("exact public word residue "+which,wordResidue===[2,5][which],wordResidue);
 ck("exact seed nonzero residue "+which,seedResidue===[1,8][which]&&seedResidue!==0,seedResidue);
 ck("odd-width step relation "+which,wordResidue===(2*seedResidue)%11);
 const rowPattern=new RegExp("\\(List.range 25\\).map qX"+which+" = \\[([^\\]]+)\\]");
 const row=w.match(rowPattern);ck("existing complete folded row "+which,!!row&&row[1].split(",").map(Number).every((v,i)=>v===columns[i])&&row[1].split(",").length===25);
 arithmetic.push({name:"qX"+which,digits,columns,seed:seed.toString(),seed_mod11:seedResidue,step_value:word.toString(),step_mod11:wordResidue,alternating_sum:alternating});
}
ck("source and audit remain author's exact bytes",pin(s).git_blob==="d2bc645cc68bf4725230adf77fae9b8b7bb49d0b"&&pin(a).git_blob==="9acd0631d944b7fd17c2bb907adc6d438bc24a0a");
ck("author history is parser-only",input.author_history.error==="Error: header boundary audit0");
findings.push(
"All3 public endpoints and all6 explicit inputs match the complete literal imported audits; no source correction was made.",
"Public qX0/qX1 definitions are in the explicitly opened witness namespace, and that module imports the exact accepted Foundation.",
"The two full25 words were independently reconstructed from all literal digit clauses; no partial-graph or prior model search was rerun.",
"The reconstructed word values are 10541503522978702163951360 and10622503522978702163943260, with residues2 and5 modulo11.",
"The named seed residues are1 and8. Word values were checked by polynomial evaluation, Horner evaluation, decimal reversal, and alternating sums.",
"The accepted universal mod11 theorem is reused at time k+1 for word realizations. Thus k>=5 suffices; the report does not assert this threshold is optimal.",
"The private helper accepts arbitrary d and q with complete finite representation agreement; no chosen digit-pair split is used in the public word exclusion.",
"The separate seed exclusion applies the same accepted theorem at time k>=6, without an off-by-one shift.",
"The exact new proof only transports an accepted modular conclusion through accepted step_eq_word_value and contradictory constant residues; it does not reprove the existing modular theorem.",
"Both complete25 words are excluded at late actual196 times. The result does not exclude the whole group3 family, all midpoint configurations, or arbitrary words sharing a prefix.",
"The witness module is an uncompiled source dependency in this review; public-definition visibility does not imply native admission.",
"The earlier author term-proof parser failure is preserved as tooling history, not a Lean-source failure.",
"Reviewer code and complete raw inputs are saved before two pure cloud executions. No host/native/provider-original/controller/ref/main action is performed."
);
return {schema:"p196-finite-center-residue-independent-review-v1",status:"PASS_SOURCE_API_DATA_ONLY",module:"P196.Direct196Nongrowth.GroupThreeFiniteCenterResidue",checks:checks.length,findings_count:findings.length,check_results:checks,findings,full_endpoints:3,arities,total_explicit_arguments:6,types,arithmetic,inputs:input.pins,source:pin(s),audit:pin(a),history:input.history,native:0,qualification:"Independent source/API and exact-arithmetic review only. Lean compilation, official replay, and imported axiom audit remain pending. The source/audit are unchanged."};
