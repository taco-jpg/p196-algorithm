/* Exact mathematical/data and Lean source-interface review only; no Lean/native/proof-gate invocation. */
function reviewIncomingRelaxedWitnessSource(I,U) {
  const checks=[];
  const require=(v,m)=>{if(!v)throw Error(m);checks.push(m);};
  const same=(a,b,m)=>require(U.equalLosslessValues(a,b),m);
  const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
  const auth=(w,g,label)=>{
    require(w&&typeof w.body==="string","Complete original "+label);
    require(pin(w.record).computed_git_blob===g,"Selected exact Git identity "+label);
    U.assertIdentity(U.rawIdentity(U.utf8Encode(w.body,33554432)),pin(w.record),label);
    checks.push("Complete raw identity "+label);
    return w.body;
  };
  require(I.schema==="p196-relaxed-nine-prefix-one-incoming-independent-source-input-v1","Exact independent input schema");
  const source=auth(I.source,"0432472794dde11f3fff61182f8777806be25481","new incoming source");
  const audit=auth(I.audit,"b261ffe4998bdbfae2a70c7d2e07e88b58334e5e","full imported audit");
  const foundation=auth(I.foundation,"8a865176625283648a8a20dd2411ed77670eb0a2","literal Foundation source");
  const expectedP=[2,11,7,12,10,11,17,15,9,9,15,17,11,10,12,7,11,2];
  const expectedD=[1,9,7,9,9,9,9,9,9,0,6,8,2,1,3,0,2,1];
  const expectedQ=[5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5];
  const parsed=Object.fromEntries([...source.matchAll(/def (incomingWord|incomingDigitsWord) : List Nat :=\s*\[([0-9,\s]+)\]/g)].map(m=>[m[1],m[2].split(",").map(x=>Number(x.trim()))]));
  same(parsed.incomingWord,expectedP,"Literal complete p word");
  same(parsed.incomingDigitsWord,expectedD,"Literal eighteen least-significant-first digits");
  const width=18,p=parsed.incomingWord,d=parsed.incomingDigitsWord;
  require(p.length===width&&d.length===width,"Both exact word widths18");
  require(p[0]>0,"Admissible nonzero first folded column");
  require(d[width-1]>0,"Canonical input nonzero leading digit");
  const carry=[0],output=[],rows=[];
  for(let i=0;i<width;i++){
    require(Number.isSafeInteger(d[i])&&d[i]>=0&&d[i]<=9,"Canonical bounded input digit"+i);
    require(Number.isSafeInteger(p[i])&&p[i]>=0&&p[i]<=18,"Admissible bounded column"+i);
    require(p[i]===p[width-1-i],"Admissible reflection symmetry"+i);
    require(i!==width-1-i||p[i]%2===0,"Admissible fixed-centre parity implication"+i);
    require(d[i]+d[width-1-i]===p[i],"Exact input columnSum"+i);
    const total=BigInt(p[i])+BigInt(carry[i]);
    output[i]=Number(total%10n);carry[i+1]=Number(total/10n);
    require(output[i]>=0&&output[i]<=9,"Bounded output digit"+i);
    require(carry[i+1]===0||carry[i+1]===1,"Binary carry"+(i+1));
    require(p[i]+carry[i]===output[i]+10*carry[i+1],"Exact per-column decimal division"+i);
    rows.push({index:i,digit:d[i],reflected_digit:d[width-1-i],column_sum:p[i],incoming_carry:carry[i],output_digit:output[i],outgoing_carry:carry[i+1]});
  }
  require(carry[18]===0,"Incoming edge final carry0: nongrowing");
  require(output[17]>0,"Canonical output nonzero leading digit");
  const nextWidth=carry[18]===0?18:19;
  require(nextWidth===18,"Literal nextWidth is18");
  const q=output.map((x,i)=>x+output[17-i]);
  same(q,expectedQ,"Every nextColumns entry equals the supplied old predecessor word");
  for(let i=0;i<18;i++){rows[i].next_column=q[i];require(q[i]===expectedQ[i],"Full nextColumns component"+i);}
  const value=xs=>xs.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
  const n=value(d);
  require(n===120312860999999791n,"Exact input positional value");
  require(n>0n&&10n**17n<=n&&n<10n**18n,"Positive canonical18-digit input");
  let rest=n,reverse=0n,steps=0;
  while(rest>0n){reverse=10n*reverse+rest%10n;rest/=10n;steps++;require(steps<=18,"Bounded decimal reversal step"+steps);}
  require(steps===18&&reverse===197999999068213021n,"Exact executable decimal reverse");
  require(value([...d].reverse())===reverse,"Positional reflection equals numeric reverse");
  const successor=n+reverse;
  require(successor===318312860068212812n,"Exact new reverse-add edge");
  require(value(output)===successor,"Canonical output has the exact step value");
  require(10n**17n<=successor&&successor<10n**18n,"New edge preserves decimal width18");
  const module="P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness";
  same([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"],"Only Foundation is imported");
  same([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[module],"Audit imports only the new module");
  require(source.includes("namespace "+module)&&source.trimEnd().endsWith("end "+module),"Exact closed module namespace");
  require(audit.includes("open "+module+"\n"),"Short audit calls resolve through the exact opened namespace");
  require(source.includes("SOURCE_ONLY_UNCOMPILED."),"Uncompiled source qualification retained");
  require(source.includes("def incoming (i : Nat) : Nat := incomingWord[i]!"),"Nat-indexed folded word wrapper is literal");
  require(source.includes("def incomingDigits (i : Nat) : Nat := incomingDigitsWord[i]!"),"Nat-indexed digit wrapper is literal");
  const fullTypes=[
    "Admissible 18 incoming ∧ carry incoming 18 = 0 ∧ nextWidth incoming 18 = 18 ∧ (List.range 18).map (nextColumns incoming 18) = [5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5]",
    "0 < (120312860999999791 : Nat) ∧ Canonical 120312860999999791 incomingDigits 18 ∧ (∀ i, i < 18 → columnSum incomingDigits 18 i = incoming i) ∧ Lychrel196.step 120312860999999791 = 318312860068212812 ∧ Canonical (Lychrel196.step 120312860999999791) (output incoming) 18"
  ];
  const names=["admissible18_incoming_to_ninth_one_predecessor","numeric_incoming_to_ninth_one_predecessor"];
  const canonical=s=>s.replace(/\s+/g," ").trim();
  const publics=[...source.matchAll(/theorem (\w+)\s*:\s*([\s\S]*?) := by\n/g)].map(m=>({name:m[1],type:m[2]}));
  const examples=[...audit.matchAll(/example\s*:\s*([\s\S]*?) :=\s*\n\s*(\w+)\s*\n/g)].map(m=>({type:m[1],call:m[2]}));
  require(publics.length===2&&examples.length===2,"Exactly two complete zero-argument publics and audits");
  same(publics.map(x=>x.name),names,"Exact public endpoint names");
  for(let i=0;i<2;i++){
    same(canonical(publics[i].type),fullTypes[i],"Literal complete theorem type"+i);
    same(canonical(examples[i].type),fullTypes[i],"Complete audit type without omitted conjuncts"+i);
    same(examples[i].call,names[i],"Exact zero-argument audit caller"+i);
  }
  same([...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names,"Source queries both exact publics");
  same([...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names.map(n=>module+"."+n),"Audit queries both fully qualified publics");
  const commentsRemoved=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  require(!/\b(sorry|admit|axiom|native_decide|implemented_by|unsafe|partial)\b/.test(commentsRemoved),"No unproved axiom, admission or native oracle in the new source");
  require(!/\b(orbit|IsLychrel|Decimal196Conjecture|OriginalFirstPalindrome)\b/.test(commentsRemoved),"No actual196/global or first-hit proposition in the new proof");
  require(!/import .*RelaxedNinePrefixOneWitness/.test(source),"Old relaxed-witness theorem is not a compiled dependency");
  require(source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false"),"Strict ordinary Lean elaboration options");
  require(source.includes("set_option maxRecDepth 100000")&&source.includes("set_option maxHeartbeats 4000000"),"Finite declared source elaboration limits");
  const foundationFragments=[
    "def reverse10 (n : Nat) : Nat := reverseFuel n n 0",
    "def step (n : Nat) : Nat := n + reverse10 n",
    "def value (d : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L",
    "def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    "def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i",
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
    "def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n",
    "def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i",
    "def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1",
    "def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"
  ];
  for(let i=0;i<foundationFragments.length;i++)require(foundation.includes(foundationFragments[i]),"Literal Foundation definition bridge"+i);
  const proofBridges=[
    "have hBound : ∀ i : Fin 18, incoming i.val ≤ 18 := by decide",
    "have hSymm : ∀ i : Fin 18,\n      incoming i.val = incoming (18 - 1 - i.val) := by decide",
    "have hCentre : ∀ i : Fin 18,\n      i.val = 18 - 1 - i.val → incoming i.val % 2 = 0 := by decide",
    "refine ⟨by decide, by decide, ?_, ?_, ?_⟩",
    "exact hBound ⟨i, hi⟩",
    "exact hSymm ⟨i, hi⟩",
    "exact hCentre ⟨i, hi⟩ hFixed",
    "exact ⟨hAdmissible, by decide, by decide, by decide⟩",
    "have hDigits : ∀ i : Fin 18, incomingDigits i.val ≤ 9 := by decide",
    "have hColumns : ∀ i : Fin 18,\n      columnSum incomingDigits 18 i.val = incoming i.val := by decide",
    "have hOutput : ∀ i : Fin 18, output incoming i.val ≤ 9 := by decide",
    "refine ⟨by decide, ?_, by decide, by decide⟩",
    "exact hDigits ⟨i, hi⟩",
    "exact hColumns ⟨i, hi⟩",
    "exact hOutput ⟨i, hi⟩",
    "have hStep : Lychrel196.step 120312860999999791 = 318312860068212812 := by\n    decide",
    "refine ⟨by decide, hInputCanonical, ?_, hStep, ?_⟩",
    "· rw [hStep]"
  ];
  for(let i=0;i<proofBridges.length;i++)require(source.includes(proofBridges[i]),"Exact finite-to-Nat proof bridge"+i);
  const arithmetic=JSON.parse(auth(I.arithmetic,"dc394594076d93bd66600621964db3a50650f1dc","independent arithmetic record"));
  same(arithmetic.carry_trace,carry,"Saved complete carry trace");
  same(arithmetic.output_digits,output,"Saved complete output digits");
  same(arithmetic.next_columns,q,"Saved complete next word");
  same(arithmetic.rows,rows,"Saved all eighteen column rows");
  same([arithmetic.n,arithmetic.reverse,arithmetic.successor,arithmetic.output_value],[n.toString(),reverse.toString(),successor.toString(),value(output).toString()],"Saved exact decimal integer lexemes");
  require(I.disclosure.previous_relaxed_witness_author===true&&I.disclosure.new_incoming_source_author===false,"Previous-witness authorship and new-source independence disclosed");
  for(const v of Object.values(I.operations))require(v===0,"No old proof/native/current-scope operation");
  return {
    schema:"p196-relaxed-nine-prefix-one-incoming-independent-source-checks-v1",
    status:"PASS_EXACT_NEW_INCOMING_EDGE_FULL_TYPES_SOURCE_ONLY",
    source:pin(I.source.record),audit:pin(I.audit.record),foundation:pin(I.foundation.record),
    theorem_endpoints:names.map(n=>module+"."+n),full_types:fullTypes,explicit_argument_arities:[0,0],
    arithmetic:{input:n.toString(),reverse:reverse.toString(),successor:successor.toString(),width_before:18,width_after:18,final_carry:0,incoming_word:p,input_digits:d,output_digits:output,next_columns:q,carry_trace:carry,all_columns:rows},
    claim:"Exactly the additional positive eighteen-digit nongrowing incoming edge and its full folded-column image.",
    previous_witness_successor_reproved:false,actual196_membership_claimed:false,high_history_M6_eq3_applicability_claimed:false,global_first_palindrome_claimed:false,
    lean_compilation:null,kernel_replay:null,imported_audit_execution:null,source_observed_axioms:null,audit_observed_axioms:null,
    native_invocations:0,old_proof_gate_invocations:0,current_scope_changes:0,provider_original_requests:0,ref_mutations:0,
    check_count:checks.length,checks
  };
}
