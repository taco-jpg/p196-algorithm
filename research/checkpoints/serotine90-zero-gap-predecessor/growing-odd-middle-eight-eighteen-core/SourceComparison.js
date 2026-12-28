function inspectOddEightEighteen436(I,U) {
  const out=[];
  const check=(name,ok)=>out.push({name,pass:ok===true});
  const B=r=>I.pool[I.roles[r]].body;
  for (const [role,pin] of Object.entries(I.roles)) {
    const w=I.pool[pin],got=U.rawIdentity(U.utf8Encode(w.body,33554432));
    check("whole identity "+role,got.computed_git_blob===pin && got.bytes===w.record.bytes && got.sha256===w.record.sha256);
  }
  const s=B("source"),a=B("audit"),f=B("foundation"),d=B("odd_donor");
  const ep=I.endpoint,mod=I.module;
  check("sole canonical Foundation import",JSON.stringify(s.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
  check("sole selected audit import",JSON.stringify(a.match(/^import .+$/gm))===JSON.stringify(["import "+mod]));
  check("selected namespace and public endpoint",s.includes("namespace "+mod+"\n") && s.includes("end "+mod+"\n") && (s.match(/^theorem /gm)||[]).length===1);
  const start=s.indexOf("theorem "+ep+"\n"),proof=s.indexOf(" := by\n",start),end=s.indexOf("\n#print axioms "+ep,start);
  const header=s.slice(start+("theorem "+ep+"\n").length,proof);
  check("complete literal source and imported full8 type",start>=0 && proof>start && header===I.public_header && a.includes("example\n"+header+" :=\n"));
  check("ordered full8 audit application",a.includes("  "+ep+" q N j hq hN hj hGrow hTarget\n"));
  check("full domain and disjunctive target binders",header.includes("(N j : Nat)") && header.includes("(hN : N=2*j+1)") && header.includes("(hj : 1≤j)") && header.includes("(hTarget : nextColumns q N j=8 ∨ nextColumns q N j=18)") && I.arity===8);
  check("four private declarations",(s.match(/^private theorem /gm)||[]).length===4);
  const pub=s.slice(proof,end);
  check("solver-free public assembly",!(/\b(omega|decide|native_decide)\b/.test(pub)));
  check("no holes or added axioms",!(/\b(sorry|admit|native_decide)\b/.test(s)) && !(/^axiom\s/m.test(s)));
  check("only three isolated omega calls",(s.match(/^  omega$/gm)||[]).length===3);
  check("two six-Nat scalar headers",s.includes("odd_middle_eight_scalar (z x p c0 c1 c2 : Nat)") && s.includes("odd_middle_eighteen_scalar (z x p c0 c1 c2 : Nat)"));
  check("copied parity adapter",s.includes("have hEven : q j%2=0 := hq.2.2.2.2 j hjN hCenter.symm") && d.includes("have hEven : q j%2=0 := hq.2.2.2.2 j hjN hCenter.symm"));
  const h0="    simpa only [hPrevSucc] using\n      (folded_carry_transition q N (j-1) hPrevN hq.2.2.2.1).1";
  const h1="    (folded_carry_transition q N j hjN hq.2.2.2.1).1";
  const h2="    have he := (folded_carry_transition q N (j+1) hNextN hq.2.2.2.1).1\n    change carry q (j+2)=(q (j+1)+carry q (j+1))/10 at he\n    simpa only [hNext] using he";
  check("literal preceding transition",s.includes(h0)&&d.includes(h0));
  check("literal central transition",s.includes(h1)&&d.includes(h1));
  check("literal following transition",s.includes(h2)&&d.includes(h2));
  check("Foundation transition API",f.includes("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧"));
  check("Foundation growing interior API",f.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =\n      q i + q (i - 1) + carry q i + carry q (L - i)"));
  check("Foundation reflected carry definition",f.includes("def backCarry (q : Nat → Nat) (L i : Nat) : Nat := carry q (L - i)"));
  check("same growing-interior operands",s.includes("have hBalance := next_column_overflow_interior q N j\n    hj0 hjN hq.2.2.2.1 hGrow"));
  check("all four public reflected transports",["backCarry q N (j-1)=carry q (j+2)","backCarry q N j=carry q (j+1)","backCarry q N (j+1)=carry q j","backCarry q N (j+2)=carry q (j-1)"].every(x=>header.includes(x)));
  check("previous bit and center parity retained",header.startsWith("    (q : Nat→Nat)") && header.includes("carry q (j-1)≤1 ∧ q j%2=0"));
  check("five eight and two eighteen manual families",I.manual_argument.target8_families.length===5 && I.manual_argument.target18_families.length===2);
  check("special eight phase fixes p0",s.includes("(z=9 ∧ x=18 ∧ p=0 ∧ c0=0 ∧ c1=1 ∧ c2=1)"));
  check("special eighteen phase fixes p1",s.includes("(z=9 ∧ x=8 ∧ p=1 ∧ c0=1 ∧ c1=0 ∧ c2=0)"));
  check("other eighteen phase leaves p free",s.includes("(z=18 ∧ x=18 ∧ c0=1 ∧ c1=1 ∧ c2=1)"));
  const inv=JSON.parse(B("inverse"));
  check("two complete creation directions",inv.pairs.length===2 && inv.pairs[0].before.body==="" && inv.pairs[0].after.body===s && inv.pairs[1].before.body==="" && inv.pairs[1].after.body===a);
  check("creation 2/2/2/3",JSON.stringify(inv.counts)===JSON.stringify({pairs:2,stages:2,positions:2,whole_bodies:3}));
  const first=JSON.parse(B("first_complete"));
  check("first complete selected pair unchanged",first.source.body===s && first.audit.body===a && first.operations.comparison_invocations===0);
  check("public axiom query and imported query",s.includes("#print axioms "+ep) && a.includes("#print axioms "+mod+"."+ep));
  return {kind:"BOUNDED_LITERAL_SOURCE_COMPARISON_NOT_LEAN",observations:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),total:out.length,source:I.roles.source,audit:I.roles.audit};
}
