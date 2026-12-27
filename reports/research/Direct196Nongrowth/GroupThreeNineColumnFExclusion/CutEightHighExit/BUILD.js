
return function buildCutEightHigh(I) {
  const {H,U}=new Function(I.utils+"return {H,U};")();
  const checks=[], ck=(name,passed,evidence=null)=>{checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
  for(const [k,v] of Object.entries(I.dependencies))ck("Exact dependency "+k,H.textPin(v.raw).git_blob===v.pin.git_blob&&H.textPin(v.raw).sha256===v.pin.sha256);
  const helpers=["back_bit","back_step","growing_balance","nongrowing_balance"].map(n=>U.decl(I.dependencies.short.raw,n));
  const list=(q,a)=>"["+a.map((_,i)=>q+" "+i).join(", ")+"]", vals=a=>"["+a.join(", ")+"]";
  function frame(spec) {
    const p=spec.prefix, low=[0];for(const x of p)low.push(Math.floor((x+low.at(-1))/10));
    const l9=spec.lo>=10?1:0,b8=spec.lo>=10?1:0, back=Array(9);back[8]=b8;for(let i=7;i>=0;i--)back[i]=Math.floor((p[i]+back[i+1])/10);
    const grow=back[0],next=[];
    for(let i=0;i<8;i++)next.push(grow?(i===0?p[0]+1-10*low[1]:p[i]+p[i-1]+low[i]+back[i]-10*(low[i+1]+back[i-1])):2*p[i]+low[i]+back[i+1]-10*(low[i+1]+back[i]));
    ck("Frame "+spec.name+" exact first-eight outputs",JSON.stringify(next)===JSON.stringify(spec.next),{prefix:p,next});
    const z=[];
    z.push("private theorem "+spec.name+" (q : Nat → Nat) (L : Nat)",
      "    (ha : Admissible L q) (hRoom : 9 ≤ L)",
      "    (hp : "+list("q",p)+" = "+vals(p)+")",
      "    (h8lo : "+spec.lo+" ≤ q 8) (h8hi : q 8 ≤ "+spec.hi+") :",
      "    carry q L = "+grow+" ∧",
      "    "+list("nextColumns q L",next)+" = "+vals(next)+" ∧",
      "    "+spec.boundary+" := by");
    for(let i=0;i<8;i++)z.push("  have hq"+i+" : q "+i+" = "+p[i]+" := by",
      "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp",
      "    exact he");
    z.push("  have hl0 : carry q 0 = 0 := rfl");
    for(let i=0;i<8;i++)z.push("  have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]+" := by",
      "    change (q "+i+" + carry q "+i+") / 10 = "+low[i+1],
      "    rw [hq"+i+", hl"+i+"]");
    z.push("  have hl9 : carry q 9 = "+l9+" := by",
      "    change (q 8 + carry q 8) / 10 = "+l9,
      "    rw [hl8]", "    omega",
      "  have hb9Bound := back_bit q L 9 ha",
      "  have hb8 : backCarry q L 8 = "+b8+" := by",
      "    have he := back_step q L 8 ha (by omega)","    omega");
    for(let i=7;i>=0;i--)z.push("  have hb"+i+" : backCarry q L "+i+" = "+back[i]+" := by",
      "    simpa only [hq"+i+", hb"+(i+1)+"] using back_step q L "+i+" ha (by omega)");
    z.push("  have hGrow : carry q L = "+grow+" := by",
      "    simpa only [backCarry, Nat.sub_zero] using hb0");
    for(let i=0;i<8;i++){
      z.push("  have hn"+i+" : nextColumns q L "+i+" = "+next[i]+" := by");
      z.push("    have he := "+(grow?(i===0?"next_column_overflow_outer q L (by omega) hGrow":"growing_balance q L "+i+" ha (by omega) (by omega) hGrow"):"nongrowing_balance q L "+i+" ha (by omega) hGrow"),"    omega");
    }
    z.push("  have hBoundary : "+spec.boundary+" := by",
      "    have he := "+(grow?"growing_balance q L 8 ha (by omega) (by omega) hGrow":"nongrowing_balance q L 8 ha (by omega) hGrow"),
      ...(spec.boundary.includes(" ∧ ")?["    constructor <;> omega"]:["    omega"]),
      "  refine ⟨hGrow, ?_, hBoundary⟩",
      "  simp only ["+Array.from({length:8},(_,i)=>"hn"+i).join(", ")+"]");
    return z.join("\n")+"\n";
  }
  const frames=I.frames.map(frame);

  function prefixFacts(p) {
    const low=[0],z=[];for(const x of p)low.push(Math.floor((x+low.at(-1))/10));
    for(let i=0;i<p.length;i++)z.push("  have hq"+i+" : q "+i+" = "+p[i]+" := by",
      "    have he := congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp","    exact he");
    z.push("  have hl0 : carry q 0 = 0 := rfl");
    for(let i=0;i<p.length;i++)z.push("  have hl"+(i+1)+" : carry q "+(i+1)+" = "+low[i+1]+" := by",
      "    change (q "+i+" + carry q "+i+") / 10 = "+low[i+1],"    rw [hq"+i+", hl"+i+"]");
    return z.join("\n")+"\n";
  }
  const uHead="private theorem u_eight_frame (q : Nat → Nat) (L : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 8 ≤ L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7] = [2,15,11,3,14,8,6,9]) :\n"+
    "    carry q L = 0 ∧\n"+
    "    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [5,11,3,8,8,17] ∧\n"+
    "    nextColumns q L 6 = 12 + backCarry q L 8 ∧\n"+
    "    nextColumns q L 7 + 9 * backCarry q L 8 = 18 := by\n";
  const uTail=I.proofs.u_tail;
  const rHead="private theorem r_six_frame (q : Nat → Nat) (L b : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 8 ≤ L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [5,11,3,8,8,17])\n"+
    "    (hb : b ≤ 1) (h6 : q 6 = 12+b) (h7 : q 7+9*b=18) :\n"+
    "    carry q L = 0 ∧\n"+
    "    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5] = [11,2,7,16,17,15] ∧\n"+
    "    (nextColumns q L 6 = 6 ∨ nextColumns q L 6 = 7 ∨\n"+
    "      (nextColumns q L 6 = 8 ∧ nextColumns q L 7 = 0)) := by\n";
  const rTail=I.proofs.r_tail;
  const qHead="private theorem q_small_sixth_bad (q : Nat → Nat) (L : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 8 ≤ L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5] = [11,2,7,16,17,15])\n"+
    "    (hGrow : carry q L=1)\n"+
    "    (hSPrefix : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4]=[2,4,9,14,15])\n"+
    "    (hCase : q 6=6 ∨ q 6=7 ∨ (q 6=8 ∧ q 7=0)) :\n"+
    "    (nextColumns q L 6=12 ∧ carry (nextColumns q L) 6=1) ∨\n"+
    "    nextColumns q L 6=13 ∨ nextColumns q L 7=8 := by\n";
  const qTail=I.proofs.q_tail;
  const uFrame=uHead+prefixFacts([2,15,11,3,14,8,6,9])+uTail;
  const rFrame=rHead+prefixFacts([5,11,3,8,8,17])+rTail;
  const qFrame=qHead+prefixFacts([11,2,7,16,17,15])+qTail;

  const module="P196.Direct196Nongrowth.GroupThreeCutEightHighExit";
  const names=["u_eight_prefix_guard_obstruction","high_eighth_exit_guard_obstruction"];
  const source="import P196.Foundations.LychrelDigitSums\n"+
    "import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture\n\n"+
    "/-! SOURCE_ONLY_UNCOMPILED. Uniform actual carry identities. No finite-word realization or actual196 occurrence is asserted. -/\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
    "set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"+
    "namespace "+module+"\n\n"+helpers.join("\n")+"\n"+frames.join("\n")+"\n"+
    uFrame+"\n"+rFrame+"\n"+qFrame+"\n"+I.proofs.public_u+"\n"+I.proofs.public_f+"\n"+
    names.map(n=>"#print axioms "+n).join("\n")+"\nend "+module+"\n";
  const endpoints=names.map(n=>{const s=U.signature(source,n);return {name:n,fully_qualified_name:module+"."+n,argument_count:s.names.length,arguments:s.names,complete_type:s.source_type};});
  const audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    endpoints.map(e=>"example\n    "+e.complete_type.trim()+" := @"+e.fully_qualified_name+" "+e.arguments.join(" ")+"\n").join("\n")+"\n"+
    names.map(n=>"#print axioms "+module+"."+n).join("\n")+"\n";
  ck("Exactly two public endpoints",JSON.stringify(endpoints.map(e=>e.argument_count))===JSON.stringify([5,6]));
  ck("Generic U theorem has no ninth-coefficient premise",!endpoints[0].arguments.some(x=>/8(lo|hi)|9/.test(x)));
  ck("F upper bound derives from admissibility",I.proofs.public_f.includes("have h8hi : f 8≤18 := hf.2.2.1 8 (by omega)")&&!endpoints[1].arguments.includes("h8hi"));
  for(const e of endpoints)ck("Full explicit imported application "+e.name,audit.includes(" := @"+e.fully_qualified_name+" "+e.arguments.join(" ")+"\n"));
  for(let i=0;i<helpers.length;i++)ck("Literal helper copy "+i,U.decl(source,["back_bit","back_step","growing_balance","nongrowing_balance"][i])===helpers[i]);
  for(const [k,v] of Object.entries(I.proofs))ck("Complete supplied proof fragment "+k,source.includes(v));
  ck("SAME seven-step F identity",I.proofs.public_f.includes("iterPairs f L 7=(L+4,s)"));
  ck("SAME free U reflected bit retained",I.proofs.u_tail.includes("backCarry q L 8")&&I.proofs.public_u.includes("r_six_frame r L (backCarry u L 8)"));
  ck("Q-five public call only",I.proofs.public_u.includes("GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth")&&!source.includes("CurrentSixZeroDepartureThirdPrefix"));
  ck("No assumed tail or selected future input",!endpoints.some(e=>e.arguments.some(a=>/tail|selected|hPal|hRun|hClock/i.test(a))));
  ck("No forbidden proof shortcuts",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source));
  const rows=[];
  for(const b of [0,1])for(const beta of [0,1]){
    const R6=12+b,R7=18-9*b;
    if(R7>=10&&beta!==1)continue;
    const Q6=2*R6-19+beta;
    const row={back_U8:b,back_R7:beta,R6,R7,Q6};
    if(Q6===6){row.S6=12;row.low_S6=1;row.guard_reason="residue2 requires zero incoming carry sum";}
    else if(Q6===7){row.S6=13;row.guard_reason="residue3 is forbidden";}
    else {row.Q7=0;row.S7=8;row.guard_reason="residue3 is forbidden";}
    rows.push(row);
    ck("Analytic local bit branch "+b+"/"+beta,[6,7,8].includes(Q6));
  }
  ck("Exactly three actual-bit branches",rows.length===3);
  for(const spec of I.frames){
    for(let a=spec.lo;a<=spec.hi;a++)for(const bit of [0,1]){
      const low=spec.prefix.reduce((c,x)=>Math.floor((x+c)/10),0);
      const l9=Math.floor((a+low)/10),b8=Math.floor((a+bit)/10);
      ck("Boundary interval "+spec.name+"/"+a+"/"+bit,l9===(spec.lo>=10?1:0)&&b8===(spec.lo>=10?1:0));
    }
  }
  const findings=[
    "The full5 U result needs only its first eight coefficients; no U8 premise or tail completion is assumed.",
    "The reflected bit b=backCarry U L8 is actual and remains free until the exhaustive binary split.",
    "R6=12+b and R7=18-9b give exactly the three Q6 cases 6,7,8 through actual reflected R7.",
    "The Q6=8 arm retains Q7=0 and therefore the distinct S7=8 forbidden coefficient.",
    "The Q6=6 arm retains S6=12 together with actual low carry1; coefficient12 alone is not called forbidden.",
    "All three following nongrowth clocks are supplied by the current public Q-prefix5 theorem.",
    "The F consumer propagates exact A8+10=F8, E8=F8 and D8+3=F8 using scalar intervals.",
    "The F consumer derives F8<=18 from admissibility, preserving the advertised one-sided F8>=13 premise.",
    "All transformations use SAME iterPairs seven and exact widths; no canonical orbit or palindrome premise is added.",
    "The finite boundary checks are diagnostics for the displayed Lean arithmetic, not a substitute for the universal proof.",
    "The existing richR3 stop/port statement is not replaced; application still requires its SAME F row.",
    "F8=10,11,12 remain unresolved by this high-exit leaf; phase6 M8=0/9 is not discarded.",
    "The earlier nine-prefix source and Direct zero8 source stay immutable.",
    "All current source and imported examples remain uncompiled; native179 is the sole execution owner."
  ];
  const metadata={schema:"p196-cut-eight-high-exit-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source_path:"GroupThreeCutEightHighExit.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"],source:H.textPin(source),audit:H.textPin(audit),endpoints};
  const provenance={schema:"p196-cut-eight-high-exit-provenance-v1",dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),copied_helpers:helpers.map((raw,i)=>({name:["back_bit","back_step","growing_balance","nongrowing_balance"][i],pin:H.textPin(raw)})),q_five_packet:I.q_five_packet,q_five_status:I.q_five_status,retained_port_authority:I.port_authority,old_necessary_data:I.old_necessary_data,old_necessary_program_reexecuted:false,source_policy:"No graph, rank, finite-word completion, native, host, provider-original or ref action."};
  return {source,audit,metadata,provenance,report:{schema:"p196-cut-eight-high-exit-author-review-v1",status:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings:findings.length,details:checks,findings_detail:findings,local_bit_rows:rows,source:H.textPin(source),audit:H.textPin(audit),native:false}};
};
