return function buildCutEightLower(I) {
  const {H,U}=new Function(I.utils+"return {H,U};")();
  const checks=[],ck=(name,passed,evidence=null)=>{
    checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);
  };
  for(const [k,v] of Object.entries(I.dependencies))
    ck("Whole dependency "+k,H.textPin(v.raw).git_blob===v.pin.git_blob&&H.textPin(v.raw).sha256===v.pin.sha256);
  const helperNames=["back_bit","back_step","growing_balance","nongrowing_balance"];
  const helpers=helperNames.map(n=>U.decl(I.dependencies.high.raw,n));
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
  const dHead="private theorem d_lower_eighth_frame (q : Nat → Nat) (L : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 9≤L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]=[1,7,15,11,6,14,2,9])\n"+
    "    (h8lo : 7≤q 8) (h8hi : q 8≤9) :\n"+
    "    carry q L=0 ∧\n"+
    "    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5]=[2,15,11,3,14,8] ∧\n"+
    "    nextColumns q L 6=5+backCarry q L 8 ∧\n"+
    "    nextColumns q L 7+9*backCarry q L 8=18 ∧\n"+
    "    nextColumns q L 8+10*backCarry q L 8=2*q 8+backCarry q L 9 ∧\n"+
    "    (backCarry q L 8=1 → q 8=9 ∧ backCarry q L 9=1) ∧\n"+
    "    (backCarry q L 8=0 → q 8=9 → backCarry q L 9=0) := by\n";
  const rHead="private theorem r_lower_eighth_frame (q : Nat → Nat) (L : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 9≤L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]=[5,11,3,8,8,17,11,17])\n"+
    "    (h8lo : 9≤q 8) (h8hi : q 8≤18) :\n"+
    "    carry q L=0 ∧\n"+
    "    [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,\n"+
    "      nextColumns q L 6]=[11,2,7,16,17,15,4] ∧\n"+
    "    nextColumns q L 7=15+backCarry q L 8 ∧\n"+
    "    nextColumns q L 8+10*(1+backCarry q L 8)=2*q 8+1+backCarry q L 9 ∧\n"+
    "    (backCarry q L 8=0 → q 8=9 ∧ backCarry q L 9=0) := by\n";
  const qHead="private theorem q_lower_eighth_frame (q : Nat → Nat) (L b : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 8≤L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,4])\n"+
    "    (hb : b≤1) (h7 : q 7=15+b) (hGrow : carry q L=1) :\n"+
    "    nextColumns q L 6=10 ∧ nextColumns q L 7=10+b := by\n";
  const dFrame=dHead+prefixFacts([1,7,15,11,6,14,2,9])+I.proofs.d_tail;
  const rFrame=rHead+prefixFacts([5,11,3,8,8,17,11,17])+I.proofs.r_tail;
  const qFrame=qHead+prefixFacts([11,2,7,16,17,15,4])+I.proofs.q_tail;
  const module="P196.Direct196Nongrowth.GroupThreeCutEightLowerFrame";
  const name="lower_eighth_exit_correlated_frame";
  const publicRaw=I.proofs.public_header+I.proofs.public_base+I.proofs.public_low+I.proofs.public_high;
  const source="import P196.Foundations.LychrelDigitSums\n"+
    "import P196.Direct196Nongrowth.GroupThreeCutEightHighExit\n"+
    "import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture\n\n"+
    "/-! SOURCE_ONLY_UNCOMPILED. Necessary correlated lower-cut frame; no realizability or whole-branch exclusion is asserted. -/\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"+
    "namespace "+module+"\n\n"+helpers.join("\n")+"\n"+frames.join("\n")+"\n"+
    dFrame+"\n"+rFrame+"\n"+qFrame+"\n"+publicRaw+"\n"+
    "#print axioms "+name+"\nend "+module+"\n";
  const sig=U.signature(source,name);
  const endpoint={name,fully_qualified_name:module+"."+name,argument_count:sig.names.length,arguments:sig.names,complete_type:sig.source_type};
  const audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    "example\n    "+endpoint.complete_type.trim()+" := @"+endpoint.fully_qualified_name+" "+endpoint.arguments.join(" ")+"\n\n"+
    "#print axioms "+endpoint.fully_qualified_name+"\n";
  ck("One full-seven public interface",sig.names.length===7,endpoint.arguments);
  ck("Exact complete imported application",audit.includes(" := @"+endpoint.fully_qualified_name+" f L hf hL hp h8lo h8hi\n"));
  ck("No new actual-history premise",JSON.stringify(sig.names)===JSON.stringify(["f","L","hf","hL","hp","h8lo","h8hi"]));
  ck("Both lower exit bounds retained",sig.source_type.includes("10≤f 8")&&sig.source_type.includes("f 8≤12"));
  ck("Two SAME iterPairs identities",sig.returnType.includes("iterPairs f L 4=(N,u)")&&sig.returnType.includes("iterPairs f L 7=(N+1,s)"));
  ck("All seven actual widths and clocks",sig.returnType.includes("[1,1,1,0,0,0,1]")&&sig.returnType.includes("Admissible N u ∧ Admissible N r ∧ Admissible N q ∧ Admissible (N+1) s"));
  ck("All three future nongrowth clocks",sig.returnType.includes("carry (nextColumns (nextColumns s (N+1)) (N+1)) (N+1)=0"));
  ck("Bad branch retains actual D back8 and exact twelve boundary",sig.returnType.includes("backCarry d N 8=1 ∧ f 8=12 ∧ d 8=9 ∧ backCarry d N 9=1"));
  ck("Guard obstruction retains carry for coefficient twelve",sig.returnType.includes("(s 6=12 ∧ carry s 6=1) ∨ s 6=13 ∨ s 7=8"));
  ck("Low branch retains actual D back8 and twelve/ninth constraint",sig.returnType.includes("backCarry d N 8=0 ∧ (f 8=12 → backCarry d N 9=0)"));
  ck("Residual U/R/Q prefixes complete",sig.returnType.includes("[2,15,11,3,14,8,5,18]")&&sig.returnType.includes("[5,11,3,8,8,17,11,17]")&&sig.returnType.includes("[11,2,7,16,17,15,4]"));
  ck("Boundary equations retain actual free bits",sig.returnType.includes("u 8=2*d 8+backCarry d N 9")&&sig.returnType.includes("r 8+19=2*u 8+backCarry u N 9")&&sig.returnType.includes("q 8+10*(1+backCarry r N 8)=2*r 8+1+backCarry r N 9"));
  ck("Residual S6/S7 not called excluded",sig.returnType.includes("s 6=10 ∧ s 7=10+backCarry r N 8")&&!sig.returnType.includes("False"));
  ck("R zero-boundary full correlation exposed",sig.returnType.includes("f 8=10 ∧ backCarry d N 9=0 ∧ backCarry u N 9=0")&&sig.returnType.includes("backCarry r N 9=0 ∧ r 8=9 ∧ q 8=9"));
  for(let i=0;i<helpers.length;i++)ck("Literal balance helper "+helperNames[i],U.decl(source,helperNames[i])===helpers[i]);
  for(const [key,raw] of Object.entries(I.proofs))ck("Whole saved proof fragment "+key,source.includes(raw));
  ck("Current high U full-five application",publicRaw.includes("GroupThreeCutEightHighExit.u_eight_prefix_guard_obstruction\n        u N hAdmU (by omega) hUHighPrefix"));
  ck("Current Q-five application",publicRaw.includes("GroupThreeEightPrefixBackZeroFuture.q_five_prefix_three_nongrowth\n        q N hAdmQ (by omega) hQFive"));
  ck("No unproved source shortcuts",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source));
  ck("No actual196 or false endpoint claim",!/\borbit196\b|\bPalindrome\b/.test(sig.source_type));
  const frameDiagnostics=[];
  for(const spec of I.frames){
    for(let x=spec.lo;x<=spec.hi;x++)for(const bit of [0,1]){
      const low=spec.prefix.reduce((c,a)=>Math.floor((a+c)/10),0);
      const row={frame:spec.name,x,back9:bit,low9:Math.floor((x+low)/10),back8:Math.floor((x+bit)/10)};
      frameDiagnostics.push(row);
      ck("Complete interval boundary "+spec.name+"/"+x+"/"+bit,row.low9===(spec.lo>=10?1:0)&&row.back8===(spec.lo>=10?1:0));
    }
  }
  const dRows=[];
  for(let x=7;x<=9;x++)for(const delta of [0,1]){
    const b=Math.floor((x+delta)/10),u6=5+b,u7=18-9*b,u8=2*x+delta-10*b;
    const row={D8:x,back_D9:delta,back_D8:b,U6:u6,U7:u7,U8:u8};
    dRows.push(row);
    ck("D free-boundary row "+x+"/"+delta,b===0?(u6===5&&u7===18&&u8>=14&&u8<=18):(x===9&&delta===1&&u6===6&&u7===9&&u8===9));
  }
  const rRows=[];
  for(let x=9;x<=18;x++)for(const rho of [0,1]){
    const b=Math.floor((x+rho)/10),q7=15+b,q8=2*x+1+rho-10*(1+b);
    rRows.push({R8:x,back_R9:rho,back_R8:b,Q7:q7,Q8:q8});
    ck("R free-boundary row "+x+"/"+rho,q8>=0&&q8<=18&&(b!==0||(x===9&&rho===0&&q8===9)));
  }
  const correlated=[];
  for(let z=10;z<=12;z++)for(const delta of [0,1]){
    const d8=z-3;if(Math.floor((d8+delta)/10)!==0)continue;
    for(const epsilon of [0,1])for(const rho of [0,1]){
      const u8=2*d8+delta,r8=2*u8+epsilon-19,b=Math.floor((r8+rho)/10),q8=2*r8+1+rho-10*(1+b);
      const row={F8:z,D8:d8,back_D9:delta,U8:u8,back_U9:epsilon,R8:r8,back_R9:rho,back_R8:b,Q7:15+b,Q8:q8,S6:10,S7:10+b};
      correlated.push(row);
      ck("Correlated lower local balance "+z+"/"+delta+"/"+epsilon+"/"+rho,
        u8>=14&&u8<=18&&r8>=9&&r8<=18&&q8>=0&&q8<=18&&
        (z!==12||delta===0)&&(b!==0||(z===10&&delta===0&&epsilon===0&&rho===0&&r8===9&&q8===9)));
    }
  }
  ck("Twenty local diagnostic rows only",correlated.length===20,{by_F8:[10,11,12].map(z=>({F8:z,count:correlated.filter(r=>r.F8===z).length}))});
  const findings=[
    "The endpoint consumes only the same admissible F word, fixed first eight coefficients and the explicit bounds 10<=F8<=12.",
    "Its fourth and seventh iterPairs identities bind U and S to that exact F, with the full 1110001 growth clock.",
    "A8+10=F8, E8=F8 and D8+3=F8 are proved by unchanged column identities with new exact scalar intervals.",
    "D8 lies in7..9, so its lower ninth carry is zero; the boundary equation uses 10*backD8, not the high-case coefficient20.",
    "If actual backD8=1, the reflected recurrence forces F8=12,D8=9,backD9=1.",
    "That upper-bit case invokes the frozen full5 U-prefix obstruction, including the S6=12/lowcarry1 distinction.",
    "If actual backD8=0, the complete U/R/Q prefixes and every remaining actual reflected bit are exposed.",
    "The F8=12 lower-bit arm internally forces backD9=0; no tail bit is guessed.",
    "The residual S values are S6=10 and S7=10+backR8; they are not labeled forbidden.",
    "If backR8=0, all three delayed bits are forced zero and the exact F8=10,R8=Q8=9 boundary is retained.",
    "All three following nongrowth clocks use the current public Q-prefix5 supplier.",
    "The twenty finite rows are diagnostics of the displayed local identities, not canonical realizations or a complete-word search.",
    "Neither phase6 M8=0 nor M8=9 is removed; the actual full37 sixth-family join remains a later application.",
    "The high5640 packet, nine-prefix source, old full37 source and all prior failure/audit history remain immutable.",
    "No graph, finite-history generator, old census, provider original, host, native or ref action is used.",
    "Current source and full imported example are uncompiled and require independent review and native179 execution."
  ];
  const metadata={schema:"p196-cut-eight-lower-frame-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source_path:"GroupThreeCutEightLowerFrame.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.GroupThreeCutEightHighExit","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"],source:H.textPin(source),audit:H.textPin(audit),endpoints:[endpoint]};
  const provenance={schema:"p196-cut-eight-lower-frame-provenance-v1",dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),copied_helpers:helpers.map((raw,i)=>({name:helperNames[i],pin:H.textPin(raw)})),reused_frame_generator:I.generator_provenance,high_packet:I.high_packet,q_five_packet:I.q_five_packet,dependency_status:I.dependency_status,retained_port_authority:I.port_authority,diagnostics_scope:"Only the new finite local scalar intervals and actual-bit identities are checked. No complete word or old graph producer is executed."};
  return {source,audit,metadata,provenance,report:{schema:"p196-cut-eight-lower-frame-author-review-v1",status:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings:findings.length,details:checks,findings_detail:findings,frame_diagnostics:frameDiagnostics,d_boundary_rows:dRows,r_boundary_rows:rRows,local_correlated_rows:correlated,source:H.textPin(source),audit:H.textPin(audit),native:false}};
};
