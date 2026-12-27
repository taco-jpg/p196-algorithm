return function buildLowerGuard(I) {
  const {H,U}=new Function(I.utils+"return {H,U};")();
  const checks=[],ck=(name,passed,evidence=null)=>{checks.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
  for(const [key,v] of Object.entries(I.dependencies))
    ck("Whole dependency "+key,H.textPin(v.raw).git_blob===v.pin.git_blob&&H.textPin(v.raw).sha256===v.pin.sha256);
  const helperNames=["back_bit","back_step","growing_balance","q_lower_eighth_frame"];
  const helpers=helperNames.map(n=>U.decl(I.dependencies.lower.raw,n));
  function prefixFacts(p){
    const low=[0],z=[];for(const x of p)low.push(Math.floor((x+low.at(-1))/10));
    for(let i=0;i<p.length;i++)z.push("  have hq"+i+" : q "+i+"="+p[i]+" := by",
      "    exact congrArg (fun xs : List Nat => xs["+i+"]?.getD 0) hp");
    z.push("  have hl0 : carry q 0=0 := rfl");
    for(let i=0;i<p.length;i++)z.push("  have hl"+(i+1)+" : carry q "+(i+1)+"="+low[i+1]+" := by",
      "    change (q "+i+"+carry q "+i+")/10="+low[i+1],"    rw [hq"+i+",hl"+i+"]");
    return z.join("\n")+"\n";
  }
  const detailHead="private theorem q_lower_eighth_detail (q : Nat → Nat) (L b : Nat)\n"+
    "    (ha : Admissible L q) (hRoom : 9≤L)\n"+
    "    (hp : [q 0,q 1,q 2,q 3,q 4,q 5,q 6]=[11,2,7,16,17,15,4])\n"+
    "    (hb : b≤1) (h7 : q 7=15+b) (hGrow : carry q L=1)\n"+
    "    (hSPrefix : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,\n"+
    "      nextColumns q L 3,nextColumns q L 4]=[2,4,9,14,15])\n"+
    "    (hZero : b=0 → q 8=9) :\n"+
    "    carry (nextColumns q L) 8=1 ∧\n"+
    "    5≤nextColumns q L 8 ∧ nextColumns q L 8≤16 ∧\n"+
    "    nextColumns q L 8+10*((q 8+1)/10+1)=\n"+
    "      q 8+16+b+(q 8+backCarry q L 9)/10 := by\n";
  const detail=detailHead+prefixFacts([11,2,7,16,17,15,4])+I.proofs.q_detail_tail;
  const oldName="lower_eighth_exit_correlated_frame";
  const parent=U.signature(I.dependencies.lower.raw,oldName);
  const module="P196.Direct196Nongrowth.GroupThreeCutEightLowerGuard";
  const name="lower_eighth_guard_restrictions";
  const publicRaw="theorem "+name+parent.binderText+" :\n    ("+parent.returnType.trim()+") ∧\n"+
    "    ("+I.proofs.extra_return.trim()+") := by\n"+I.proofs.public_proof;
  const source="import P196.Foundations.LychrelDigitSums\n"+
    "import P196.Direct196Nongrowth.Double\n"+
    "import P196.Direct196Nongrowth.GroupThreeCutEightLowerFrame\n"+
    "import P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture\n\n"+
    "/-! SOURCE_ONLY_UNCOMPILED. The entire lower-frame endpoint is retained; the actual next guard adds only necessary correlated restrictions. -/\n"+
    "open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "set_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n\n"+
    "namespace "+module+"\n\n"+helpers.join("\n")+"\n"+detail+"\n"+
    I.proofs.scalar_guard+"\n"+publicRaw+"\n#print axioms "+name+"\nend "+module+"\n";
  const sig=U.signature(source,name);
  const guardCall="_root_.Direct196Nongrowth.DoubleLowGuard (s 8)\n"+
    "      (carry s 8+carry s (N+1-1-8))\n"+
    "      (carry (nextColumns s (N+1)) 8+\n"+
    "        carry (nextColumns s (N+1)) (N+1-1-8))";
  const srcSum="(carry s 8+carry s (N+1-1-8))";
  const nextSum="(carry (nextColumns s (N+1)) 8+carry (nextColumns s (N+1)) (N+1-1-8))";
  const expanded="((s 8)%5=0 ∨ ((s 8)%5=1 ∧ 2*"+srcSum+"+"+nextSum+"≤5) ∨\n"+
    "      ((s 8)%5=2 ∧ "+srcSum+"=0 ∧ "+nextSum+"≤1) ∨\n"+
    "      ((s 8)%5=4 ∧ ("+srcSum+"=2 ∨ ("+srcSum+"=1 ∧ 1≤"+nextSum+"))))";
  const auditType=U.one(sig.source_type,guardCall,expanded,"one exact DoubleLowGuard audit expansion");
  const audit="import "+module+"\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n"+
    "example\n    "+auditType.trim()+" := @"+module+"."+name+" "+sig.names.join(" ")+"\n\n"+
    "#print axioms "+module+"."+name+"\n";
  const endpoint={name,fully_qualified_name:module+"."+name,argument_count:sig.names.length,arguments:sig.names,complete_type:sig.source_type,expanded_audit_type:auditType};
  ck("Same seven callers exactly",JSON.stringify(sig.names)===JSON.stringify(parent.names)&&sig.names.length===7);
  ck("Whole parent return literally retained",sig.returnType.includes("("+parent.returnType.trim()+")"));
  ck("New guard only conclusion-side",!sig.binderText.includes("DoubleLowGuard")&&sig.returnType.includes(guardCall));
  ck("Correct actual reflected index",guardCall.includes("(N+1-1-8)")&&!guardCall.includes("backCarry"));
  ck("Accepted root namespace exact",I.dependencies.double.raw.includes("namespace Direct196Nongrowth\n")&&source.includes("_root_.Direct196Nongrowth.DoubleLowGuard"));
  ck("Full guard literal expansion",!auditType.includes("DoubleLowGuard")&&auditType.includes(expanded));
  ck("Complete applied full-seven example",audit.includes(" := @"+module+"."+name+" f L hf hL hp h8lo h8hi\n"));
  ck("Literal Double definition bound",I.dependencies.double.raw.includes("def DoubleLowGuard (a s t : Nat) : Prop :=\n  a % 5 = 0 ∨\n  (a % 5 = 1 ∧ 2 * s + t ≤ 5) ∨\n  (a % 5 = 2 ∧ s = 0 ∧ t ≤ 1) ∨\n  (a % 5 = 4 ∧ (s = 2 ∨ (s = 1 ∧ 1 ≤ t)))"));
  for(let i=0;i<helpers.length;i++)ck("Literal helper "+helperNames[i],U.decl(source,helperNames[i])===helpers[i]);
  for(const [k,raw] of Object.entries(I.proofs))ck("Complete new proof fragment "+k,source.includes(k==="extra_return"?raw.trim():raw));
  ck("SAME fourth/seventh chain retained",parent.returnType.includes("iterPairs f L 4=(N,u)")&&parent.returnType.includes("iterPairs f L 7=(N+1,s)"));
  ck("No whole branch false claim",!sig.source_type.includes("False"));
  ck("No added hidden tail or actual orbit premise",!/\borbit196\b|\bPalindrome\b/.test(sig.binderText));
  ck("No proof shortcuts",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source));
  const rows=[];
  for(let r=9;r<=18;r++)for(const rho of [0,1])for(const gamma of [0,1]){
    const br=Math.floor((r+rho)/10),q=2*r+1+rho-10*(1+br);
    const s=q+16+br+Math.floor((q+gamma)/10)-10*(Math.floor((q+1)/10)+1);
    const allowed=[0,1,4].includes(s%5);
    const row={R8:r,back_R9:rho,back_R8:br,Q8:q,back_Q9:gamma,S8:s,allowed_residue:allowed};
    rows.push(row);
    ck("Actual local scalar balance "+r+"/"+rho+"/"+gamma,q>=0&&q<=18&&s>=5&&s<=16);
    if(allowed)ck("Necessary eighth-guard restrictions "+r+"/"+rho+"/"+gamma,
      [5,6,9,10,11,14,15,16].includes(s)&&r!==12&&
      (r!==9||br===0)&&(r!==10||rho===1)&&(r!==14||(rho===0&&gamma===0))&&
      (r!==16||rho===0)&&(r!==17||rho===1));
  }
  ck("Complete forty local bit diagnostics",rows.length===40);
  const findings=[
    "The entire c7de full7 result is returned literally before the new conclusion-side conditional restriction.",
    "No canonical row, time, palindrome, selected frame or tail assumption is added to the seven callers.",
    "The new guard uses the actual reflected incoming index width-1-8 at S widthN+1.",
    "S low carry8=1 is derived from the exact Q prefix and S6/S7, not assumed.",
    "The scalar source retains actual backR9/backQ9 and the exact quotients determining S8.",
    "The accepted DoubleLowGuard definition removes residues2 and3 when the source incoming carry sum is positive.",
    "R8=12 is excluded only under the conclusion-side actual guard.",
    "R8=9 forces the complete existing F8=10 and zero-bit boundary, rather than deleting that valid boundary.",
    "R8=10/14/16/17 retain the specified correlated actual reflected bits.",
    "R8=11/13/15/18 are not excluded by this necessary local guard projection.",
    "All three nongrowth clocks and the prior upper D-back8 obstruction remain in the unchanged parent.",
    "The full imported example expands the DoubleLowGuard definition literally and applies all seven arguments.",
    "The forty local bit diagnostics do not assert integer realization, full guard sufficiency or actual196 reachability.",
    "The old high/lower packets and the full37 M8=0/9 alternatives remain unchanged.",
    "Source remains uncompiled; independent review and native179 execution are separate."
  ];
  const metadata={schema:"p196-cut-eight-lower-guard-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module,source_path:"GroupThreeCutEightLowerGuard.lean.txt",audit_path:"ImportedAudit.lean.txt",imports:["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.Double","P196.Direct196Nongrowth.GroupThreeCutEightLowerFrame","P196.Direct196Nongrowth.GroupThreeEightPrefixBackZeroFuture"],source:H.textPin(source),audit:H.textPin(audit),endpoints:[endpoint]};
  const provenance={schema:"p196-cut-eight-lower-guard-provenance-v1",dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),parent_packet:I.parent_packet,parent_signature:H.textPin(parent.source_type),parent_return:H.textPin(parent.returnType),helper_copies:helpers.map((raw,i)=>({name:helperNames[i],pin:H.textPin(raw)})),guard_audit_expansion:{old:guardCall,new:expanded,definition:U.decl(I.dependencies.double.raw,"DoubleLowGuard")},dependency_status:I.dependency_status};
  return {source,audit,metadata,provenance,report:{schema:"p196-cut-eight-lower-guard-author-review-v1",status:"PASS_SOURCE_DATA_ONLY",checks:checks.length,findings:findings.length,details:checks,findings_detail:findings,local_scalar_rows:rows,source:H.textPin(source),audit:H.textPin(audit),native:false}};
};
