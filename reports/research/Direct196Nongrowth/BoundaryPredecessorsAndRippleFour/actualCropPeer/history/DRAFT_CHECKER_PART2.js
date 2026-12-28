
  const proofBodies={
    core:B.core_source.slice(sig.core_source.end,B.core_source.indexOf("\n#print axioms",sig.core_source.end)),
    safety:B.actual_safety_source.slice(sig.actual_safety_source.end,B.actual_safety_source.indexOf("\n#print axioms "+N.safety,sig.actual_safety_source.end)),
    ng:B.actual_ng_source.slice(sig.actual_ng_source.end,B.actual_ng_source.indexOf("\n#print axioms "+N.ng,sig.actual_ng_source.end))
  };
  function parseArgs(s,start,count){
    let p=start;const out=[];
    for(let k=0;k<count;k++){
      while(/\s/.test(s[p]||"")&&p<s.length)p++;
      const begin=p;
      if("([{⟨".includes(s[p]||"\0")){
        const stack=[s[p++]];
        while(stack.length&&p<s.length){const c=s[p++];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==close[c])throw Error("Argument delimiter mismatch");}
        if(stack.length)throw Error("Argument group unclosed");
      }else{
        const m=/^[A-Za-z_][A-Za-z_0-9'.]*|^[0-9]+/.exec(s.slice(p));
        if(!m)return null;p+=m[0].length;
      }
      out.push({text:s.slice(begin,p),start:begin,end:p});
    }
    return {args:out,end:p};
  }
  const quoteRE=s=>s.replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
  function candidates(body,specs){
    const all=[];
    for(const spec of specs){
      const re=new RegExp("(?<![A-Za-z_0-9'.])"+quoteRE(spec.name)+"(?![A-Za-z_0-9'.])","g");
      for(const m of body.matchAll(re)){
        const before=body.slice(Math.max(0,m.index-20),m.index);
        if(/\b(?:have|let|at)\s*$/.test(before))continue;
        const got=parseArgs(body,m.index+m[0].length,spec.arity);
        if(got)all.push({name:spec.name,start:m.index,nameEnd:m.index+m[0].length,...got});
      }
    }
    return all.filter(c=>!all.some(d=>d!==c&&d.start<c.start&&d.args.some(a=>a.start===c.start&&a.end===c.nameEnd)));
  }
  let sourceCalls=0,sourceOperands=0;
  const applicationEvidence=[];
  for(const [scope,specs]of Object.entries(I.callLedgers)){
    const actual=candidates(proofBodies[scope],specs);
    for(const sp of specs){
      const got=actual.filter(x=>x.name===sp.name).sort((a,b)=>a.start-b.start);
      checks("calls."+scope+"."+sp.name+".count",got.length===sp.applications.length,{expected:sp.applications.length,actual:got.length});
      for(let k=0;k<sp.applications.length;k++){
        const expected=parseArgs(sp.applications[k],0,sp.arity);
        checks("calls."+scope+"."+sp.name+"."+k+".complete",!!expected&&expected.end===sp.applications[k].length,sp.applications[k]);
        for(let a=0;a<sp.arity;a++)checks("operand."+scope+"."+sp.name+"."+k+"."+a,norm(got[k].args[a].text)===norm(expected.args[a].text),{actual:got[k].args[a].text,expected:expected.args[a].text});
        sourceCalls++;sourceOperands+=sp.arity;
        applicationEvidence.push({scope,name:sp.name,arity:sp.arity,args:got[k].args.map(x=>x.text)});
      }
    }
  }
  checks("calls.total",sourceCalls===77&&sourceOperands===318,{sourceCalls,sourceOperands});
  checks("audits.total",auditOperands===37,auditOperands);
  const foundationTypes={
    admissible_next:"(q : Nat → Nat) (L : Nat) (ha : Admissible L q) : Admissible (nextWidth q L) (nextColumns q L)",
    canonical_admissible:"(n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) : Admissible L (columnSum d L)",
    carry_congr_upto:"(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, i ≤ L → carry q i = carry r i",
    extended_congr_upto:"(q r : Nat → Nat) (L : Nat) (h : ∀ i, i < L → q i = r i) : ∀ i, extended q L i = extended r L i",
    carry_bounded:"(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1",
    output_bounded:"(q : Nat → Nat) (i : Nat) : output q i ≤ 9",
    back_column_equation:"(q : Nat → Nat) (L i : Nat) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hi : i < L) : backOutput q L i + 10 * backCarry q L i = q i + backCarry q L (i + 1)",
    folded_emission_no_overflow:"(q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
    next_column_overflow_interior:"(q : Nat → Nat) (L i : Nat) (hi0 : 0 < i) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 1) : nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) = q i + q (i - 1) + carry q i + carry q (L - i)"
  };
  for(const [name,type]of Object.entries(foundationTypes))checks("foundation.full_type."+name,norm(U.signature(B.foundation,name).source_type)===norm(type),type);
  const localArities={hBit:3,hNineBack:5,hSmallBack:5,hLargeBack:5,hEmit:5,hGrowing:3,hGuardContradiction:2};
  for(const[name,n]of Object.entries(localArities)){
    const m=new RegExp("\\bhave "+name+"\\b").exec(proofBodies.core);
    const fake=proofBodies.core.slice(m.index).replace(/^have /,"theorem ");
    checks("local.arity."+name,U.signature(fake,name).names.length===n,n);
  }
  const outSig=U.signature(B.output_adapter,"corrected_residual_output_transport");
  checks("output.current_full7",outSig.names.join(" ")==="p u N r hu hResidual hPorts",outSig.source_type);
  const outDecl=U.decl(B.output_adapter,"corrected_residual_output_transport");
  const outReturn=outDecl.slice(outSig.colon-outSig.start+1,outDecl.indexOf(":= by"));
  checks("output.actual_inlet",norm(outReturn).includes("Admissible (M + 1) v ∧")&&norm(outSig.binderText).includes("hPorts : carry u r = 1 ∧ backCarry u (N + 1) r = 0 ∧ u r ≤ 8"),outReturn);
  function defBody(src,name){const d=U.decl(src,name,"def");const p=d.indexOf(":=");return d.slice(p+2).replace(/\/--[\s\S]*$/,"").trim();}
  for(const[name,expected]of Object.entries(I.definitions)){
    const src=["V","R","Q","E"].includes(name)?B.interruption:name==="EvenResidual"?B.minimal_core:name==="IncomingSmallReturn"?B.incoming_small:B.output_core;
    checks("definition.literal."+name,src.includes(expected),H.textPin(expected));
  }
  const cropResult="let M := N - 2 * r\n  let v := nextColumns (P196.Direct196Nongrowth.UniformEvenResidual.Crop a r) M\n  Admissible (M + 1) v ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected u v r (M + 1) ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.OutputTransport u v (N + 1) r (M + 1) ∧\n    carry v (M + 1) = 0 ∧\n    P196.Direct196Nongrowth.CorrectedCropOutputTransport.BoundaryCorrected\n      (nextColumns u (N + 1)) (nextColumns v (M + 1)) r (M + 1)";
  checks("cropped.definition_five_fields",norm(defBody(B.actual_ng_source,"CroppedNongrowingOutput"))===norm(cropResult),defBody(B.actual_ng_source,"CroppedNongrowingOutput"));
  const regions=[
    ["safety","obtain ⟨hExisting, p, L, hHistory, hBranch⟩ :="],
    ["safety","obtain ⟨a, N, j, hBefore, hResidualReturn⟩ := hOld.2 hNine"],
    ["safety","obtain ⟨r, hResidual⟩ := hResidualReturn hSix hEven"],
    ["safety","refine ⟨r, hResidual, ?_⟩"],
    ["safety","rcases hFirst with ⟨ha, hGrow, hWidth, hMap, hIncoming, hExit, hGuarded⟩"],
    ["safety","rcases hEvenCase.2 with ⟨_, hTen, _, _, _, _, _, hUBack⟩"],
    ["safety","have hZero : (iterPairs u L 3).1 = L := by"],
    ["safety","simp only [iterPairs, nextWidth, hcU, hCT, hCR, if_true]"],
    ["safety","have hIndex : L + 1 - (j + 1) = ell - 1 - j := by omega"],
    ["safety","have hPreviousR := hResidual.2.2.2.2.2.1"],
    ["safety","change columnSum a N (j + 1) = 9 at hPreviousR"],
    ["safety","simpa only [hWidth] using hSafe"],
    ["ng","obtain ⟨r, hResidual, hSafe⟩ := hSafeReturn hSix hEven"],
    ["ng","refine ⟨r, ⟨hResidual, hSafe⟩, ?_⟩"],
    ["ng","rcases hBefore.1.1.1.1 with"],
    ["ng","have hu : Admissible (N + 1) u := by simpa only [hWidth] using huL"],
    ["ng","rcases hCarry with ⟨hShift, hBackShift, hTerminal, hOne, hZero⟩"],
    ["ng","by_cases hEight : u r = 8"],
    ["ng","exact ⟨hTransport.1, hTransport.2.1, hOutputs, hNG, hNext⟩"]
  ];
  for(let k=0;k<regions.length;k++){const [scope,s]=regions[k];checks("physical.region."+k,norm(proofBodies[scope]).includes(norm(s)),{scope,source:s});}
  function conjunctions(s){const out=[];let rest=outer(s);for(;;){try{const p=splitTop(rest,"∧");out.push(outer(p[0]));rest=outer(p[1]);}catch(e){if(!String(e).includes("Top-level token absent"))throw e;out.push(rest);return out;}}}
  const exit=conjunctions(defBody(B.actual_parent,"UniformNineIncomingExitAt"));
  checks("projection.exit_room",eqProp(exit[1],"j + 1 < N"),exit[1]);
  checks("projection.exit_low",eqProp(exit[4],"carry u j = 1"),exit[4]);
  const guarded=conjunctions(defBody(B.actual_parent,"GuardedNineZeroExit"));
  checks("projection.guard_count",guarded.length===12,guarded.length);
  for(const [idx,expected]of [[0,"∀ k, 4 ≤ k → k < j → NineZeroStripAt u L k"],[2,"Q u L (j - 1) = 2 * backCarry (T u L) L j + backCarry (R u L) L j"],[4,"carry (Q u L) j = 0"],[6,"backCarry (Q u L) L (j - 1) = 0"]])checks("projection.guard."+idx,eqProp(guarded[idx],expected),guarded[idx]);
  const strip=conjunctions(defBody(B.actual_parent,"NineZeroStripAt"));
  checks("projection.strip_count",strip.length===12,strip.length);
  checks("projection.strip_Tnext",eqProp(strip[8],"carry (T u L) (k + 1) = 0"),strip[8]);
  checks("projection.strip_Rnext",eqProp(strip[9],"carry (R u L) (k + 1) = 0"),strip[9]);
  const parity=conjunctions(defBody(B.actual_parent,"UniformNineIncomingParity"));
  const arms=splitTop(parity[1],"∨"),even=conjunctions(arms[0]),evenPayload=even.slice(1);
  checks("projection.parity_even_guard",eqProp(even[0],"j % 2 = 0"),even[0]);
  checks("projection.parity_even_payload",evenPayload.length===8,evenPayload);
  checks("projection.parity_ten",eqProp(evenPayload[1],"u j = 10"),evenPayload[1]);
  checks("projection.parity_back",eqProp(evenPayload[7],"backCarry u (N + 1) (j + 1) = 0"),evenPayload[7]);
  const er=conjunctions(defBody(B.minimal_core,"EvenResidual"));
  checks("projection.residual_count",er.length===12,er.length);
  checks("projection.residual_previous",eqProp(er[5],"p (r - 1) = 9"),er[5]);
  const ct=conjunctions(defBody(B.output_core,"CarryTransport"));
  checks("projection.carry_count",ct.length===5,ct.length);
  checks("projection.carry_zero_iff",eqProp(ct[4],"carry v K = 0 ↔ u r ≤ 7 ∨ backCarry u L (r + 1) = 0"),ct[4]);
  const ot=conjunctions(defBody(B.output_core,"OutputTransport"));
  checks("projection.output_count",ot.length===4,ot.length);
  checks("projection.output_next",eqProp(ot[3],"carry u L = 0 → carry v K = 0 → BoundaryCorrected (nextColumns u L) (nextColumns v K) r K"),ot[3]);
