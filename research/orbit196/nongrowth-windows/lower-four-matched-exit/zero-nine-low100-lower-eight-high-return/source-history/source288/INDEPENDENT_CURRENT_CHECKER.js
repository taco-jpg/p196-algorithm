function reviewSource288(I, makeTypeReader, fingerprint) {
  const R=makeTypeReader(), records=[], same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(id,pass,detail)=>records.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const strip=R.strip, names=s=>[...strip(s).matchAll(/^(?:private )?(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].map(x=>x[1]);
  const rawDecl=(s,n)=>{let re=new RegExp("^(?:private )?(?:theorem|def)\\s+"+n+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing "+n);const rest=s.slice(m.index);const next=/\n(?=(?:private )?(?:theorem|def)\s|#check |#print |end )/m.exec(rest);return rest.slice(0,next?next.index:rest.length).trim();};
  const source=I.source,audit=I.audit,old=I.originalSource,parent=I.parent,priorAudit=I.parentAudit;
  for(const [role,p] of Object.entries(I.fixedPins)){check("current-pin:"+role,same(fingerprint(I[role]),p));}
  const edit=I.delta.edits[0];
  check("one-exact-private-binder-span",I.delta.edits.length===1 && old.split(edit.before).length===2 && source.split(edit.after).length===2);
  check("whole-forward",old.replace(edit.before,edit.after)===source);
  check("whole-inverse",source.replace(edit.after,edit.before)===old);
  check("one-added-underscore-byte",fingerprint(source).bytes===fingerprint(old).bytes+1 && edit.after===edit.before.replace("(bitBound :","(_bitBound :"));
  check("same-declaration-sequence",same(names(old),names(source))&&names(source).length===30);
  check("all29-other-declarations-byte-exact",names(source).filter(n=>n!=="high_base_not_head").every(n=>rawDecl(source,n)===rawDecl(old,n)));
  const hp=R.declaration(old,"high_base_not_head"),hc=R.declaration(source,"high_base_not_head");
  check("changed-private-proof-body-exact",hp.body===hc.body);
  check("changed-private-complete-type-identical",same(hp.groups.map(g=>g.ast),hc.groups.map(g=>g.ast))&&same(hp.resultAst,hc.resultAst));

  const defs=Object.fromEntries(Object.entries(I.parentTypes.definitions).map(([n,d])=>[n,{params:d.params,ast:d.ast}]));
  for(const [n,body] of [["Admissible",I.foundation],["LowerMismatch",I.phase],["UpperMismatch",I.phase]]){const d=R.defFrom(body,n);defs[n]={params:d.params,ast:d.ast};}
  const currentDefs=["LowerEightIncoming","LowerEightHighReturn","ZeroNineLow100ExitWithLowerHighReturn","ZeroNineLow100FirstExitWithLowerHighReturn","FiveFourNineLowerEightHighReturn"];
  for(const n of currentDefs){const d=R.defFrom(source,n);defs[n]={params:d.params,ast:d.ast};}
  const norm=R.normalizer(defs),rawNorm=R.normalizer({});
  for(const [n,d] of Object.entries(defs)){const a=I.authorTypes.definitions[n];check("definition-template:"+n,!!a&&same(d.params,a.params)&&same(rawNorm(d.ast),rawNorm(a.ast)));}
  check("complete-definition-inventory",Object.keys(defs).length===24&&same(Object.keys(defs).sort(),Object.keys(I.authorTypes.definitions).sort()));
  const publicName="same_selected_five_four_nine_lower_eight_high_return", parentName="same_selected_five_four_nine_finite_return_without_six";
  const d=R.declaration(source,publicName),p=R.declaration(parent,parentName),l=R.declaration(audit,publicName+"_literal"),pl=R.declaration(priorAudit,parentName+"_literal");
  check("original22-and-full22",d.groups.length===22&&p.groups.length===22&&l.groups.length===22&&pl.groups.length===22);
  for(let k=0;k<22;k++){
    check("original-input:"+k+":"+d.groups[k].name,d.groups[k].name===p.groups[k].name&&same(rawNorm(d.groups[k].ast),rawNorm(p.groups[k].ast)));
    check("full-literal-input:"+k+":"+d.groups[k].name,d.groups[k].name===l.groups[k].name&&same(norm(d.groups[k].ast),rawNorm(l.groups[k].ast)));
  }
  check("entire-parent-symbolic-result-retained",d.resultAst[0]==="op"&&d.resultAst[1]==="∧"&&same(rawNorm(d.resultAst[2]),rawNorm(p.resultAst)));
  check("entire-parent-full-literal-result-retained",l.resultAst[0]==="op"&&l.resultAst[1]==="∧"&&same(rawNorm(l.resultAst[2]),rawNorm(pl.resultAst)));
  check("entire-current-full-literal-result",same(norm(d.resultAst),rawNorm(l.resultAst)));
  const replaceId=(a,from,to)=>Array.isArray(a)?(a[0]==="id"&&a[1]===from?["id",to]:a.map(x=>Array.isArray(x)?replaceId(x,from,to):x)):a;
  check("same-seven-conclusion-guards-only",same(rawNorm(d.resultAst[3]),rawNorm(replaceId(p.resultAst[3],"FiveFourNineFiniteReturnWithoutSix","FiveFourNineLowerEightHighReturn"))));
  const forbidden=Object.keys(defs).filter(n=>new RegExp("\\b"+n+"\\b").test(l.header));
  check("full-literal-no-project-predicate-alias",forbidden.length===0,forbidden);
  check("source-queries-exact",same(source.match(/^#(?:check|print axioms) .*$/gm),["#check "+publicName,"#print axioms "+publicName]));
  check("audit-queries-exact",same(audit.match(/^#(?:check|print axioms) .*$/gm),["#check "+publicName+"_literal","#print axioms "+publicName+"_literal"]));
  check("audit-applies-current-public-theorem",l.body.replace(/\s+/g," ").trim()==="by exact "+publicName+" P U W L finish hP hU hT hR hQ hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall atExit");
  check("sole-import-original285",same(source.match(/^import .*$/gm),["import OneEightLow111ZeroNineLow100SixExitExclusionCore"]));
  check("no-proof-shortcuts",!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(strip(source))&&!/Nat\.reduceEq/.test(source));
  check("same-strict-source-options",same(source.match(/^set_option .*$/gm),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 2048","set_option maxHeartbeats 8000000"]));
  const copyOrigins={...Object.fromEntries(["row_bit","row_high","row_low","row_ng","bit_cases","low010_high111_above_sixteen"].map(n=>[n,parent])),...Object.fromEntries(["row_grow","room_after_nonhead","inside_extended","lower_eight_rows","lower_eight_small_support"].map(n=>[n,I.parent280]))};
  for(const [n,o] of Object.entries(copyOrigins))check("zero-credit-copy:"+n,rawDecl(source,n)===rawDecl(o,n));
  const api=[
    ["lower-return",I.lowerReturn,"same_lower_head_ten_finite_matched_return",10],
    ["lower-reflected",I.headTen,"same_head_ten_lower_reflected_one",13],
    ["small-ports",I.core258,"same_two_nongrowing_small_ports",8]
  ];
  for(const [label,body,n,count] of api){const a=R.declaration(body,n);check("exact-public-api:"+label,a.groups.length===count&&source.includes(n));}
  const lowerDef=R.declaration(I.lowerReturn,"LowerHeadTenReturn");
  check("exact-existing-lower-return-result",same(rawNorm(R.parse(lowerDef.body)),rawNorm(R.parse("∃ finish base, k<finish ∧ finish<W ∧ base≤8 ∧ Matched P W finish base ∧ U finish=base+10 ∧ (∀ s, k≤s → s<finish → LowerMismatch P W s ∧ (k<s → U s=9))"))));
  const bodyOf=n=>R.declaration(source,n).body, one=(text,token)=>text.split(token).length-1===1;
  check("existing-finite-return-called-once",one(source,"same_lower_head_ten_finite_matched_return"));
  check("whole285-called-once",one(source,parentName));
  check("same-selected-later-witness",/obtain ⟨returnFinish,base,later,finishInside,baseBound,matched,emission,run⟩/.test(bodyOf("same_lower_eight_has_high_matched_return"))&&/returnFinish,base,later,furtherRoom,baseLower,baseBound,matched,emission/.test(bodyOf("same_lower_eight_has_high_matched_return")));
  check("same-selected-first-exit-fields",/obtain ⟨last,startLe,room,frames,edges,exit⟩ := finite/.test(bodyOf("refine_same_zero_nine_finite_lower_return"))&&/refine ⟨last,startLe,room,frames,edges,exit,\?_⟩/.test(bodyOf("refine_same_zero_nine_finite_lower_return")));
  check("closed-interval-Q9-transport",/frames s/.test(bodyOf("same_zero_nine_B_transport"))&&/frames \(s\+1\)/.test(bodyOf("same_zero_nine_B_transport"))&&/row_grow Q L/.test(bodyOf("same_zero_nine_B_transport"))&&/row_low B/.test(bodyOf("same_zero_nine_B_transport")));
  check("incoming-transport-includes-later-end",/∀ s,j<s → s≤returnFinish → LowerEightIncoming/.test(R.declaration(source,"same_lower_eight_interval_transport").header));
  check("intervening-lower-profiles-preserve-run",/have kept := run s/.test(bodyOf("same_lower_eight_interval_transport"))&&/same_lower_nine_with_incoming/.test(bodyOf("same_lower_eight_interval_transport")));
  check("later-room-derived-not-premise",/room_after_nonhead P W returnFinish hP finishInside hP0 nonhead/.test(bodyOf("same_lower_eight_has_high_matched_return")));
  check("Q15-immediacy-uses-actual-reflected-R",/lower_eight_q_reflected/.test(bodyOf("same_lower_eight_has_high_matched_return"))&&/zero_reflected_impossible/.test(bodyOf("same_lower_eight_has_high_matched_return")));
  check("Q15-high-base-uses-exact-low010-high111",/low010_high111_above_sixteen/.test(bodyOf("same_lower_eight_has_high_matched_return")));
  check("actual-B-smallness-consumed",/same_two_nongrowing_small_ports B N j hB jN hcB hcC/.test(bodyOf("same_lower_exit_has_high_return"))&&/NormalizationBridge.admissible_next Q L hQ/.test(bodyOf("same_lower_exit_has_high_return")));
  check("direct-old-lower-alternative-exact",bodyOf(publicName).endsWith("· exact Or.inr lower"));
  const expectedNew={
    LowerEightIncoming:"let T := nextColumns U L\ncarry U s=0 ∧ carry T s=1 ∧ carry U (L-s)=1 ∧ carry T (L-s)=1",
    LowerEightHighReturn:"let T := nextColumns U L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nlet a := carry U (L-(j+1))\nlet b := carry T (L-(j+1))\nlet c := carry R (L-(j+1))\nLowerMismatch P W j ∧ U j=8 ∧ T j=18 ∧ R j=17 ∧ (Q j=14 ∨ Q j=15) ∧ a=1 ∧ b=1 ∧ Q j=14+c ∧ ∃ returnFinish base, j<returnFinish ∧ returnFinish+1<W ∧ 4≤base ∧ base≤8 ∧ Matched P W returnFinish base ∧ U returnFinish=base+10 ∧ (∀ s,j≤s → s<returnFinish → LowerMismatch P W s ∧ (j<s → U s=9 ∧ T s=9 ∧ R s=0)) ∧ (∀ s,j<s → s≤returnFinish → LowerEightIncoming U L s) ∧ (Q j=15 → returnFinish=j+1 ∧ 7≤base)",
    ZeroNineLow100ExitWithLowerHighReturn:"ZeroNineLow100ExitWithoutSix P U W L i ∧ (LowerMismatch P W (i+1) → LowerEightHighReturn P U W L (i+1))",
    ZeroNineLow100FirstExitWithLowerHighReturn:"∃ finish,start≤finish ∧ finish+2<W ∧ (∀ s,start≤s → s≤finish → ZeroNineLow100Frame P U W L s) ∧ (∀ s,start≤s → s<finish → ZeroNineLow100Edge P W s) ∧ ZeroNineLow100ExitWithLowerHighReturn P U W L finish",
    FiveFourNineLowerEightHighReturn:"let T := nextColumns U L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nlet n := (((((finish+1)+1)+1)+1)+1)\nlet j := n+1\nlet k := j+1\nlet l := k+1\nlet a := carry U (L-(l+1))\nlet b := carry T (L-(l+1))\n(Matched P W l 0 ∧ ZeroNineLow100FirstExitWithLowerHighReturn P U W L l) ∨ (LowerMismatch P W l ∧ U l=8 ∧ T l=18 ∧ R l=17 ∧ (Q l=14 ∨ Q l=15) ∧ a=1 ∧ b=1)"
  };
  for(const [n,s] of Object.entries(expectedNew))check("independent-complete-new-contract:"+n,same(rawNorm(defs[n].ast),rawNorm(R.parse(s))));

  const cells=[], emit=(family,values,applicable,pass)=>cells.push({family,...values,applicable,pass:!applicable||!!pass});
  for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
    const t=(8+1)%10+(8+1)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10,B=q%10,residue=[0,1,4].includes(B%5);
    emit("selected-Lower8-smallness",{b,c,t,r,q,B},residue,b===1&&t===18&&r===17&&(q===14||q===15));
  }
  for(let b=0;b<=1;b++){
    const t=9%10+(9+1)%10,r=(t+1)%10+(t+b)%10,high=Math.floor((t+b)/10);
    emit("intervening-Lower9",{b,t,r,high},high===1,t===9&&r===0&&b===1);
  }
  for(let c=0;c<=1;c++)emit("delayed-Q15-forbidden-reflected-R",{c,high:Math.floor(c/10)},true,Math.floor(c/10)!==1);
  for(let base=0;base<=8;base++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
    const u=base+10,t=u%10+(u+a)%10,th=Math.floor((t+b)/10);
    emit("selected-first-matched-return",{base,a,b,u,t,th},th===1,base>=4&&t===2*base+a);
    for(let c=0;c<=1;c++){
      const r=(t+1)%10+(t+b)%10,rh=Math.floor((r+c)/10);
      emit("Q15-immediate-high-base",{base,a,b,c,u,t,r,th,rh},th===1&&rh===1,base>=7);
    }
  }
  return {
    schema:"p196-source288-independent-current-comparisons-v1",
    candidate:fingerprint(source),full_literal:fingerprint(audit),
    comparisons:{total:records.length,pass:records.filter(x=>x.pass).length,records},
    independent_scalar:{total:cells.length,applicable:cells.filter(x=>x.applicable).length,pass:cells.filter(x=>x.pass).length,records:cells},
    normalized_result:fingerprint(JSON.stringify(norm(d.resultAst))),
    qualification:"Current independent data-only review. Author65/52/11 and historical suites were not invoked. Finite cells are necessary arithmetic implications, not whole admissible histories or actual196 trajectories."
  };
}
