return function reviewTerminalSurvivingGrowthReturn(B) {
  "use strict";
  const H = new Function(B.hash_helper)();
  const rows = [];
  const check = (id, ok, details = null) => rows.push({id, pass:!!ok, details});
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const norm = s => s.replace(/\s+/g," ").trim();
  const expectedPins = {
    source:["4471a3e324e2dd600c4768c857a2ac9dce730d76",6508,"1083ca5613917b617bab3b2911f98e9582573837b241e8968d4ae11cd31339bd"],
    audit:["267b294b52ef38e1a773193d1be7af7e148b3930",2044,"7c07d48b6558b2b621492e261f585ee9b97e1c7b2f047e974781b6a6300ea148"],
    axiom_audit:["1b7ff8ab10dcb0201e9d9ec31f0a2bb9212815cd",318,"0e661f5a9ab12c7a287d53bcb53fdd8748b4ad5543f440be27f53092e85994a2"],
    layer_record:["d95ea16b47b6e95b02610bdda04e1a3d48bc5176",9379,"eb2206d80cd8a6be6cb61c2e0eeb2e63598f31732120c2d88b6693e7657df768"],
    original_record:["70c81046d6cb1e27aa092df17df034ff5da04b6f",35830,"8773e469d16b78651a208fc0d453132a915d8f2c230597b6a67737f44d5d00ab"],
    author_js:["8475f961ad7ada258ced7a6edacac92821ca365c",5520,"891faf54f9817d236eac4cd17701b4927d5947d4fe787e29b26bc2bbda12b183"],
    parent_t9:["092900c3fe86bd68ec4d91112a65ebcad634fae0",11886,"d00fad852b9ae44572711bdb5bda2eedb7178695f5cad739b505b99aa2a6fa3b"],
    terminal_core:["46e4b8b79620644f5e981787599049f26875683c",7500,"1185c014cf9278f9eaaf5e0faeb1650d5e93fc665cb34ccb75e86c9475781e52"],
    prefix_source:["2023f030656d2bcfd9d59011297d9c9a6ed1f600",20847,"95c731165859feffda3e58083bf61bdf16e7fb4cc1f367f11ce2da6cb10dd805"]
  };
  for (const [key,[git,bytes,sha]] of Object.entries(expectedPins)) {
    const got=H.pin(B[key]);
    check("whole-input:"+key, got.git_blob===git && got.bytes===bytes && got.sha256===sha, got);
  }
  const imports=s=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]);
  check("sole-source-import",eq(imports(B.source),["P196.DigitCarry.TerminalNineGrowingCylinders"]));
  for(const key of ["audit","axiom_audit"])
    check("target-import:"+key,eq(imports(B[key]),["P196.DigitCarry.TerminalSurvivingGrowthReturn"]));
  check("namespace", B.source.includes("namespace DecimalTerminalSurvivingGrowthReturn\n") &&
    B.source.trimEnd().endsWith("end DecimalTerminalSurvivingGrowthReturn"));
  check("no-forbidden-admissions", !/\b(sorry|admit|axiom|opaque|unsafe|native_decide|extern|by_contra)\b/.test(B.source.replace(/^#print axioms.*$/gm,"")));
  const literal = name => {
    const m=B.source.match(new RegExp("^def "+name+" : List \\(List Nat\\) := (.+)$","m"));
    check("literal-definition:"+name, !!m);
    if(!m) throw Error("MISSING_LITERAL:"+name);
    return JSON.parse(m[1]);
  };
  const bad=literal("badSecondPrefixes"),fourteen=literal("fourteenCandidates");
  const layers=[bad,...Array.from({length:10},(_,i)=>literal("secondLayer"+(i+1)))];
  const record=JSON.parse(B.layer_record), original=JSON.parse(B.original_record);
  const survivor=[16,10,14,4,0], root=[14,16,12,18,9];
  check("exact-public-bad-list",eq(bad,[[3,14,2,9,12],[3,14,2,14,11],[16,1,5,4,0],[16,1,5,13,0],[16,1,5,13,9],[16,1,14,4,0],[16,1,14,13,0],[16,1,14,13,9],[16,10,5,4,0],[16,10,5,13,0],[16,10,5,13,9],[16,10,14,13,0],[16,10,14,13,9]]));
  check("fourteen-count",fourteen.length===14);
  check("bad-count",bad.length===13);
  check("only-complement-is-survivor",eq(fourteen.filter(p=>!bad.some(q=>eq(p,q))),[survivor]));
  check("record-inputs",record.parent_source===expectedPins.parent_t9[0]&&record.terminal_source===expectedPins.terminal_core[0]);
  check("record-root-survivor",eq(record.root,root)&&eq(record.survivor,survivor));
  check("record-complete-layers",eq(record.layers,layers));
  check("record-second",eq(record.second,fourteen)&&eq(record.bad,bad));
  check("record-clocks",record.own_exclusion_time===20&&record.root_two_earlier_time===22);
  check("record-qualified-computation-only",record.status==="COMPUTATIONAL_ONLY_NOT_LEAN"&&record.qualification==="Exact original last-occurrence dedup order. No forward filter or known-cylinder cut.");
  check("original-two-layers-literal",eq(original.start,root)&&eq(original.one,record.first)&&eq(original.two,fourteen));
  check("original-record-is-computational",original.status==="COMPUTATIONAL_ONLY_NOT_LEAN"&&original.code===expectedPins.author_js[0]);
  const counts=[13,14,11,12,11,3,7,8,9,7,0];
  check("all-layer-counts",eq(layers.map(x=>x.length),counts)&&eq(record.counts,counts));
  for(let n=0;n<layers.length;n++) {
    check("layer-shape:"+n,layers[n].every(p=>p.length===5&&p.every(x=>Number.isInteger(x)&&x>=0&&x<=18)));
    check("layer-no-duplicates:"+n,new Set(layers[n].map(JSON.stringify)).size===layers[n].length);
  }
  check("source-flat-original-formula", B.prefix_source.includes("let q := (r+10*(ap+b)-a-bp)/2"));
  check("source-terminal-bit",norm(B.terminal_core).includes(norm("def terminalBit (p b : Nat) : Bool := (List.range 2).any fun z => decide ((p+z)/10=b)")));
  check("source-closed-base",B.terminal_core.includes("| [] => if terminalBit p b then [[]] else []"));
  check("source-closed-grow-formula",B.terminal_core.includes("let q := r+10*ap-(p+bp)%10-a"));
  check("source-dedup-last",norm(B.prefix_source).includes(norm("| p::rest => if p∈rest then dedup rest else p::dedup rest")));
  check("source-inverse-layer-uses-dedup",norm(B.terminal_core).includes(norm("def inverseLayerClosed (ps : List (List Nat)) : List (List Nat) := dedup (ps.flatMap rootsInvClosed)")));

  // Independent implementation: enumerate the coefficient q in 0..18 and
  // test the original digit/carry equations, rather than reuse the author's
  // arithmetic inversion formula or JavaScript search implementation.
  let coefficientTrials=0, admittedLocalCells=0, terminalTests=0;
  const div10=x=>Math.floor(x/10);
  function independentFlat(low,far,word) {
    if(word.length===0) return [[]];
    const output=word[0],rest=word.slice(1),out=[];
    for(let nextLow=0;nextLow<2;nextLow++)
      for(let nextFar=0;nextFar<2;nextFar++)
        for(let q=0;q<=18;q++) {
          coefficientTrials++;
          if(div10(q+low)!==nextLow || div10(q+nextFar)!==far ||
             (q+low)%10+(q+nextFar)%10!==output) continue;
          admittedLocalCells++;
          for(const tail of independentFlat(nextLow,nextFar,rest)) out.push([q,...tail]);
        }
    return out;
  }
  function independentGrow(previous,low,far,word) {
    if(word.length===0) {
      terminalTests++;
      for(let physicalBit=0;physicalBit<2;physicalBit++)
        if(div10(previous+physicalBit)===far) return [[]];
      return [];
    }
    const output=word[0],rest=word.slice(1),out=[];
    for(let nextLow=0;nextLow<2;nextLow++)
      for(let nextFar=0;nextFar<2;nextFar++)
        for(let q=0;q<=18;q++) {
          coefficientTrials++;
          if(div10(q+low)!==nextLow || div10(previous+nextFar)!==far ||
             (q+low)%10+(previous+nextFar)%10!==output) continue;
          admittedLocalCells++;
          for(const tail of independentGrow(q,nextLow,nextFar,rest)) out.push([q,...tail]);
        }
    return out;
  }
  function independentRoots(word) {
    if(word.length===0)return [[]];
    const out=independentFlat(0,0,word);
    for(let first=0;first<=18;first++)
      if(first%10+1===word[0])
        for(const tail of independentGrow(first,div10(first),1,word.slice(1)))
          out.push([first,...tail]);
    return out.filter(p=>p.length>0&&p[0]>0);
  }
  function independentLayer(words) {
    const raw=words.flatMap(independentRoots);
    // The original Lean recursion removes a row if it occurs in its tail:
    // it retains each row's LAST occurrence, without lexicographic sorting.
    const seen=new Set(),reverse=[];
    for(let i=raw.length-1;i>=0;i--){
      const key=JSON.stringify(raw[i]);
      if(!seen.has(key)){seen.add(key);reverse.push(raw[i]);}
    }
    return reverse.reverse();
  }
  const computedLayers=[bad];
  for(let n=1;n<=10;n++) {
    const next=independentLayer(computedLayers[n-1]);
    computedLayers.push(next);
    check("new-finite-layer-relation:"+n,eq(next,layers[n]),{from:computedLayers[n-1].length,to:next.length,exact_order:true});
  }
  const computedFirst=independentLayer([root]),computedSecond=independentLayer(computedFirst);
  check("new-two-layer-survivor-relation",eq(computedFirst,[[7,8,6,9,4]])&&eq(computedSecond,fourteen),{first:computedFirst,second_count:computedSecond.length,exact_order:true});
  const coverage=fourteen.map(p=>bad.some(q=>eq(p,q))||eq(p,survivor));
  check("new-fourteen-cover-relation",coverage.every(Boolean),{checked:coverage.length});
  check("ten-layer-empty",computedLayers[10].length===0);
  const publicNames=[...B.source.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const expectedNames=["actual196_no_bad_second_prefix_late","actual196_late_second_prefix_unique","actual196_surviving_growth_two_earlier"];
  check("exact-public-three",eq(publicNames,expectedNames));
  const header=name=>{
    const m=B.source.match(new RegExp("^theorem "+name+"([\\s\\S]*?) := by","m"));
    if(!m)throw Error("MISSING_HEADER:"+name);return m[1];
  };
  const expectedHeaders=[
    "(t J : Nat) (e : Nat → Nat) (ht : 20≤t) (he : Canonical (orbit 196 t) e J) : cols (columnSum e J) 0 5 ∉ badSecondPrefixes",
    "(t J : Nat) (e : Nat → Nat) (ht : 20≤t) (he : Canonical (orbit 196 t) e J) (hp : cols (columnSum e J) 0 5 ∈ fourteenCandidates) : cols (columnSum e J) 0 5=[16,10,14,4,0]",
    "(t J : Nat) (e : Nat → Nat) (ht : 22≤t) (he : Canonical (orbit 196 t) e J) (hp : cols (columnSum e J) 0 5=[14,16,12,18,9]) : ∃ d K, Canonical (orbit 196 (t-2)) d K ∧ cols (columnSum d K) 0 5=[16,10,14,4,0]"
  ];
  const auditHeaders=[...B.audit.matchAll(/^example([\s\S]*?) := by/gm)].map(m=>m[1]);
  check("audit-example-count",auditHeaders.length===3);
  for(let i=0;i<3;i++) {
    check("complete-public-header:"+expectedNames[i],norm(header(expectedNames[i]))===norm(expectedHeaders[i]));
    const expanded=expectedHeaders[i].replace(/\bbadSecondPrefixes\b/g,JSON.stringify(bad)).replace(/\bfourteenCandidates\b/g,JSON.stringify(fourteen));
    check("complete-expanded-audit:"+expectedNames[i],norm(auditHeaders[i]||"")===norm(expanded));
  }
  const prints=s=>[...s.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]);
  const qualified=expectedNames.map(n=>"DecimalTerminalSurvivingGrowthReturn."+n);
  check("source-axiom-inventory",eq(prints(B.source),expectedNames));
  check("full-audit-axiom-inventory",eq(prints(B.audit),qualified));
  check("separate-imported-axiom-inventory",eq(prints(B.axiom_audit),qualified));
  check("separate-imported-audit-no-examples",!/\bexample\b/.test(B.axiom_audit));
  check("source-no-extra-predicate",!/^def .*:.*Prop/gm.test(B.source));

  for(let n=1;n<=10;n++) {
    const from=n===1?"badSecondPrefixes":"secondLayer"+(n-1);
    const text="private theorem secondLayer"+n+"_checked : inverseLayerClosed "+from+"=secondLayer"+n+" := by decide";
    check("literal-kernel-claim:"+n,B.source.includes(text));
  }
  check("literal-kernel-claim:two-layer",norm(B.source).includes(norm("private theorem two_layer_survivor_checked : inverseLayersClosed [[14,16,12,18,9]] 2=fourteenCandidates := by decide")));
  check("literal-kernel-claim:coverage",norm(B.source).includes(norm("private theorem fourteen_cover_checked : fourteenCandidates.all (fun p => decide (p∈badSecondPrefixes ++ [[16,10,14,4,0]]))=true := by decide")));
  check("twelve-decide-only-claims",(B.source.match(/:= by decide/g)||[]).length===12);
  check("ten-layer-composition",norm(B.source).includes(norm("private theorem ten_layer_certificate : inverseLayersClosed badSecondPrefixes 10=[] := by simp only [inverseLayersClosed,secondLayer1_checked,secondLayer2_checked,secondLayer3_checked,secondLayer4_checked,secondLayer5_checked,secondLayer6_checked,secondLayer7_checked,secondLayer8_checked,secondLayer9_checked,secondLayer10_checked,secondLayer10]")));
  const ancestryHeader="theorem actual196_prefix_ancestry_closed (t k J : Nat) (e : Nat → Nat) (ht : k+10≤t) (he : Canonical (orbit 196 t) e J) (ps : List (List Nat)) (hp : cols (columnSum e J) 0 5∈ps) : ∃ d K, Canonical (orbit 196 (t-k)) d K ∧ cols (columnSum d K) 0 5∈inverseLayersClosed ps k := by";
  check("whole-consumed-ancestry-interface",norm(B.parent_t9).includes(norm(ancestryHeader)));
  check("exact-strong-ancestry-call-count",(B.source.match(/\bactual196_prefix_ancestry_closed\b/g)||[]).length===2);
  check("bad-exclusion-correct-depth",norm(B.source).includes(norm("obtain ⟨_,_,_,hm⟩ := actual196_prefix_ancestry_closed t 10 J e (by omega) he badSecondPrefixes hp rw [ten_layer_certificate] at hm exact List.not_mem_nil hm")));
  check("unique-public-proof-cover",norm(B.source).includes(norm("have hn := actual196_no_bad_second_prefix_late t J e ht he have hx := List.all_eq_true.mp fourteen_cover_checked _ hp simp only [decide_eq_true_eq] at hx rcases List.mem_append.mp hx with hbad|hlast")));
  check("actual-two-earlier-same-witness",norm(B.source).includes(norm("obtain ⟨d,K,hd,hm'⟩ := actual196_prefix_ancestry_closed t 2 J e (by omega) he [[14,16,12,18,9]] hm rw [two_layer_survivor_checked] at hm' exact ⟨d,K,hd,actual196_late_second_prefix_unique (t-2) K d (by omega) hd hm'⟩")));
  check("no-forward-or-cutset-import",!/\b(FwdW3|late_prefix_mem|fset|knownCuts|cutsetSearch|filteredInverseSearch)\b/.test(B.source));
  check("no-old-thirteen-layer-recalculation",!/\b(layer13|thirteen_layer_certificate|badGrowingPrefixes)\b/.test(B.source));
  check("no-added-width-or-palindrome-hypothesis",expectedNames.every(n=>!/\b(room|width|palindrome|NonGrowing|Growing)\b/.test(header(n))));
  const failed=rows.filter(r=>!r.pass);
  return {
    schema:"p196.TerminalSurvivingGrowthReturn.independent-source-review-checks.v1",
    status:failed.length?"FINDINGS":"PASS_SOURCE_API_FINITE_RELATIONS_NATIVE_PENDING",
    pass_count:rows.filter(r=>r.pass).length,fail_count:failed.length,
    rows,failed,
    exact_new_kernel_candidate_relations:12,
    independent_relation_method:"Enumerate each coefficient q=0..18 against original carry/emission equations; retain last-occurrence dedup order. Author JavaScript is retained as input provenance and is never executed.",
    independent_relation_statistics:{coefficient_trials:coefficientTrials,admitted_local_cells:admittedLocalCells,terminal_tests:terminalTests},
    actual_computed_layers:computedLayers,actual_computed_first:computedFirst,
    actual_computed_second:computedSecond,actual_fourteen_coverage:coverage,
    boundary:{source_only:true,native_calls:0,object_reads:0,provider_execution:0,accepted_proof_replay:0,old_t9_layers_recomputed:0,new_ref_or_branch_actions:0,terminal_and_t9_parents_pending:true,complete_provider_plan_pending:true}
  };
};
