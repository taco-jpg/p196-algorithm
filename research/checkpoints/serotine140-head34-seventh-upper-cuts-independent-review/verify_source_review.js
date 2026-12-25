function reviewSeventhCutBound(input, U, gitBlob) {
  const checks=[];
  const check=(name,pass,evidence)=>{checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});};
  const bytes=t=>U.utf8encode(t);
  const pin=t=>{const b=bytes(t);return {bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)};};
  const equalPin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob_sha1||a.git_blob)===(b.git_blob_sha1||b.git_blob);
  const blocks=text=>{
    const ms=[...text.matchAll(/^(?:(private|protected)\s+)?(?:noncomputable\s+)?(?:theorem|lemma|def|abbrev)\s+([A-Za-z0-9_'.]+)/gm)];
    return ms.map((m,i)=>{
      let end=i+1<ms.length?ms[i+1].index:text.length;
      for(const marker of ["\n#print axioms ","\nend ","\n/-- "]) {
        const pos=text.indexOf(marker,m.index);if(pos>=0&&pos<end)end=pos+1;
      }
      const body=text.slice(m.index,end).trimEnd()+"\n";
      const from=m.index+m[0].length, typeEnd=text.indexOf(":=",from);
      return {name:m[2],private:m[1]==="private",body,raw_type:text.slice(from,typeEnd),pin:pin(body)};
    });
  };
  const endpointTypes=text=>blocks(text).filter(x=>!x.private);
  const {cfg,source,audit,baseline_source,baseline_audit,boundary_source,boundary_review,accepted_lower_source,foundation,reuse,api}=input;
  const expectedPins={
    source:{bytes:24297,sha256:"851abf745407c2e56f1a9cceba7bb4d241eccefc273d8bae7e35b62c9d6627a4",git_blob_sha1:"521f3cda5c704487558e0e59153cee5b75bd9166"},
    audit:{bytes:1636,sha256:"0600b3a3119521b248303fa64044f6c7845ae14373eb8b666422791529eaa43f",git_blob_sha1:"bbe05771e7b048ea4d603a81337703227abd02da"},
    baseline_source:{bytes:22288,sha256:"2365cf2b39c75ebccd3c1e07e6938b8475bb49ea5f4e932adf6185ec5dd8d0dd",git_blob_sha1:"59200e8047dcfe5fe439b384cc02e1c317b9da06"},
    baseline_audit:{bytes:932,sha256:"2f69a6975be6dfbd8bb6c8c31f1e01193bae09fab07826a2905913455e58bd11",git_blob_sha1:"dc5e985094f5ccfc508e3499074b59dcfca377f9"},
    boundary_source:{bytes:4933,sha256:"2fd40e461d622c5c425613ae740b760d32059e4061d4d431e584f5a4d6f6a24b",git_blob_sha1:"5c18b4afa6a6a6b41d06e8a44d57241fa6a41e18"},
    boundary_review:{bytes:5917,sha256:"d0476e3a81f602873e8996196e8ef54e5bc2efda2e1bbcd4b8e930ebf6ad37ae",git_blob_sha1:"1207cca2fc3d7d57709613218f053610955f5aab"},
    accepted_lower_source:{bytes:23037,sha256:"c305b2254fc095a8d028f8f15f83a16baffded6d6878e52fe27b3358eb020f9a",git_blob_sha1:"203d0e8d69d4857423fe802b7cced1490f386d58"},
    foundation:{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob_sha1:"8a865176625283648a8a20dd2411ed77670eb0a2"}
  };
  for(const [key,p] of Object.entries(expectedPins))check(key+" complete UTF-8/SHA256/Git identity",equalPin(pin(input[key].content),p),{commit:input[key].commit,path:input[key].path,...pin(input[key].content)});
  check("paired source and audit origins exact",source.commit===cfg.pair&&audit.commit===cfg.pair);
  const s=source.content,a=audit.content,old=baseline_source.content;
  const sBlocks=blocks(s),oldBlocks=blocks(old),lowerBlocks=blocks(accepted_lower_source.content);
  const publics=endpointTypes(s),oldPublics=endpointTypes(old);
  const short=["two_step_head34_nine_one_nine_eighteen_eighth_le_nine","two_step_head34_nine_one_nine_eighteen_upper_seventh_zero"];
  const endpoints=short.map(n=>cfg.module+"."+n);
  const apiBound=api.modules.find(m=>m.role==="bound");
  check("exact ordered two public endpoints",JSON.stringify(publics.map(x=>x.name))===JSON.stringify(short));
  check("author module and endpoint inventory matches actual source",apiBound.module===cfg.module&&JSON.stringify(apiBound.endpoints)===JSON.stringify(endpoints));
  const auditExamples=[...a.matchAll(/^example\b/gm)].map(m=>{
    const start=m.index+m[0].length,end=a.indexOf(":=",start);
    const tail=a.slice(end+2,a.indexOf("\n#print axioms",end));
    return {raw_type:a.slice(start,end),application:tail.trim().split(/\s+/)};
  });
  check("exact two full expanded audit examples",auditExamples.length===2);
  const explicitBlock="\n    (f : Nat → Nat) (L : Nat) (ha : Admissible L f)\n    (hW : 5 ≤ (iterPairs f L 2).1)\n    (h0 : (iterPairs f L 2).2 0 = 3)\n    (h1 : (iterPairs f L 2).2 1 = 4) :";
  const guards="\n    (iterPairs f L 2).2 2 = 10 → (iterPairs f L 2).2 3 = 9 →\n      (iterPairs f L 2).2 4 = 1 → (iterPairs f L 2).2 5 = 9 →\n      (iterPairs f L 2).2 6 = 18 → ";
  const conclusions=["(iterPairs f L 2).2 7 ≤ 9 ","carry (iterPairs f L 2).2 ((iterPairs f L 2).1 - 7) = 0 "];
  const full_public_types={},full_expanded_types={},raw_types={},type_pins={};
  for(let i=0;i<2;i++){
    const p=publics[i],e=auditExamples[i],fq=endpoints[i],expected=explicitBlock+guards+conclusions[i];
    check("public type "+(i+1)+" exact six caller arguments and five conclusion guards",p.raw_type===expected,pin(p.raw_type));
    check("public/audit full raw type "+(i+1)+" byte-identical",p.raw_type===e.raw_type,pin(e.raw_type));
    check("audit application "+(i+1)+" exact FQN and six ordered arguments",JSON.stringify(e.application)===JSON.stringify([fq,"f","L","ha","hW","h0","h1"]));
    check("author canonical type "+(i+1)+" equals actual trimmed source/audit",apiBound.full_public_types[fq]===p.raw_type.trim()&&apiBound.full_expanded_types[fq]===e.raw_type.trim());
    check("author raw type "+(i+1)+" equals complete source framing",apiBound.raw_full_types[fq]===p.raw_type);
    check("public projection "+(i+1)+" uses the same core and five guards",p.body.endsWith("  exact (two_step_head34_nine_one_nine_eighteen_core f L ha hW h0 h1\n    hten hnine hone hnine5 heighteen)."+(i+1)+"\n"));
    full_public_types[fq]=p.raw_type.trim();full_expanded_types[fq]=e.raw_type.trim();raw_types[fq]=p.raw_type;
    type_pins[fq]={raw:pin(p.raw_type),canonical_trimmed:pin(p.raw_type.trim())};
  }
  check("old public type preserved exactly",oldPublics.length===1&&oldPublics[0].name===short[0]&&oldPublics[0].raw_type===publics[0].raw_type);
  check("old complete 932-byte audit retained as exact prefix",a.startsWith(baseline_audit.content));
  check("source axiom commands exact ordered public inventory",JSON.stringify([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(endpoints));
  check("audit axiom commands exact ordered public inventory",JSON.stringify([...a.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(endpoints));
  const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
  for(const [name,t] of [["source",s],["audit",a],["baseline source",old]])check(name+" exact unchanged option inventory",JSON.stringify(t.match(/^set_option .+$/gm))===JSON.stringify(options));
  check("source exact two import inventory",JSON.stringify([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.GrowingNineUpperCutBoundary"]));
  check("audit imports only reviewed module",JSON.stringify([...a.matchAll(/^import (\S+)$/gm)].map(x=>x[1]))===JSON.stringify([cfg.module]));
  check("source namespace exact",s.includes("\nnamespace "+cfg.module+"\n")&&s.endsWith("\nend "+cfg.module+"\n"));
  check("audit opens actual carry namespace",a.includes("open DecimalDigits FoldedDecimal OverflowCarryNormalization\n"));
  for(const [name,t] of [["source",s],["audit",a]])check(name+" no holes/new axioms/unsafe/native evaluation",!/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|opaque)\s|^#(?:eval|reduce)\b/m.test(t));
  const patches=reuse.bound.patches;let forward=old;
  check("exact four reversible source patches",patches.length===4);
  for(const [i,p] of patches.entries()){
    const found=forward.indexOf(p.before);
    check("forward patch "+(i+1)+" unique exact old body and sequential offset",found===p.offset&&found>=0&&forward.indexOf(p.before,found+1)<0,{label:p.label,offset:p.offset,before:pin(p.before),after:pin(p.after)});
    if(found>=0)forward=forward.slice(0,found)+p.after+forward.slice(found+p.before.length);
  }
  check("whole forward reconstruction byte-exact",forward===s);
  let inverse=s;
  for(const [ri,p] of [...patches].reverse().entries()){
    const found=inverse.indexOf(p.after);
    check("inverse patch "+(4-ri)+" unique exact new body and sequential offset",found===p.offset&&found>=0&&inverse.indexOf(p.after,found+1)<0);
    if(found>=0)inverse=inverse.slice(0,found)+p.before+inverse.slice(found+p.after.length);
  }
  check("whole inverse reconstructs historical source exactly",inverse===old);
  const oldPrivate=oldBlocks.filter(x=>x.private),curPrivate=sBlocks.filter(x=>x.private);
  check("21 historical helpers and one new joint core only",oldPrivate.length===21&&curPrivate.length===22&&curPrivate[21].name==="two_step_head34_nine_one_nine_eighteen_core");
  const helperRecords=reuse.unchanged_private_helpers.filter(x=>x.role==="BOUND");
  check("author complete unchanged helper inventory exact",helperRecords.length===21&&JSON.stringify(helperRecords.map(x=>x.name))===JSON.stringify(oldPrivate.map(x=>x.name)));
  for(const b of oldPrivate){
    const now=curPrivate.find(x=>x.name===b.name),declared=helperRecords.find(x=>x.name===b.name);
    check("unchanged complete helper "+b.name,!!now&&now.body===b.body&&equalPin(now.pin,declared),{name:b.name,...b.pin});
  }
  check("exact eleven accepted lower helper reuse records",reuse.accepted_lower_helper_identity_only.length===11);
  for(const p of reuse.accepted_lower_helper_identity_only){
    const now=curPrivate.find(x=>x.name===p.name),accepted=lowerBlocks.find(x=>x.name===p.name);
    check("accepted lower helper identity "+p.name,!!now&&!!accepted&&now.body===accepted.body&&equalPin(now.pin,p),{accepted_commit:accepted_lower_source.commit,...p});
  }
  const core=curPrivate.find(x=>x.name==="two_step_head34_nine_one_nine_eighteen_core").body;
  const start="  intro hten hnine hone hnine5 heighteen\n";
  const oldStart=oldPublics[0].body.indexOf(start),newStart=core.indexOf(start);
  const oldStop=oldPublics[0].body.indexOf("    change nextColumns E.2 E.1 7 ≤ 9\n");
  const newStop=core.indexOf("    have hpSmall :");
  const reusedPrefix=oldPublics[0].body.slice(oldStart,oldStop);
  check("entire existing actual-row proof prefix retained",oldStart>=0&&newStart>=0&&oldStop>oldStart&&newStop>newStart&&reusedPrefix===core.slice(newStart,newStop),pin(reusedPrefix));
  const coreSnippets=[
    ["actual intermediate row", "let E : Nat × (Nat → Nat) := (nextWidth f L, nextColumns f L)"],
    ["actual intermediate admissibility", "have haE : Admissible E.1 E.2 := iterPairs_admissible f L 1 ha"],
    ["actual terminal row admissibility", "iterPairs_admissible f L 2 ha"],
    ["same nongrowing branch excluded", "exact False.elim ((by decide : ¬ (12 : Nat) ≤ 10) hbound)"],
    ["actual carry branch split", "by_cases hc0 : carry E.2 E.1 = 0"],
    ["actual growing carry derived", "have hc1 : carry E.2 E.1 = 1 := one_of_le_one_of_ne_zero _ hcBound hc0"],
    ["symmetry-derived width seven", "haP hW h0 h1 hone"],
    ["symmetry-derived width nine", "haP hPW7 h0 h1 heighteen"],
    ["derived intermediate width eight", "Nat.le_of_succ_le_succ (Nat.le_trans hPW9 hPupper)"],
    ["exact maximum-output scalar application", "hE5cases (haE.2.2.1 6 hi6) hb6 hb7 hl5 hcut6.symm he6"],
    ["actual low-six transition", "change (E.2 5 + carry E.2 5) / 10 = 0"],
    ["actual low-seven transition", "change (E.2 6 + carry E.2 6) / 10 = 0\n      rw [hE69, hlow6]"],
    ["actual eighth emission", "have he7 := folded_emission_overflow E.2 E.1 7 hi7 hc1"],
    ["same-row residue bound", "change nextColumns E.2 E.1 7 = E.2 7 % 10 at he7"],
    ["one exact nine-argument boundary call", "GrowingNineUpperCutBoundary.growing_nine_zero_low_upper_one_forces_next_upper_zero\n        E.2 E.1 haE hc1 6 hi6 hE69 hlow7 hupper7"],
    ["actual output width transport", "have hPwidth : (iterPairs f L 2).1 = E.1 + 1 := by\n      change nextWidth E.2 E.1 = E.1 + 1\n      unfold nextWidth\n      rw [if_neg (by rw [hc1]; decide)]"],
    ["same actual reflected output cut", "have hpUpper : carry (iterPairs f L 2).2 ((iterPairs f L 2).1 - 7) = 0 := by\n      rw [hPwidth]\n      exact hboundary"],
    ["joint result preserves both endpoints", "exact ⟨hpSmall, hpUpper⟩"]
  ];
  for(const [name,body] of coreSnippets)check(name,core.includes(body));
  check("boundary call occurs exactly once",(s.match(/GrowingNineUpperCutBoundary\.growing_nine_zero_low_upper_one_forces_next_upper_zero/g)||[]).length===1);
  for(const i of [4,5,6,7])check("fit for actual intermediate index "+i,core.includes("have hi"+i+" : "+i+" < E.1 := Nat.lt_of_lt_of_le (by decide : "+i+" < 8) hE8"));
  const br=boundary_review.parsed,bs=endpointTypes(boundary_source.content);
  check("genuine boundary review source pin exact",equalPin(br.source,pin(boundary_source.content))&&br.reviewed_commit===cfg.boundary_pair&&br.source.commit===cfg.boundary_pair);
  check("genuine boundary report standard status and no blockers",br.schema==="p196-independent-source-api-review-v1"&&br.status==="SOURCE_API_PASS_NATIVE_PENDING"&&br.checks_failed===0&&br.blockers.length===0&&br.native_acceptance===false);
  check("boundary full public type matches independently read source",bs.length===1&&br.full_public_type.trim()===bs[0].raw_type.trim());
  check("boundary API conclusion uses actual growing output width",bs[0].raw_type.includes("carry (nextColumns q L) ((L + 1) - (k + 1)) = 0"));
  check("boundary API exact nine premise binding order",bs[0].raw_type.trim()==="(q : Nat → Nat) (L : Nat) (ha : Admissible L q)\n    (hc : carry q L = 1) (k : Nat) (hk : k < L)\n    (hq : q k = 9) (hl : carry q (k + 1) = 0)\n    (hu : carry q (L - (k + 1)) = 1) :\n    carry (nextColumns q L) ((L + 1) - (k + 1)) = 0");
  const foundationAPIs=[
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1",
    "theorem iterPairs_admissible (q : Nat → Nat) (L k : Nat) (ha : Admissible L q) :\n    Admissible (iterPairs q L k).1 (iterPairs q L k).2",
    "theorem folded_delay_update (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    extended q L (L - (i + 1)) =\n      (q i + carry q (L - 1 - i)) % 10",
    "theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10",
    "theorem folded_emission_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)",
    "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) :\n    carry q (i + 1) = (q i + carry q i) / 10 ∧\n    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"
  ];
  for(const decl of foundationAPIs)check("accepted Foundation API "+decl.match(/(?:theorem|def) (\w+)/)[1],foundation.content.includes(decl));
  check("module remains a conditional folded-history result",!/\b(?:Canonical|orbit|FirstHit|first_hit|Lychrel196|196Conjecture)\b/.test(publics.map(x=>x.raw_type).join("\n")));
  check("source has no public premise replacing an actual row with a free row",publics.every(x=>x.raw_type.startsWith(explicitBlock)));
  return {
    schema:"p196-independent-static-source-checks-v1",
    status:checks.every(x=>x.pass)?"PASS":"FAIL",
    checks_passed:checks.filter(x=>x.pass).length,
    checks_failed:checks.filter(x=>!x.pass).length,
    checks,
    module:cfg.module,endpoints,full_public_types,full_expanded_types,raw_types,type_pins,
    helper_inventory:oldPrivate.map(x=>({name:x.name,...x.pin})),
    accepted_lower_helpers:reuse.accepted_lower_helper_identity_only,
    common_actual_prefix:pin(reusedPrefix),
    source:pin(s),audit:pin(a),native_execution:false
  };
}
