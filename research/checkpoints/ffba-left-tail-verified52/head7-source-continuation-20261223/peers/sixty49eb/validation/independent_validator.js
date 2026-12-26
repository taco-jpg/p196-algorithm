function validateSevenSevenSixty(I,H){
  const checks=[];
  const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,evidence});
  const norm=s=>s.replace(/\s+/g,"");
  const own=I.source.text, inspect=H.inspectLeanSource(own);
  ck("fixed-source-sha256",H.sha256(own)==="49eb47e33a211bea909d8212af8833729bb2c7dbfa33b33e32544eda03234b28",I.source.sha256);
  ck("fixed-source-bytes",H.utf8(own).length===11570,I.source.bytes);
  ck("fixed-source-git-identity",H.gitBlobOfText(own)==="823f15511efcc622f60d12702aa65464356d0d9b",I.source.git_blob);
  ck("current620-authority",I.core.accepted_count===620&&I.core.pairs.length===620,I.core.accepted_count);
  ck("current620-core-identity",I.core_pin.sha256==="4e30eb4859bb227fe9f9857423fba7a27311957cec8eda7524fc922aab5c24a5"&&I.core_pin.git_blob==="1e8ff5de8697eab4012404815ca3b7eeb7df5fef"&&I.core_pin.bytes===265097,I.core_pin);
  ck("author-manifest-pin",H.sha256(I.author_files["manifest.json"].text)==="1240fcad77019fb721cd3798c49c3340a82401c1092c008e4608a7e4261ac26e","Full local manifest");
  ck("author-binding-pin",H.sha256(I.author_files["local_readback.json"].text)==="9357345d7627bccd731af11755b6789f242fe48e28df87c8f0c4d97078ffb572","Full local binding");
  for(const e of I.author_manifest.files){
    const f=I.author_files[e.path];
    ck("author-bytes:"+e.path,!!f&&H.utf8(f.text).length===e.bytes,e.bytes);
    ck("author-sha256:"+e.path,!!f&&H.sha256(f.text)===e.sha256,e.sha256);
    ck("author-git-identity:"+e.path,!!f&&H.gitBlobOfText(f.text)===e.git_blob_identity,e.git_blob_identity);
  }
  for(const e of I.author_binding.files){
    const f=I.author_files[e.path];
    ck("actual-binding:"+e.path,!!f&&f.bytes===e.bytes&&f.sha256===e.sha256&&f.git_blob_identity===e.git_blob_identity,e.path);
  }
  ck("author-local-inventory",Object.keys(I.author_files).length===27&&I.author_manifest.files.length===25&&I.author_binding.files.length===26,{read_files:Object.keys(I.author_files).length});
  ck("author-source-identical",I.author_files["RootEightPhaseFortyThreeSevenSevenSixtySources.lean"].text===own,"No source mutation");
  const coreMap=Object.fromEntries(I.core.pairs.map(p=>[p.module,p]));
  for(const b of I.supplier_bindings){
    const s=I.suppliers[b.module];
    ck("supplier-sha256:"+b.module,H.sha256(s.text)===b.sha256,b.sha256);
    ck("supplier-bytes:"+b.module,H.utf8(s.text).length===b.bytes,b.bytes);
    ck("supplier-git-identity:"+b.module,H.gitBlobOfText(s.text)===b.git_blob_identity,b.git_blob_identity);
    ck("supplier-imports:"+b.module,JSON.stringify(H.inspectLeanSource(s.text).imports)===JSON.stringify(b.imports),b.imports);
    if(b.accepted_pair){
      ck("accepted620-tuple:"+b.module,JSON.stringify(coreMap[b.module])===JSON.stringify(b.accepted_pair),b.current620_ordinal);
      ck("accepted620-ordinal:"+b.module,I.core.pairs[b.current620_ordinal-1]?.module===b.module,b.current620_ordinal);
    }else ck("pending-not-promoted:"+b.module,!coreMap[b.module]&&b.status==="SOURCE_ONLY_NATIVE_PENDING",b.status);
  }
  for(const c of I.project_contracts){
    const s=I.suppliers[c.module];
    ck("project-contract-hash:"+c.name,H.sha256(c.text)===c.sha256,c.sha256);
    ck("project-contract-full-source:"+c.name,s.sha256===c.source_sha256&&s.git_blob===c.source_git_blob&&s.bytes===c.source_bytes,c.module);
    ck("project-contract-literal:"+c.name,s.text.includes(c.text),c.kind);
    if(c.kind==="header"){
      const h=Object.entries(H.inspectLeanSource(s.text).declarations).find(([k])=>k===c.name||k.endsWith("."+c.name));
      ck("project-header-complete:"+c.name,!!h&&h[1].header===c.text,c.name);
    }else{
      ck("project-body-declaration:"+c.name,new RegExp("^(?:private\\s+)?(?:def|abbrev|theorem)\\s+"+c.name+"\\b").test(c.text),c.name);
    }
  }
  for(const b of I.standard_bindings){
    const s=I.standards[b.module];
    ck("standard-source-sha256:"+b.module,H.sha256(s.text)===b.sha256,b.sha256);
    ck("standard-source-bytes:"+b.module,H.utf8(s.text).length===b.bytes,b.bytes);
    ck("standard-source-git:"+b.module,H.gitBlobOfText(s.text)===b.git_blob,b.git_blob);
  }
  for(const c of I.standard_contracts){
    const s=I.standards[c.module];
    ck("standard-contract-hash:"+c.name,H.sha256(c.text)===c.sha256,c.sha256);
    ck("standard-contract-literal:"+c.name,s.text.includes(c.text),c.module);
    ck("standard-contract-source:"+c.name,s.sha256===c.source_sha256&&s.git_blob===c.source_git_blob,c.source_sha256);
  }
  const names=[
    "seven_seven_generic_same_j","phase53_five_zero_sources","seven_seven_sixty_alternatives",
    "returning_phase43_seven_seven_sixty_sources","returning_phase12_two_second9_seven_seven_sixty_sources"
  ];
  const ns="UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenSixtySources.";
  ck("all-five-body-names",JSON.stringify(Object.keys(inspect.declarations))===JSON.stringify(names.map(n=>ns+n)),names);
  ck("all-five-audits",JSON.stringify(inspect.audits)===JSON.stringify(names.map(n=>ns+n)),inspect.audits);
  ck("exact-three-imports",JSON.stringify(inspect.imports)===JSON.stringify([
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSameJ",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources","Lean.PrivateName"
  ]),inspect.imports);
  ck("no-proof-bypass-construct",!/\b(?:sorry|admit|axiom|unsafe|opaque|partial|native_decide)\b/.test(H.stripLeanCommentsAndStrings(own)),"Static token scan only");
  for(const p of I.new_declarations.proofs){
    ck("new-proof-full-text:"+p.name,own.includes(p.body)&&p.body.startsWith(p.text),p.name);
    const d=Object.entries(inspect.declarations).find(([k])=>k===p.name||k.endsWith("."+p.name));
    ck("new-proof-header:"+p.name,!!d&&p.text.startsWith(d[1].header),p.name);
  }
  for(const d of I.new_declarations.definitions){
    ck("new-definition-full-text:"+d.name,own.includes(d.text),d.name);
  }
  ck("pure-private-identifier-alias",I.new_declarations.macro===`macro "ffba_seven_seven_phase54_high_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    \`P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
    \`UniformCapLeftTailDynamics.PhaseFortyThreeThreeSixtySources.phase54_high_source_head))`,I.new_declarations.macro);
  ck("private-target-bound",I.project_contracts.some(c=>c.name==="phase54_high_source_head"&&c.kind==="body"&&c.text.includes("(a : Nat) (V : List Nat)")&&c.text.includes("(phase54Prefix (a::V)).headD 0=a")), "Complete exact private supplier, no physical K3 premise");
  for(const r of I.retention)ck("literal-parent-first:"+r.child,r.literal_parent_first,r.parent);
  const ct=n=>I.project_contracts.find(c=>c.name===n).text;
  const dt=n=>I.new_declarations.definitions.find(d=>d.name===n).text;
  ck("parent-samej-fields",(ct("SevenSevenSameJTrace").match(/∧/g)||[]).length+1===28,28);
  ck("generic-samej-fields",(ct("ThreeSameJTrace").match(/∧/g)||[]).length+1===25,25);
  ck("universal54-fields",(ct("FiftyFourFiftyFiveTrace").match(/∧/g)||[]).length+1===20,20);
  ck("new-case-fields",(dt("FiftyThreeFiveZeroTrace").match(/∧/g)||[]).length+1===19,19);
  ck("extra-case-kept",norm(dt("SevenSevenSixtyAlternative")) .endsWith("FiftyThreeFiveZeroTraceQ∨ThreeSixtySourceTraceQ"),"Explicit disjunction");
  ck("generic-caller-needs-real-implication",ct("three_same_j_sixty_sources").includes("(hFollowing : (Q 53).tail.headD 0=5 →")&&ct("three_same_j_sixty_sources").includes("exitCarry (Q 53).tail.tail.reverse 1=1"),"Generic API premise is literal");
  ck("generic-used-only-in-established-branches",(own.match(/three_same_j_sixty_sources Q hgeneric\.1 hFollowing h54 hHeads/g)||[]).length===2,"Both calls pass the local actual implication");
  ck("no-physical-k3-caller",!/returning_phase43_three_sixty_sources\b/.test(H.stripLeanCommentsAndStrings(own)),"Only generic raw theorem");
  ck("actual-head-case-split",own.includes("by_cases h5 : (Q 53).tail.headD 0=5"),"Same Q53");
  ck("actual-outlet-case-split",own.includes("by_cases h1 : exitCarry (Q 53).tail.tail.reverse 1=1"),"Same Q53 following suffix");
  ck("actual-following-bound",own.includes("List.mem_of_mem_tail (List.mem_reverse.mp hx)"),"Bound transported from the actual Q53 tail");
  ck("true-aligned-tail-inlet",own.includes("Q 56=(1+q)::N152CarrySeparation.NeutralRunInverse.aligned B 1 0"),"Forward inlet1");
  ck("head10-source-bound",own.includes("ffba_seven_seven_phase54_high_head 10 V (by decide) (by decide) hV"),"Exact private raw contract");
  ck("terminal4-full-equation-kept",dt("FiftyThreeFiveZeroTrace").includes("phase54Prefix ((10::V)++[2])=(10::B)++[4]"),"No terminal coefficient is used as a suffix head");
  ck("reduced-full-map-kept",dt("FiftyThreeFiveZeroTrace").includes("phase54Prefix (10::V)=10::B"),"Same V and B");
  ck("complete-length-kept",dt("FiftyThreeFiveZeroTrace").includes("B.length=V.length+1"),"Complete zip length");
  ck("all-three-nonempty-words",["T≠[]","V≠[]","B≠[]"].every(x=>dt("FiftyThreeFiveZeroTrace").includes(x)),"Ports and exact length prove these guards");
  ck("whole-phase56-60-maps-retained",["phase56Prefix (Q 56)=Q 57++[16]","phase58Prefix (Q 58)=Q 59++[10]","phase60Prefix (Q 60)=5::Q 61"].every(x=>ct("FiftySixSixtyTrace").includes(x)),"Full inherited maps");
  ck("universal-caller-no-k3-premise",ct("returning_phase56_sixty_head_rows").includes("(Q : Nat → List Nat) (h : ReturningLeftCap 0 Q) :")&&!ct("returning_phase56_sixty_head_rows").includes("hk3"),"Universal physical interface");
  ck("exact-three-universal-projections",["hfull.2.2.2.1","hfull.2.2.2.2.1","hfull.2.2.2.2.2"].every(x=>(own.split(x).length-1)>=2),"Fourth, fifth and sixth fields in both wrappers");
  for(const [file,expected] of [
    ["adopted_peers/parent338a_tail_review.json","9508b7c477f01ac8e9c7acb490ecd9f97cc06fc4db98b57247d3c8e184ed9fa5"],
    ["adopted_peers/parent338a_tail_readback.json","c08ce3223bb40ce9ecd56db1539fd7ddd98eb8de66e89c2da1a7f93c976eab59"],
    ["adopted_peers/fd37_full_peer.json","030a4f2ad3febbb628879d8349dda5cc4b79c7a68fc2ad90528f22c411e679d1"],
    ["adopted_peers/c4_full_peer.json","4cc851d3cc8850f300b090de3b20785751f87e5c3fc93bf591c17bced890e40e"],
    ["adopted_peers/f5b_full_peer.json","78901cd261a6a26f48436639eafa01c542163c8d65a4527afae8efa8dd8bdf07"]
  ])ck("prior-full-peer:"+file,H.sha256(I.author_files[file].text)===expected,expected);
  ck("late-status-does-not-promote-native",I.late_native_status.native_actions_by_reviewer===0&&I.late_native_status.review_effect.includes("unexecuted"),"Root-reported dependency failure recorded without original intake");
  return {schema:"p196-seven-seven-sixty-independent-data-review/v1",checks:checks.length,passed:checks.filter(x=>x.pass).length,all_pass:checks.every(x=>x.pass),failed:checks.filter(x=>!x.pass),results:checks,scope:"Source/API/header/identity data only. No Lean, kernel, proof query, scalar enumeration, native, Git, provider, archive, object, original-log or control action."};
}
