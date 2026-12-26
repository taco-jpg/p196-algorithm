function validate(packet,H){
  const checks=[];
  function check(name,pass){checks.push({name,pass:!!pass});if(!pass)throw Error("Validation failed: "+name);}
  const s=packet["RootEightPhaseThirtyThreeTwelvePreimage.lean"];
  const own=H.inspectLeanSource(s);
  const registry=JSON.parse(packet["registry.json"]);
  const api=JSON.parse(packet["api_contracts.json"]);
  const deps=JSON.parse(packet["dependency_bindings.json"]);
  const core=JSON.parse(packet["evidence/accepted548/core548.json"]);
  const original=JSON.parse(packet["evidence/accepted548/new_original_pass.json"]);
  const parentReview=JSON.parse(packet["adopted_parent_review/review.json"]);
  const parent=packet["support/RootEightPhaseThirtyThreeTwelveSources.lean"];
  check("source_sha256",H.sha256(s)==="1585e9600a9384974087d90c787d3196b584bd6b6f272ecd4b898b89bd9de3a4");
  check("source_bytes",H.utf8(s).length===13446);
  check("five_full_headers",Object.keys(own.declarations).length===5);
  check("three_public_audits",own.audits.length===3);
  check("sole_direct_import",JSON.stringify(own.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyThreeTwelveSources"]));
  check("complete_headers_exact",JSON.stringify(JSON.parse(packet["complete_headers.json"]))===JSON.stringify(own));
  check("registry_source",registry.source_sha256===H.sha256(s)&&registry.source_bytes===H.utf8(s).length);
  check("registry_imports",JSON.stringify(registry.imports)===JSON.stringify(own.imports));
  check("registry_endpoints",JSON.stringify(registry.endpoints.map(x=>x.name))===JSON.stringify(own.audits));
  for(const e of registry.endpoints)check("registry_full_header:"+e.name,own.declarations[e.name].header===e.header);
  check("core548_hash",H.sha256(packet["evidence/accepted548/core548.json"])==="8a52ac85f2fbb8e3bdcce8fa79230ce38113800165352553ceaac9bb704df7d9");
  check("core548_count",core.accepted_count===548&&core.pairs.length===548);
  const byModule=new Map(core.pairs.map(x=>[x.module,x]));
  check("new_source_not_preaccepted",!byModule.has(registry.module));
  check("fifteen_exact_support_tuples",api.accepted_source_tuples.length===15);
  for(const row of api.accepted_source_tuples){
    const t=packet[row.path],p=byModule.get(row.module);
    check("accepted_tuple:"+row.module,!!p&&p.source_sha256===row.source_sha256&&p.object_sha256===row.object_sha256&&JSON.stringify(p.imports)===JSON.stringify(row.imports));
    check("full_source_hash:"+row.path,H.sha256(t)===row.source_sha256);
    check("full_source_imports:"+row.path,JSON.stringify(H.inspectLeanSource(t).imports)===JSON.stringify(row.imports));
  }
  const direct=deps.direct_accepted_dependencies[0];
  check("direct_import_tuple",deps.direct_accepted_dependencies.length===1&&direct.module===own.imports[0]&&direct.source_sha256===H.sha256(parent)&&direct.object_sha256===original.object_sha256);
  check("parent_49c_source",H.sha256(parent)==="49c1b72810255d1bdca3384c32824b9c942e30850041e6e46573479a111f9169"&&H.utf8(parent).length===17575);
  check("parent_original_authority",original.status==="PASS_COMPILE_OFFICIAL_KERNEL_REPLAY_AND_THREE_IN_MODULE_AXIOM_AUDITS"&&original.source_sha256===direct.source_sha256&&original.receipt_sha256==="8283043688337016a572a7e149ea775ec62a2a75cd1f8f578bb2360641a640e7");
  check("parent_actual_execution_546",original.accepted_context.count===546&&original.accepted_context.accepted_compilations===0&&original.accepted_context.accepted_replays===0);
  check("parent_three_in_module_audits",Object.keys(original.axioms).length===3&&original.separate_imported_audit_claimed===false);
  check("adopted_parent_review_exact",H.sha256(packet["adopted_parent_review/review.json"])==="35d0ee254c682e005173c168a164ffc105a567e8fae0fc32bb0ea28640ee82f1");
  check("adopted_parent_review_150",parentReview.checks_passed===150&&parentReview.source_sha256===direct.source_sha256&&parentReview.proof_corrections.length===0);
  const visited=new Set();
  function walk(m){if(visited.has(m))return;visited.add(m);for(const i of (byModule.get(m)?.imports||[]))if(i.startsWith("P196."))walk(i);}
  walk(direct.module);
  for(const row of api.accepted_source_tuples)check("import_reachable:"+row.module,visited.has(row.module));
  check("nine_complete_supplier_headers",api.theorem_headers.length===9);
  for(const row of api.theorem_headers){
    const t=packet[row.path];check("supplier_header:"+row.name,H.sha256(t)===row.source_sha256&&H.inspectLeanSource(t).declarations[row.name]?.header===row.header);
  }
  check("sixteen_complete_definitions",api.definitions.length===16);
  for(const row of api.definitions)check("supplier_definition:"+row.marker,H.sha256(packet[row.path])===row.source_sha256&&packet[row.path].includes(row.text));
  function body(text,marker){const a=text.indexOf(marker);check("definition_present:"+marker,a>=0);const b=text.indexOf("\n\n",a);return text.slice(a,b<0?text.length:b).split(":=")[1].trim();}
  const oldBody=body(parent,"abbrev Phase33TwelveSourceTrace ");
  const newBody=body(s,"abbrev Phase33TwelvePreimageTrace ");
  check("complete_old_same_T_prefix",newBody.startsWith(oldBody+" ∧"));
  check("same_original_b_K_extracted_once",s.includes("obtain ⟨b,K,u,L,s,J,V,hTb,hK,hKne,_,_,_,_,_,_,hrows,_⟩ := hfull"));
  check("prior_witness_retained",s.includes("have hprior := hfull")&&s.includes("exact ⟨T,hQ33,hT,hTr,hTf,hprior,b,K,hTb,hK,hKne,"));
  check("raw_constructor_exact",s.includes("exact ⟨x,S,u,L,rfl,hS,hSne,hxdiv,hLword,hL,hLne,hUform,hSf,\n      hrows,hulow,hfull,hSK,hLK⟩"));
  const slices=[
    "open N76UniformCapAccounting PhaseThirtyTwoPrefix",
    "open PhaseThirtyThreeTwelveSources",
    "set_option autoImplicit false","set_option Elab.async false",
    "set_option maxRecDepth 10000","set_option maxHeartbeats 4000000",
    "(hxc : (x+d)/10=c)","(hq : q=(u+r)/10)",
    "have hnotneutral : ¬(x=9 ∧ d=1)","have hxdiv : x/10=c",
    "have hlin : u+20*c=2*x+d","have hune9 : u≠9",
    "have hulow : (u+c)/10=q","by_cases hsmall : u<10",
    "have hbu : b=u+8","have hbu : b=u-1",
    "have hlo : (8+9*c+1)/10=c","have hrd : (8+9*c+exitCarry (u::L).reverse 0)/10=c",
    "rw [hhiu] at hhi","rw [hreverse,hhi]",
    "(hmap : phase32Prefix U=(12::b::K)++[16])",
    "(hb : b=9 ∨ b=10 ∨ b=14) (hKne : K≠[])",
    "cases T with","have hUlen : U.length=1",
    "let d := exitCarry S.reverse 0",
    "let L := N152CarrySeparation.NeutralRunInverse.aligned S (x/10) 0",
    "let q := exitCarry (u::L).reverse 0",
    "have hSf : exitCarry S c=0",
    "have hfull : phase32AfterSecond L u q=K++[16]",
    "have hSK : S.length=K.length","have hLK : L.length=K.length",
    "exact hKne (List.length_eq_zero_iff.mp hz)",
    "let c := exitCarry R.reverse 0",
    "have hp := phase32_twelve_second_sources a c b R (Q 32) K",
    "hac hR h32 hRf rfl hUword hmap hb hKne"
  ];
  for(const x of slices)check("proof_slice:"+x,s.includes(x));
  const before=packet["history/unexecuted_author_draft_349a.lean.txt"];
  const normalized=before.replaceAll("Nat.reduceMul","Nat.mul_zero,Nat.mul_one").replace(
    "  have hmx : x%10+10*c=x := by\n    have hh := Nat.mod_add_div x 10\n    simpa only [hxdiv] using hh\n  have hmxd : (x+d)%10+10*c=x+d := by\n    have hh := Nat.mod_add_div (x+d) 10\n    simpa only [hxc] using hh",
    "  have hmx : x%10+10*c=x := by omega\n  have hmxd : (x+d)%10+10*c=x+d := by omega");
  check("unexecuted_preflight_exact_delta",normalized===s);
  const oldIns=H.inspectLeanSource(before);
  check("preflight_all_headers_unchanged",JSON.stringify(Object.entries(oldIns.declarations).map(([n,d])=>[n,d.header]))===JSON.stringify(Object.entries(own.declarations).map(([n,d])=>[n,d.header])));
  check("preflight_imports_audits_unchanged",JSON.stringify(oldIns.imports)===JSON.stringify(own.imports)&&JSON.stringify(oldIns.audits)===JSON.stringify(own.audits));
  check("no_proof_placeholder",!(/\b(sorry|admit|axiom)\b/.test(s.replace(/#print axioms/g,""))));
  check("no_by_contra",!s.includes("by_contra"));
  check("no_unconfirmed_simp_procedure",!s.includes("Nat.reduceEq")&&!s.includes("Nat.reduceMul"));
  check("new_native_pending",registry.native_status==="PENDING"&&deps.native_calls_by_author===0);
  return {schema:"p196-source-data-checks/v1",status:"PASS",check_count:checks.length,checks,scope:"Pure source/hash/API/context checks. No Lean elaboration, proof execution, source census, or accepted-object operation."};
}
