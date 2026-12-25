function validateIndependentTerminalPair(input, sha, utf8Bytes) {
  const checks=[];
  const check=(name,ok)=>{checks.push({name,passed:!!ok});if(!ok)throw Error(name);};
  const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const get=p=>{const f=input.files.find(r=>r.path===p);if(!f)throw Error("Missing "+p);return f.content;};
  check("actual_source_commit",input.source_commit==="be14f4e69d9edf52fe32c8ac17c90df1c700707e");
  check("full_source_packet16",input.files.length===16&&new Set(input.files.map(x=>x.path)).size===16);
  for(const f of input.files){
    check("content_sha:"+f.path,sha(f.content)===f.sha256);
    check("utf8_bytes:"+f.path,utf8Bytes(f.content)===f.bytes);
    check("git_blob_identity:"+f.path,/^[0-9a-f]{40}$/.test(f.git_blob));
  }
  const manifest=JSON.parse(get("manifest.json")),reg=JSON.parse(get("endpoint_registry.json")).PhaseTwentyNineThirtyOneTerminals;
  const statements=JSON.parse(get("endpoint_statements.json")),binding=JSON.parse(get("dependency_bindings.json"));
  check("source_only_outside28",manifest.outside_completion28===true&&manifest.status==="SOURCE_COMPLETE_INDEPENDENT_REVIEW_AND_PROOF_PENDING");
  check("scope_two_modules_four_endpoints",manifest.module_count===2&&manifest.endpoint_count===4&&reg.modules.length===2&&reg.endpoints.length===4);
  check("exact_core417",input.core.sha256==="7ed8122b101ee12f2a504d6abf3ce4144f3194ac23ce1d714577052116246172"&&input.core.pairs.length===417);
  const targets=[];
  for(const m of manifest.modules){
    const s=get(m.source_path),hs=[...s.matchAll(/^theorem ([A-Za-z_][A-Za-z_0-9']*)[\s\S]*? := by/gm)];
    check("source_pin:"+m.module,sha(s)===m.source_sha256&&utf8Bytes(s)===m.source_utf8_bytes);
    check("imports:"+m.module,equal(s.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),m.imports));
    check("exact_endpoints:"+m.module,equal(hs.map(h=>"UniformCapLeftTailDynamics."+h[1]),m.endpoints));
    check("source_not_previously_accepted:"+m.module,!input.core.pairs.some(p=>p.module===m.module));
    check("fixed_namespace_options:"+m.module,s.includes("namespace UniformCapLeftTailDynamics\n")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
    const code=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    check("no_untrusted_or_unavailable_proof_forms:"+m.module,!/\bsorry\b|\badmit\b|\bnative_decide\b|^\s*(axiom|unsafe)\b|\bconv_lhs\b|\bby_contra\b|\bnorm_num\b/m.test(code));
    for(const h of hs){
      const ep="UniformCapLeftTailDynamics."+h[1],header=h[0].slice(0,-" := by".length);
      check("header_registry:"+ep,statements[ep]===header&&reg.endpoint_modules[ep]===m.module&&reg.endpoints.includes(ep));
      check("axiom_inventory_endpoint:"+ep,s.includes("#print axioms "+h[1]+"\n"));
      targets.push({module:m.module,endpoint:ep,header});
    }
  }
  check("all_registry_endpoints_exact",equal(targets.map(x=>x.endpoint),reg.endpoints));
  check("dependency_manifest_matches_bindings",equal(manifest.dependencies,binding.direct_dependencies));
  for(const d of manifest.dependencies){
    const s=get("api_sources/"+d.module.split(".").pop()+".lean");
    check("direct_api_source:"+d.module,sha(s)===d.source_sha256);
    const old=input.core.pairs.find(p=>p.module===d.module);
    check("dependency_acceptance_boundary:"+d.module,old?old.source_sha256===d.source_sha256:d.status==="REVIEWED_SOURCE_OWN_PROOF_PENDING");
  }
  for(const d of binding.api_source_snapshots){
    const s=get("api_sources/"+d.path);
    check("bundled_api_pin:"+d.path,sha(s)===d.sha256&&utf8Bytes(s)===d.utf8_bytes);
  }
  check("supplemental_phase30_definition_pin",sha(input.supplement.content)===input.supplement.sha256&&utf8Bytes(input.supplement.content)===input.supplement.bytes);
  check("supplement_accepted_source",input.core.pairs.some(p=>p.module==="P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyEightPrefix"&&p.source_sha256===input.supplement.sha256));
  for(const [key,p] of Object.entries(input.adopted))check("adopted_review_pin:"+key,sha(p.content)===p.sha256);
  const raw=get("RootEightPhaseThirtyOneTerminalEdges.lean"),physical=get("RootEightPhaseThirtyOneTerminal.lean");
  check("source_inlet0_distinct_shifted_inlet1",raw.includes("(hcA : exitCarry A 0=0)")&&raw.includes("(hcA : exitCarry A 0=1)")&&raw.includes("phase14_shifted_last U 1 0")&&raw.includes("phase14_shifted_last D 1 0"));
  check("complete_terminal16_and_consumed6",raw.includes("(hmap : phase32Prefix U=Z++[16])")&&raw.includes("(hmap : phase30Prefix D=6::Z)")&&raw.includes("(hZne : Z≠[])"));
  check("actual_preceding_source_exits",raw.includes("exitCarry A.dropLast 0")&&!raw.includes("(b : Nat)"));
  check("same_Q_trace_projections",physical.includes("⟨h31b,hc31,_,hrow32,h32b,hm32,_⟩")&&physical.includes("⟨_,_,_,_,_,_,_,h29b,hrow30,hc29,_,h30b,hm30,_⟩"));
  check("returning_namespace_local_open",physical.includes("open N76UniformCapAccounting"));
  check("full_both_traces_preserved",physical.includes("PhaseTwentySevenThirtyOneTrace Q (Q 27) ∧\n      PhaseThirtyOneThirtyEightTrace Q ∧ Q 29≠[] ∧ Q 31≠[]"));
  check("expected_four_correlated_rows",equal(manifest.states,[[10,1,4,0],[12,1,8,1],[15,0,4,0],[17,0,8,1]]));
  return {schema:"p196-phase29-thirty-one-terminal-independent-data-validation/v1",status:"PASS_SOURCE_HASH_HEADER_AND_API_BINDINGS",execution_context:"CLOUD_V8_TEXT_ONLY",check_count:checks.length,checks,source_packet_files:16,modules:2,endpoints:4,accepted_context_pairs:417,compiler_calls:0,checker_calls:0,numeric_queries:0,object_byte_reads:0,adapter_imports:0,prepare_calls:0,read_intake_calls:0,native_calls:0,proof_acceptance:"PENDING",endpoints_bound:targets};
}
