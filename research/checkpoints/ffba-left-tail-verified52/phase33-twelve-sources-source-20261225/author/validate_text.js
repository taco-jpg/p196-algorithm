function validate(packet, H) {
  const checks=[];
  const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name)};
  const src=packet["RootEightPhaseThirtyThreeTwelveSources.lean"];
  const record=JSON.parse(packet["source_record.json"]);
  const own=H.inspectLeanSource(src);
  const frozen=JSON.parse(packet["complete_headers.json"]);
  const registry=JSON.parse(packet["registry.json"]);
  const api=JSON.parse(packet["api_contracts.json"]);
  const deps=JSON.parse(packet["dependency_bindings.json"]);
  const core=JSON.parse(packet["evidence/accepted537/core537.json"]);
  ck("source_sha256",H.sha256(src)===record.source_sha256,record.source_sha256);
  ck("source_utf8_bytes",H.utf8(src).length===record.source_utf8_bytes,record.source_utf8_bytes);
  ck("own_headers_six",Object.keys(own.declarations).length===6,6);
  ck("own_audits_three",own.audits.length===3,3);
  ck("headers_full_exact",JSON.stringify(own)===JSON.stringify(frozen));
  ck("imports_two_accepted",JSON.stringify(own.imports)===JSON.stringify(record.imports)&&own.imports.length===2);
  ck("namespace_accounting_open",src.includes("open N76UniformCapAccounting PhaseThirtyTwoPrefix PhaseEighteenPrefix"));
  for(const [name,d] of Object.entries(own.declarations)) ck("own_header:"+name,d.header===frozen.declarations[name].header);
  for(const e of registry.endpoints) ck("registry_full_header:"+e.name,own.declarations[e.name]?.header===e.header);
  ck("no_unproved_placeholder",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b)/.test(src));
  ck("no_by_contra",!src.includes("by_contra"));
  ck("no_simplifier_procedure_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(src));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
    ck("option:"+option,src.includes(option));
  ck("accepted537_count",core.accepted_count===537&&core.pairs.length===537);
  ck("accepted537_core_hash",H.sha256(packet["evidence/accepted537/core537.json"])===deps.accepted_context.core_sha256);
  for(const rec of deps.support_records){
    ck("support_hash:"+rec.path,H.sha256(packet[rec.path])===(rec.sha256??rec.source_sha256));
    ck("support_size:"+rec.path,H.utf8(packet[rec.path]).length===rec.utf8_bytes);
  }
  for(const p of api.accepted_source_tuples){
    const row=core.pairs.find(x=>x.module===p.module);
    ck("accepted_tuple:"+p.module,!!row&&row.source_sha256===p.source_sha256&&row.object_sha256===p.object_sha256&&JSON.stringify(row.imports)===JSON.stringify(p.imports));
    ck("accepted_source:"+p.path,H.sha256(packet[p.path])===p.source_sha256);
    ck("accepted_imports:"+p.path,JSON.stringify(H.inspectLeanSource(packet[p.path]).imports)===JSON.stringify(p.imports));
  }
  for(const p of deps.direct_imports)ck("direct_tuple:"+p.module,own.imports.includes(p.module)&&core.pairs.some(r=>JSON.stringify(r)===JSON.stringify(p)));
  for(const a of api.theorem_headers){
    const header=H.inspectLeanSource(packet[a.path]).declarations[a.name]?.header;
    ck("exact_api_header:"+a.name,header===a.header);
  }
  for(const d of api.definitions)ck("exact_definition:"+d.marker,packet[d.path].includes(d.text));
  for(const slice of [
    "(b=9 ∧ c=1 ∧ u=0 ∧ s=5 ∧ q=0)",
    "(b=10 ∧ c=0 ∧ u=1 ∧ s=6 ∧ q=0)",
    "(b=14 ∧ c=1 ∧ u=10 ∧ s=6 ∧ q=1)",
    "phase34AfterFive (u::L)=(s::J)++[10]",
    "phase36AfterFourteen M=V++[4]",
    "L=N152CarrySeparation.NeutralRunInverse.aligned K ((b+1)/10) 1",
    "exitCarry K 1=1 ∧ exitCarry J 0=1",
    "V.headD 0=2*s+exitCarry J.reverse 1-4",
    "6≤V.headD 0 ∧ V.headD 0≤9 ∧ exitCarry V.reverse 0=0",
    "(V.headD 0=9 → exitCarry V.tail.reverse 0=0)",
    "J.length=K.length ∧ V.tail.length=J.length",
    "have hsingle : phase34Prefix [5]=[7,10] := rfl",
    "have hJne : J≠[]", "have hKne : K≠[]", "have hNne : N≠[]",
    "rw [hr,hhi]",
    "rw [hMr]",
    "PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TwelveSourceTrace Q",
    "hT h34 h35 h36 h37 hTr hTf hDword hm34 hports.2.1 hports.2.2",
    "hc35 hrow36 hm36 hh37 hr37"
  ])ck("required_source_slice:"+slice,src.includes(slice));
  ck("own_native_pending",record.status==="SOURCE_ONLY_NATIVE_COMPILATION_REPLAY_AND_AXIOM_AUDIT_EXECUTION_PENDING"&&!record.selected_in_active_cohort);
  ck("zero_runtime_actions",Object.values(deps.actions).every(x=>x===0));
  return {schema:"p196-source-text-data-validation/v1",status:"PASS_TEXT_HASH_API_AND_TRANSPORT_ONLY",count:checks.length,checks,native_execution:false,mathematical_proof_execution:false};
}
