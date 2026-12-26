function validateHead12LateSource(H, files, input) {
  const checks=[];
  const ck=(id,ok)=>{if(!ok)throw Error(id);checks.push({id,status:"PASS"});};
  const read=p=>{ck("file_exists:"+p,typeof files[p]==="string");return files[p];};
  const source=read(input.source_path);
  const registry=JSON.parse(read(input.registry_path));
  const deps=JSON.parse(read(input.dependencies_path));
  const api=JSON.parse(read(input.api_path));
  const coreText=read(input.core_path),core=JSON.parse(coreText);
  ck("source_hash",H.sha256(source)===input.source_sha256);
  ck("source_bytes",H.utf8(source).length===input.source_utf8_bytes);
  ck("registry_hash",registry.source_sha256===input.source_sha256);
  ck("registry_bytes",registry.source_utf8_bytes===input.source_utf8_bytes);
  ck("accepted_core_hash",H.sha256(coreText)===input.core_sha256);
  ck("accepted_count",core.accepted_count===555&&core.pairs.length===555);
  ck("source_only",registry.own_native_status==="PENDING"&&registry.selected_for_any_active_cohort===false);
  const si=H.inspectLeanSource(source);
  ck("two_imports",si.imports.length===2);
  ck("exact_import_rows",JSON.stringify(si.imports)===JSON.stringify(registry.imports));
  ck("three_audits",si.audits.length===3&&JSON.stringify(si.audits)===JSON.stringify(registry.public_endpoints));
  ck("twelve_headers",Object.keys(si.declarations).length===12);
  for(const [name,v]of Object.entries(api.subject_headers)) {
    ck("subject_header:"+name,si.declarations[name]?.header===v.header);
  }
  ck("direct_count",deps.direct_imports.length===2);
  for(const t of deps.direct_imports) {
    const actual=core.pairs.find(x=>x.module===t.module);
    ck("direct_tuple:"+t.module,JSON.stringify(t)===JSON.stringify(actual));
    ck("selected_import:"+t.module,si.imports.includes(t.module));
  }
  ck("support_count",deps.accepted_supports.length===21);
  for(const r of deps.accepted_supports) {
    const text=read(input.support_paths[r.module]);
    const actual=core.pairs.find(x=>x.module===r.module);
    ck("support_hash:"+r.module,H.sha256(text)===r.source_sha256);
    ck("support_bytes:"+r.module,H.utf8(text).length===r.source_utf8_bytes);
    ck("support_tuple:"+r.module,JSON.stringify(r.accepted_tuple)===JSON.stringify(actual));
    const imports=Array.from(text.matchAll(/^import (.+)$/gm),m=>m[1].trim());
    ck("support_imports:"+r.module,JSON.stringify(imports)===JSON.stringify(actual.imports));
  }
  ck("all_supplier_contracts",api.suppliers.length===26);
  for(const a of api.suppliers) {
    const text=files[input.support_paths[a.module]];
    ck("supplier_complete_text:"+a.name,text.includes(a.text));
    ck("supplier_exact_source:"+a.name,H.sha256(text)===a.source_sha256);
  }
  for(const [name,text]of Object.entries(api.own_definitions)) ck("own_definition:"+name,source.includes(text));
  const required=[
    "open N76UniformCapAccounting",
    "open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge",
    "private theorem twelve_late_scalar",
    "have hresult :",
    "by_cases hdlt : d<10",
    "have hdne9 : d≠9",
    "have hl38 : L.length=R.length+1",
    "terminal_length D A 1 1 4 7 10 hm40",
    "terminal_length B C 0 0 2 5 4 hm42",
    "terminal_head E Z 1 0 8 4 16",
    "prefix_head R L 1 0 8 7",
    "aligned_head T R 0 0",
    "aligned_head L D 0 1",
    "aligned_head A B 1 1",
    "aligned_head C E 0 0",
    "have hsame : V0=V := (List.cons.inj (h37old.symm.trans h37)).2",
    "have hkeep := hprior",
    "have hpreKeep := hpre",
    "have hcoupled :",
    "exact ⟨hkeep.1,hkeep.2.1,hkeep.2.2.1,hkeep.2.2.2,hpreKeep,hnew⟩",
    "exact (returning_phase33_twelve_heads_through_fortyfive Q h h12).2.2.2.2.2.1"
  ];
  for(const s of required)ck("source_contract:"+s,source.includes(s));
  ck("no_unproved_source",!/\b(sorry|admit)\b|^\s*(axiom|unsafe)\s/m.test(source));
  ck("no_native_prover",!source.includes("native_decide")&&!source.includes("by_contra"));
  const oldParent="PhaseThirtyOneThirtyEightTrace Q ∧\n      PhaseThirtySevenFortyTerminalTrace Q ∧ FortyHeadTrace Q ∧\n      FortyOneFortyFiveTrace Q";
  const physical=Object.entries(si.declarations).find(([n])=>n.endsWith(".returning_phase33_twelve_heads_through_fortyfive"))[1].header;
  ck("literal_complete_parent_prefix",physical.includes(oldParent));
  ck("full_preimage_retained",physical.includes("FortyOneFortyFiveTrace Q ∧ Phase33TwelvePreimageTrace Q ∧"));
  ck("compact_literal_same_word",Object.entries(si.declarations).find(([n])=>n.endsWith(".returning_phase33_twelve_phase37_following_reverse_zero"))[1].header.endsWith("exitCarry (Q 37).tail.tail.reverse 0=0 :="));
  return {schema:"p196-source-static-validation-report/v1",status:"PASS",checks_passed:checks.length,checks,
    execution_context:"CLOUD_V8_TEXT_HASH_API_METADATA_ONLY",
    mathematical_proof_execution:false,compiler_calls:0,object_reads:0,proof_calls:0};
}
