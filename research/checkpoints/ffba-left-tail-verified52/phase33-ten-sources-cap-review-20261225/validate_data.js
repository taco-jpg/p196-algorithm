function validate(author, api, contracts, binding, helpers) {
  const {sha256,utf8,inspectLeanSource}=helpers;
  const checks=[];
  const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const name="RootEightPhaseThirtyThreeTenSources.lean";
  const source=author[name], old=author["history/initial_source.lean"];
  const current=inspectLeanSource(source), previous=inspectLeanSource(old);
  check("source_sha256",sha256(source)==="90c65e916e3862f787da59f54f2f729425895352209613e8d690761b274814ce");
  check("source_utf8_bytes",utf8(source).length===10649);
  check("initial_source_sha256",sha256(old)==="22ce6851c5b045f93c42d6df2e7019923b333daff02e9a88bf73dcc04bc97c93");
  const before="have hm : (0+r)%10=r := Nat.mod_eq_of_lt (by omega)";
  const after="have hm : (0+r)%10=r := by omega";
  check("single_preflight_site",old.split(before).length===2&&source.split(after).length===2);
  check("exact_preflight_inverse",source.replace(after,before)===old);
  check("imports_unchanged",JSON.stringify(current.imports)===JSON.stringify(previous.imports));
  check("audits_unchanged",JSON.stringify(current.audits)===JSON.stringify(previous.audits));
  check("two_direct_imports",current.imports.length===2);
  check("three_public_audits",current.audits.length===3);
  check("five_complete_declarations",Object.keys(current.declarations).length===5);
  const declared=JSON.parse(author["complete_headers.json"]);
  for(const [key,d] of Object.entries(current.declarations)){
    check("header_preserved:"+key,d.header===previous.declarations[key].header);
    check("header_artifact:"+key,declared.headers[key.split(".").at(-1)]===d.header);
  }
  check("audit_artifact",JSON.stringify(current.audits.map(x=>x.split(".").at(-1)))===JSON.stringify(declared.audit_endpoints));
  const opts=s=>s.split("\n").filter(x=>x.startsWith("set_option "));
  check("options_unchanged",JSON.stringify(opts(source))===JSON.stringify(opts(old)));
  check("native_shortcuts_absent",!/(?:\bsorry\b|\badmit\b|\bnative_decide\b|\brun_tac\b|\bevalTactic\b)/.test(source));
  check("classical_tactic_not_added",!source.includes("by_contra"));
  check("no_reduction_procedure_rewrite",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/.test(source));
  const manifest=JSON.parse(author["manifest.json"]);
  check("manifest_payload_count",manifest.files.length===9);
  for(const row of manifest.files){
    check("manifest_hash:"+row.path,sha256(author[row.path])===row.sha256);
    check("manifest_size:"+row.path,utf8(author[row.path]).length===row.bytes);
  }
  check("exact_author_scope",Object.keys(author).length===10&&binding.actual_tree_leaves.length===10);
  for(const row of binding.content_readbacks){
    const e=binding.actual_tree_leaves.find(e=>e.path===row.path);
    check("actual_tree_blob:"+row.path,!!e&&e.sha===row.git_blob&&e.mode==="100644"&&e.size===row.utf8_bytes);
    check("actual_content_hash:"+row.path,sha256(author[row.path])===row.sha256);
    check("actual_content_size:"+row.path,utf8(author[row.path]).length===row.utf8_bytes);
  }
  check("actual_commit",binding.commit==="785d4e84bf62553d8613868e47786cedab342b8f");
  check("actual_tree",binding.tree==="a22d64b1036279bce4a45b25bafaab231c71627f");
  check("ordered_parents",JSON.stringify(binding.parents)===JSON.stringify(["671e23c0c8acd605bd943925f09c339bfaaab24d","d794532c4238c2fbb372dbb64ae5870a1e797edf"]));
  const core=JSON.parse(api["evidence/accepted537/core537.json"]);
  check("historical_core_count",core.accepted_count===537&&core.pairs.length===537);
  check("historical_core_hash",sha256(api["evidence/accepted537/core537.json"])==="71f31c3be90f4a9e9c4c52ae0c5b4ca1f4b06f83eb46ce4e41072c7dab35ad5a");
  for(const row of binding.api_content_records){
    check("api_hash:"+row.path,sha256(api[row.path])===row.sha256);
    check("api_size:"+row.path,utf8(api[row.path]).length===row.utf8_bytes);
  }
  for(const row of contracts.accepted_source_tuples){
    const found=core.pairs.find(p=>p.module===row.module);
    check("accepted_source:"+row.module,!!found&&found.source_sha256===row.source_sha256&&sha256(api[row.path])===row.source_sha256);
    check("accepted_object_identity:"+row.module,found.object_sha256===row.object_sha256);
    check("accepted_imports:"+row.module,JSON.stringify(inspectLeanSource(api[row.path]).imports)===JSON.stringify(row.imports));
  }
  const known=new Map(core.pairs.map(p=>[p.module,p]));
  const reachable=new Set(); const pending=[...current.imports];
  while(pending.length){const mod=pending.pop();if(reachable.has(mod))continue;reachable.add(mod);for(const dep of known.get(mod)?.imports||[])pending.push(dep);}
  for(const row of contracts.accepted_source_tuples)check("actual_import_reachability:"+row.module,reachable.has(row.module));
  const deps=JSON.parse(author["dependency_bindings.json"]);
  check("author_current_count_preserved",deps.accepted_count===543);
  for(const row of deps.direct_imports){
    const accepted=core.pairs.find(p=>p.module===row.module);
    check("direct_tuple_stable:"+row.module,JSON.stringify(row)===JSON.stringify(accepted));
  }
  for(const c of contracts.theorem_headers){
    check("complete_API_header:"+c.name,inspectLeanSource(api[c.path]).declarations[c.name]?.header===c.header&&sha256(api[c.path])===c.source_sha256);
  }
  for(const c of contracts.definitions){
    check("complete_definition:"+c.marker,api[c.path].includes(c.text)&&sha256(api[c.path])===c.source_sha256);
  }
  check("real_source_outlet",source.includes("(b+c)/10=0")&&source.includes("c := exitCarry S.reverse 1"));
  check("real_output_outlet",source.includes("(v+g)/10=1")&&source.includes("g := exitCarry W.reverse 1"));
  check("true_low_inlet",source.includes("aligned S ((b+1)/10) 1")&&source.includes("digits L (u/10)"));
  check("whole_terminal_equation",source.includes("phase34AfterSecond L u=W++[10]"));
  check("complete_short_boundary",source.includes("have hRsingle : R=[14]")&&source.includes("List.getLastD_concat"));
  check("two_nonempty_suffixes",source.includes("S≠[]")&&source.includes("W≠[]")&&source.includes("W.length=S.length"));
  check("same_full_trace_retained",source.includes("PhaseThirtyOneThirtyEightTrace Q ∧ Phase33TenSourceTrace Q"));
  check("no_earlier_witness_selection",!source.includes("returning_phase12_two_")&&!source.includes("∃ B"));
  check("head9_theorem_not_imported",!current.imports.some(x=>x.includes("ThirtyThreeNineExclusion")));
  return {schema:"p196-phase33-ten-cap-data-validation/v1",status:"PASS",checks_passed:checks.length,checks,execution_context:"CLOUD_V8_TEXT_HASH_AND_METADATA_ONLY",compiler_calls:0,proof_calls:0,object_reads:0,accepted_replays:0};
}
