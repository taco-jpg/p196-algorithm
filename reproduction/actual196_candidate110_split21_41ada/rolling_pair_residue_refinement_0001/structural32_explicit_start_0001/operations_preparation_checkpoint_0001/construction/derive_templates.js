function buildStructural32Templates(donor, current, H) {
  const old = JSON.parse(donor["metadata/current_construction_config.json"].raw);
  const oldPlan = JSON.parse(donor["plan.json"].raw);
  const paths = [
    "compile_source/harness/compile_new_module.py", "install_new_source.py",
    "restore_inputs.py", "run_first_compile.py", "official/run_same_object.py",
    "official/replay_owned_module.py", "print_retained_diagnostics.py",
    "owned_decoder/decode_owned_original.js", "workflow.yml.draft"
  ];
  const result = {}, derivations = [];
  for (const path of paths) {
    const before = donor[path].raw;
    let raw = before;
    const operations = [];
    function replaceLiteral(from, to, label) {
      if (from === to || !raw.includes(from)) return;
      const count = raw.split(from).length - 1;
      const original = raw;
      raw = raw.split(from).join(to);
      const positions=[]; let at=original.indexOf(from), ordinal=0;
      while(at>=0){positions.push(at+ordinal*(to.length-from.length));ordinal++;at=original.indexOf(from,at+from.length);}
      operations.push({label,from,to,count,result_offsets:positions,before:H.pinText(original),after:H.pinText(raw)});
    }
    function replaceMatches(re, transform, label) {
      const matches = [...raw.matchAll(re)];
      const values = new Map();
      for (const m of matches) values.set(m[0], transform(m));
      for (const [from,to] of values) replaceLiteral(from,to,label);
    }
    const common = [
      [old.decoder_function,current.decoder_function,"new owned decoder name"],
      [old.package,current.package,"new hosted package"],
      [old.source_prefix,current.source_prefix,"exact seven-file source parent"],
      [old.workflow_path,current.workflow_path,"distinct inert workflow path"],
      [old.branch,current.branch,"distinct prospective branch"],
      [old.staging,current.staging,"distinct bounded staging root"],
      [old.runtime,current.runtime,"distinct owned runtime root"],
      ["p196-rolling-pair-residue-memory-0001-elaboration-repair1",
       "p196-rolling-pair-residue-memory32-0001-first-compile","schema and protocol namespace"],
      ["ROLLING_PAIR_RESIDUE_MEMORY_0001_REPAIR1",
       "ROLLING_PAIR_RESIDUE_MEMORY32_0001","new current operations statuses"],
      [old.source_API_status,current.source_API_status,"genuine current source API status"],
      [old.source_commit,current.source_commit,"exact current source commit"],
      [old.source.sha256,current.source.sha256,"exact current source digest"],
      [old.name,current.name,"current target name"],
      ["BOUND_13_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
       "BOUND_14_FULL_IMPORTS_FIRST_COMPILE_AND_SAME_OBJECT_OFFICIAL_PENDING_ACTIVATION",
       "future fourteen-FULL gate; not current acceptance"],
      ["UNCOMPILED_SINGLE_SITE_ELABORATION_REPAIR",current.source_status,"actual current source status"]
    ];
    for (const [from,to,label] of common) replaceLiteral(from,to,label);
    replaceLiteral(JSON.stringify(old.endpoints),JSON.stringify(current.endpoints.map(x=>x.split(".").pop())),"exact seven-endpoint order");
    replaceLiteral('["run_erasure", "acceptance_iff", "last_two_from_start", "current_aliases_separated", "original196_invariant_lifts"]',
      JSON.stringify(current.endpoints.map(x=>x.split(".").pop())),"exact seven-endpoint literal");
    for (const [a,b] of [["five endpoints","seven endpoints"],["five-endpoint","seven-endpoint"],["five endpoint","seven endpoint"],["five exact endpoints","seven exact endpoints"]])replaceLiteral(a,b,"descriptive endpoint count");
    for (const [a,b] of [["SOURCE_BYTES = 6568","SOURCE_BYTES = 9311"],["== 6568","== 9311"],[", 6568)",", 9311)"]])replaceLiteral(a,b,"current target UTF8 size");
    replaceMatches(/(\[(?:'|")(?:accepted_dependencies|required_dependencies|accepted_dependency_modules|required_dependency_modules|dependency_count)(?:'|")\]\s*(?:==|!=)\s*)13\b/g,m=>m[1]+"14","prospective exact fourteen accepted imports");
    replaceMatches(/((?:'|")(?:accepted_dependencies|accepted_dependency_modules)(?:'|"):\s*)13\b/g,m=>m[1]+"14","reported fourteen accepted imports");
    replaceMatches(/(\[(?:'|")(?:target_closure|target_closure_modules|prospective_total_module_closure|complete_closure_count|complete_target_closure)(?:'|")\]\s*(?:==|!=)\s*)14\b/g,m=>m[1]+"15","prospective additive fifteen-module closure");
    replaceMatches(/(\[(?:'|")(?:endpoint_count|fresh_endpoint_audits)(?:'|")\]\s*==\s*)5\b/g,m=>m[1]+"7","exact current endpoint scalar");
    replaceMatches(/((?:'|")(?:fresh_endpoint_audits|target_axiom_print_commands)(?:'|"):\s*)5\b/g,m=>m[1]+"7","receipt endpoint scalar");
    replaceLiteral("fresh_endpoint_audits=5","fresh_endpoint_audits=7","invocation keyword endpoint scalar");
    for (const [a,b] of [["len(imported) == 13","len(imported) == 14"],["len(inventory['modules']) == 13","len(inventory['modules']) == 14"],["len(new_closure) == 14","len(new_closure) == 15"],["len(closure) == 14","len(closure) == 15"]])replaceLiteral(a,b,"exact current graph cardinality");
    replaceLiteral("Actual13-pair accepted Core dependency inventory","Actual14-pair accepted dependency inventory","current dependency description");
    replaceLiteral("Exactly the accepted 13 imports and additive 14-module closure","Exactly the accepted 14 imports and additive 15-module closure","current closure description");
    if(path==="run_first_compile.py")replaceLiteral('["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]',JSON.stringify([current.direct_import]),"exact new direct generic16 import");
    replaceLiteral("data[\"accepted_dependency_modules\"]!=13","data[\"accepted_dependency_modules\"]!=14","harness accepted import scalar");
    replaceLiteral("len(rows)!=26","len(rows)!=28","harness two files per fourteen pairs");
    replaceLiteral("len({row[\"path\"] for row in rows})!=26","len({row[\"path\"] for row in rows})!=28","harness unique pair paths");
    const tokens = [
      [oldPlan.requirements_sha256,"__STRUCTURAL32_REQUIREMENTS_SHA256__","future exact requirements digest"],
      [oldPlan.checkout_payload_index_sha256,"__STRUCTURAL32_CHECKOUT_INDEX_SHA256__","future exact checkout index digest"],
      [oldPlan.checkout_payload_tree,"__STRUCTURAL32_CHECKOUT_TREE_GIT_SHA1__","future exact checkout tree identity"],
      [oldPlan.compile_contract_sha256,"__STRUCTURAL32_COMPILE_CONTRACT_SHA256__","future exact compile contract digest"],
      [oldPlan.execution_inputs_sha256,"__STRUCTURAL32_EXECUTION_INPUTS_SHA256__","future exact protection inputs digest"],
      [oldPlan.accepted_import_receipt_sha256,"__STRUCTURAL32_ACCEPTED_IMPORTS_SHA256__","future exact accepted pair receipt digest"],
      [H.pinText(donor["plan.json"].raw).sha256,"__STRUCTURAL32_PLAN_SHA256__","future finalized plan digest"]
    ];
    for(const [a,b,label]of tokens)replaceLiteral(a,b,label);
    replaceLiteral("CHECKOUT_INDEX_BYTES = 4643","CHECKOUT_INDEX_BYTES = __STRUCTURAL32_CHECKOUT_INDEX_BYTES__","future exact checkout index bytes");
    replaceLiteral("int('35')","int('__STRUCTURAL32_RESTORATION_PATH_COUNT__')","future exact restoration path count");
    if(path==="restore_inputs.py"){
      replaceLiteral("len(contents) == int('__STRUCTURAL32_RESTORATION_PATH_COUNT__')","len(contents) == int('__STRUCTURAL32_DISTINCT_PAYLOAD_COUNT__')","distinct payload count has its own slot");
      replaceLiteral("len(index['entries']) == 20","len(index['entries']) == __STRUCTURAL32_CHECKOUT_PAYLOAD_COUNT__","future checkout count");
      replaceLiteral("index['entry_count'] == 20","index['entry_count'] == __STRUCTURAL32_CHECKOUT_PAYLOAD_COUNT__","future checkout entry count");
      replaceLiteral("index['total_payload_bytes'] == 1239898","index['total_payload_bytes'] == __STRUCTURAL32_CHECKOUT_TOTAL_BYTES__","future checkout exact total bytes");
      replaceLiteral("index['maximum_payload_bytes'] == 800836","index['maximum_payload_bytes'] == __STRUCTURAL32_CHECKOUT_MAXIMUM_BYTES__","future checkout exact maximum bytes");
    }
    replaceLiteral("contract['protected_paths']==35","contract['protected_paths']==__STRUCTURAL32_RESTORATION_PATH_COUNT__","installer exact protection count");
    replaceLiteral("len(rows)!=35","len(rows)!=__STRUCTURAL32_RESTORATION_PATH_COUNT__","harness exact protection count");
    replaceLiteral("len({row[\"path\"] for row in rows})!=35","len({row[\"path\"] for row in rows})!=__STRUCTURAL32_RESTORATION_PATH_COUNT__","harness unique protection count");
    replaceLiteral("int('36')","int('__STRUCTURAL32_COMPILE_PROTECTION_COUNT__')","future exact compile protection count");
    replaceLiteral("int('58')","int('__STRUCTURAL32_OFFICIAL_PROTECTION_COUNT__')","future exact official protection count");
    if(path==="workflow.yml.draft")replaceLiteral(current.name+" repair1 compile and same-object verification",current.name+" first compile and same-object verification","new stage title");
    if(path==="run_first_compile.py")replaceLiteral("len(parent_inventory[\'files\']) == 11","len(parent_inventory[\'files\']) == 7","exact seven-file current parent source inventory");
    let inverse = raw;
    for(const op of operations.slice().reverse()){
      for(const at of op.result_offsets.slice().reverse()){
        if(inverse.slice(at,at+op.to.length)!==op.to)throw new Error("Inverse edited span differs: "+path+" / "+op.label);
        inverse=inverse.slice(0,at)+op.from+inverse.slice(at+op.to.length);
      }
    }
    if(inverse!==before)throw new Error("Exact inverse differs: "+path);
    const tokensPresent=[...new Set(raw.match(/__STRUCTURAL32_[A-Z0-9_]+__/g)||[])].sort();
    result[path+".template"]={raw,pin:H.pinText(raw),donor:donor[path].pin,unbound_tokens:tokensPresent};
    derivations.push({path:path+".template",donor_path:path,donor:donor[path].pin,result:H.pinText(raw),operations,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),exact_inverse:true,executed:false,unbound_tokens:tokensPresent});
  }
  return {templates:result,derivations,template_count:paths.length,not_final_operations:true,dependency_guard_semantic_adapter_pending:true};
}
return buildStructural32Templates;
