function buildCarryNextController(ctx, identityOf) {
  let s=ctx.base; const changes=[];
  const replace=(label,old_text,new_text,occurrences=1)=>{
    const count=s.split(old_text).length-1;
    if(count!==occurrences)throw Error(label+": "+count+" != "+occurrences);
    const before=identityOf(s); s=s.split(old_text).join(new_text);
    changes.push({label,occurrences,old_text,new_text,before,after:identityOf(s)});
  };
  const block=(name,text)=>{
    const begin=s.indexOf(name+" = json.loads(r'''");if(begin<0)throw Error("missing "+name);
    const end=s.indexOf("''')",begin)+4;
    replace(name,s.slice(begin,end),name+" = json.loads(r'''"+JSON.stringify(text,null,2)+"''')");
  };
  replace("scope docstring",s.slice(s.indexOf('"""'),s.indexOf('"""',s.indexOf('"""')+3)+3),
    '"""Two fresh original196 carry sources over ten literal current providers plus the accepted carry factor.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates original source bindings.\nThe accepted factor object is copied from its successful exact transport; no accepted proof is rebuilt.\nThe repaired semantics and independent obstruction have no selected-target dependency edge.\nHistorical legacy provider qualifications remain literal.\n"""');
  replace("isolated namespace",ctx.oldSlug,ctx.config.slug,s.split(ctx.oldSlug).length-1);
  replace("isolated owner marker",ctx.oldMarker,ctx.config.marker);
  replace("exact fresh source order",s.match(/^TARGET_SOURCES = .*$/m)[0],"TARGET_SOURCES = ("+ctx.targets.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+")");
  const ex=s.match(/^EXCLUDED_PRIOR_SOURCES = .*$/m)[0];
  replace("consumed original pair excluded",ex,ex.slice(0,-1)+", "+JSON.stringify(ctx.factor.source.git_blob)+", "+JSON.stringify(ctx.oldSemanticsSource)+")");
  block("TARGET_SPECS",ctx.targets.map(t=>({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor})));
  const constants="FACTOR_PROVIDER = json.loads(r'''"+JSON.stringify(ctx.factor,null,2)+"''')\nFACTOR_EVIDENCE_PINS = json.loads(r'''"+JSON.stringify(ctx.factorEvidencePins,null,2)+"''')\nFACTOR_TRANSPORT_CONTROLLER = json.loads(r'''"+JSON.stringify(ctx.transportController)+"''')\n\n";
  replace("additional copied factor authority constants","def ident(data):",constants+"def ident(data):");
  replace("additional accepted factor validator",ctx.baseFunctions.validate_legacy_copy_catalog,ctx.factorValidator.trimEnd()+"\n\n"+ctx.baseFunctions.validate_legacy_copy_catalog);

  let v=ctx.baseFunctions.validate_legacy_copy_catalog;
  v=v.replace('"ORIGINAL196_CURRENT_OBSERVER_EXACT_TEN_COPY_CATALOG_V1"','"ORIGINAL196_CURRENT_TEN_PLUS_CARRY_FACTOR_COPY_CATALOG_V1"')
    .replace('PROVIDERS["count"] != 10','PROVIDERS["count"] != 11')
    .replace('PROVIDERS["compiled_proof_providers"] != []','PROVIDERS["compiled_proof_providers"] != [FACTOR_PROVIDER]')
    .replace('PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS]','PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [FACTOR_PROVIDER["module"]]')
    .replace('PROVIDERS["required_union"] != 10','PROVIDERS["required_union"] != 11')
    .replace('Only the exact first ten current qualified source/object pairs are selected','Only the exact first ten current pairs and accepted carry factor may be copied')
    .replace('PROVIDERS["project_edges"] != edges','PROVIDERS["project_edges"] != edges + [{"module": FACTOR_PROVIDER["module"], "dependency": i} for i in FACTOR_PROVIDER["imports"]]')
    .replace('    return available','    validate_accepted_factor(available)\n    available.add(FACTOR_PROVIDER["module"])\n    return available');
  replace("literal legacy qualification plus separate factor attachment",ctx.baseFunctions.validate_legacy_copy_catalog,v);
  let h=ctx.baseFunctions.hydrate_providers;
  h=h.replace('    if len(PROVIDER_PINS) != 10 or len(INITIAL_PROVIDER_MODULES) != 10:',
    '    provider = FACTOR_PROVIDER\n    source = blob(provider["source"]["git_blob"])\n    obj = blob(provider["object"]["git_blob"])\n    restoration.append(install_provider(\n        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],\n        {"kind": "EXACT_ORIGINAL_CARRY_FACTOR_FULL_PASS_COPY",\n         "original_evidence": FACTOR_EVIDENCE_PINS,\n         "original_native_invocations": 1, "original_separate_official_checker": True,\n         "current_source_compiler_invocations": 0, "current_checker_invocations": 0,\n         "retained_transport": provider["transport"], "no_compile": True, "no_replay": True}))\n    if len(PROVIDER_PINS) != 11 or len(INITIAL_PROVIDER_MODULES) != 11:');
  h=h.replace("Exact ten current qualified copy-only providers are incomplete","Exact ten current providers plus accepted carry factor are incomplete")
    .replace('"ORIGINAL196_CURRENT_TEN_RESTORED_PROVIDER_CONTEXT_V1"','"ORIGINAL196_CURRENT_TEN_PLUS_CARRY_FACTOR_CONTEXT_V1"')
    .replace('"accepted": 10, "owned_actual_PASS": 0','"accepted": 10, "owned_actual_PASS": 1')
    .replace('"original_authorities": COPY_AUTHORITIES,','"original_authorities": COPY_AUTHORITIES, "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,');
  replace("copy accepted factor without proof replay",ctx.baseFunctions.hydrate_providers,h);

  let p=ctx.baseFunctions.preflight;
  p=p.replace('"TWO_FRESH_CARRY_PARITY_SOURCES_ONE_SELECTED_EDGE_NO_ACCEPTED_REPLAY"','"FRESH_REPAIRED_SEMANTICS_AND_INDEPENDENT_OBSTRUCTION_ACCEPTED_FACTOR_COPY_NO_REPLAY"')
    .replace("Exact original196 carry-parity two-source catalog","Exact repaired semantics and independent obstruction catalog")
    .replace("Exact first-ten current-provider copy catalog","Exact first-ten current-provider and accepted carry-factor copy catalog")
    .replace("Exactly the two reviewed original196 carry-parity sources are selected","Exactly the two fresh reviewed original196 carry sources are selected")
    .replace('all_providers = PROVIDERS["accepted_pairs"]','all_providers = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]');
  p=p.replace(/^    expected_edges = .*$/m,'    expected_edges = []')
    .replace('CATALOG["audit_vector"] != [3, 4]','CATALOG["audit_vector"] != '+JSON.stringify(ctx.targets.map(t=>t.expected_audit_count)))
    .replace("Exact selected dependency policy or seven ordered audits differ","Exact zero selected-edge policy or ordered audit vector differs");
  const total=ctx.targets.reduce((n,t)=>n+t.expected_audit_count,0);
  p=p.replace('"inline_audits": 7, "imported_audits": 7','"inline_audits": '+total+', "imported_audits": '+total)
    .replace('"accepted": 10, "owned_PASS": 0','"accepted": 10, "owned_PASS": 1');
  replace("exact independent fresh subjects and protected copied parent",ctx.baseFunctions.preflight,p);

  let context=ctx.baseFunctions.preserve_initial_context
    .replace('"EXACT_CURRENT_TEN_ORIGINAL196_QUALIFIED_COPY_ONLY_REFERENCE"', '"EXACT_CURRENT_TEN_PLUS_CARRY_ORIGINAL196_COPY_ONLY_REFERENCE"')
    .replace('"accepted_providers": 10, "original_FULL_PASS_providers": 0','"accepted_providers": 10, "original_FULL_PASS_providers": 1');
  replace("eleven-provider pre-entry context metadata",ctx.baseFunctions.preserve_initial_context,context);
  const wait=ctx.baseFunctions.await_root_bindings.replace('len(INITIAL_PROVIDER_MODULES) != 10','len(INITIAL_PROVIDER_MODULES) != 11');
  replace("eleven-provider exact binding-wait gate",ctx.baseFunctions.await_root_bindings,wait);
  return {controller:s,delta:{schema:"B581_CARRY_REPAIR_OBSTRUCTION_CONTROL_DELTA_V1",base:identityOf(ctx.base),current:identityOf(s),ordered_replacements:changes,full_inverse_required:true,changed_scope:"Two fresh independent sources, accepted factor metadata/copy attachment, isolated namespace; existing native entry/verification/artifact/binding functions retained."}};
}