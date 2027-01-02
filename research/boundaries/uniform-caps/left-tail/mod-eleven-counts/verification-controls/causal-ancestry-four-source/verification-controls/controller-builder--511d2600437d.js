function buildCausalFourController(base, history, current17, scope, catalog, providers) {
  const changes=[];
  let out=base;
  const replace=(old,newText,label)=>{
    if(old===newText)throw Error("Empty change "+label);
    const at=out.indexOf(old);
    if(at<0||out.indexOf(old,at+1)>=0)throw Error("Nonunique change "+label);
    changes.push({label,offset:at,old,new:newText});
    out=out.slice(0,at)+newText+out.slice(at+old.length);
  };
  const fn=(s,n)=>{const b=s.indexOf("\ndef "+n+"(");if(b<0)throw Error(n);const nx=s.indexOf("\ndef ",b+2),main=s.indexOf('\nif __name__ == "__main__":',b+2);return s.slice(b,nx>=0?nx:main>=0?main:s.length);};
  const jc=(s,n)=>{const marker=n+" = json.loads(r'''",b=s.indexOf(marker);if(b<0)throw Error(n);const e=s.indexOf("''')",b+marker.length);return{raw:s.slice(b,e+4),value:JSON.parse(s.slice(b+marker.length,e)),start:b,end:e+4};};
  const pythonJSON=(name,value)=>name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')";
  const changeInside=(text,old,now,label)=>{if(text.split(old).length!==2)throw Error("Function span "+label);return text.replace(old,now);};
  const oldStem="original196-carry-semantics-obstruction-two-source-current11-artifact-only";
  const docStart=base.indexOf('"""'),docEnd=base.indexOf('"""',docStart+3)+3;
  replace(base.slice(docStart,docEnd),'"""Four fresh causal original196 sources over ten canonical providers plus accepted mod11/history objects.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates original source bindings.\nOriginal copied-provider qualifications and once-only verification/resource guards remain fixed.\nSelected dependencies form the reviewed four-source chain; no accepted proof is rebuilt.\n"""',"scope_docstring");
  replace('PREFIX = "research/checkpoints/'+oldStem+'"','PREFIX = "'+scope.prefix+'"',"scope_prefix");
  replace('ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldStem+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+scope.stem+'-" + RUN)',"scope_workdir");
  const oldClaim=base.match(/^CLAIM_MARKER = .+$/m)[0];
  replace(oldClaim,"CLAIM_MARKER = "+JSON.stringify(scope.claim_marker),"scope_claim");
  replace(base.match(/^TARGET_SOURCES = .+$/m)[0],"TARGET_SOURCES = ("+catalog.sources.map(x=>JSON.stringify(x.source_identity.git_blob)).join(", ")+")","scope_sources");
  const historicalExclusions=JSON.parse("["+current17.match(/^EXCLUDED_PRIOR_SOURCES = \((.+)\)$/m)[1]+"]");
  const oldExclusions=JSON.parse("["+base.match(/^EXCLUDED_PRIOR_SOURCES = \((.+)\)$/m)[1]+"]");
  const excluded=[...new Set([...oldExclusions,...historicalExclusions,
    "4352d49a986003e9fe1dab52714233109faf099a","3909b7a1d8a2e90fd84dc0aa376965aa60342407",
    "48e519de0dbdbcdeb43144a855bc56de75e0bb3e","ebc1388c7ac2776911ea7f8224180d89d18bf9fb",
    "fffd0ec2ccf4cd7a1f355b3835f894c74507c34c","bb74ce90df3360b483ac3db167bcdabd4175ba3e",
    "b8cbeabbe2e037a3d2c899002acb4b447609b163","e44b8bfe5361720837db4ebccad28e9d7ac8a2da","aa53a52fc6d4303d5159678e05e26d092df3f56d",
    "cec139129bd249c277312632f7dc9a6589dd71ab"])];
  if(catalog.sources.some(x=>excluded.includes(x.source_identity.git_blob)))throw Error("Selected source protected");
  replace(base.match(/^EXCLUDED_PRIOR_SOURCES = .+$/m)[0],"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(JSON.stringify).join(", ")+")","preserved_prior_exclusions");
  const specs=catalog.sources.map(t=>({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor}));
  replace(jc(base,"TARGET_SPECS").raw,pythonJSON("TARGET_SPECS",specs),"source_contract_specs");
  const globalsStart=jc(base,"FACTOR_PROVIDER").start,globalsEnd=base.indexOf("\ndef ident(");
  const historicalGlobals=history.slice(jc(history,"MOD11_PROVIDER_SPEC").start,history.indexOf("LEGACY_PROVIDER_CATALOG_PIN = "));
  const newGlobals=pythonJSON("MOD11_ORIGINAL_PROVIDER_SPECS",jc(history,"PROVIDER_SPECS").value)+"\n"+pythonJSON("MOD11_ORIGINAL_COPY_AUTHORITIES",jc(history,"COPY_AUTHORITIES").value)+"\n"+historicalGlobals;
  replace(base.slice(globalsStart,globalsEnd),newGlobals,"exact_mod11_history_constants");
  let mod11=fn(history,"validate_mod11_original_pass").replaceAll("PROVIDER_SPECS","MOD11_ORIGINAL_PROVIDER_SPECS").replaceAll("COPY_AUTHORITIES","MOD11_ORIGINAL_COPY_AUTHORITIES");
  const join='    if (len(MOD11_ORIGINAL_PROVIDER_SPECS) != 2 or len(PROVIDER_SPECS) != 10\n            or [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}\n                for row in MOD11_ORIGINAL_PROVIDER_SPECS]\n               != [{k: row[k] for k in ("module", "source", "object", "imports", "transport")}\n                   for row in PROVIDER_SPECS[:2]]):\n        raise RuntimeError("Historical mod11 two-provider tuples differ from current canonical first two")\n';
  mod11=changeInside(mod11,"    global MOD11_COPY_VALIDATED\n","    global MOD11_COPY_VALIDATED\n"+join,"historical_current_tuple_join");
  const historyHelper=fn(history,"validate_history_original_pass");
  replace(fn(base,"validate_accepted_factor"),mod11+historyHelper,"reuse_mod11_and_literal_history_validators");
  let legacy=fn(base,"validate_legacy_copy_catalog");
  legacy=changeInside(legacy,'"ORIGINAL196_CURRENT_TEN_PLUS_CARRY_FACTOR_COPY_CATALOG_V1"',JSON.stringify(providers.schema),"provider_schema");
  legacy=changeInside(legacy,'PROVIDERS["count"] != 11','PROVIDERS["count"] != 12',"provider_count");
  legacy=changeInside(legacy,'PROVIDERS["compiled_proof_providers"] != [FACTOR_PROVIDER]','PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]',"compiled_provider_list");
  legacy=changeInside(legacy,'[p["module"] for p in PROVIDER_SPECS] + [FACTOR_PROVIDER["module"]]','[p["module"] for p in PROVIDER_SPECS] + [MOD11_PROVIDER_SPEC["module"], HISTORY_PROVIDER_SPEC["module"]]',"provider_topology");
  legacy=changeInside(legacy,'PROVIDERS["required_union"] != 11','PROVIDERS["required_union"] != 12',"provider_required_count");
  legacy=changeInside(legacy,"Only the exact first ten current pairs and accepted carry factor may be copied","Only the exact canonical first ten and accepted mod11/history providers may be copied","provider_diagnostic");
  legacy=changeInside(legacy,'edges + [{"module": FACTOR_PROVIDER["module"], "dependency": i} for i in FACTOR_PROVIDER["imports"]]','edges + [{"module": p["module"], "dependency": i} for p in (MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC) for i in p["imports"]]',"provider_edges");
  legacy=changeInside(legacy,'    validate_accepted_factor(available)\n    available.add(FACTOR_PROVIDER["module"])\n','    validate_mod11_original_pass()\n    available.add(MOD11_PROVIDER_SPEC["module"])\n    validate_history_original_pass()\n    available.add(HISTORY_PROVIDER_SPEC["module"])\n',"provider_qualification_order");
  replace(fn(base,"validate_legacy_copy_catalog"),legacy,"copy_catalog_mod11_history_scope");
  let hydrate=fn(base,"hydrate_providers");
  const factorStart=hydrate.indexOf("    provider = FACTOR_PROVIDER\n"),factorEnd=hydrate.indexOf("    if len(PROVIDER_PINS)",factorStart);
  const copies='    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),\n                                (HISTORY_PROVIDER_SPEC, validate_history_original_pass)):\n        source = blob(provider["source"]["git_blob"])\n        obj = blob(provider["object"]["git_blob"])\n        origin = validator()\n        restoration.append(install_provider(\n            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"], origin))\n';
  hydrate=hydrate.slice(0,factorStart)+copies+hydrate.slice(factorEnd);
  hydrate=changeInside(hydrate,'len(PROVIDER_PINS) != 11 or len(INITIAL_PROVIDER_MODULES) != 11','len(PROVIDER_PINS) != 12 or len(INITIAL_PROVIDER_MODULES) != 12',"hydrate_count");
  hydrate=hydrate.replace("Exact ten current providers plus accepted carry factor are incomplete","Exact ten canonical providers plus accepted mod11/history are incomplete").replace("ORIGINAL196_CURRENT_TEN_PLUS_CARRY_FACTOR_CONTEXT_V1","ORIGINAL196_CANONICAL_TEN_PLUS_MOD11_HISTORY_CONTEXT_V1").replace('"owned_actual_PASS": 1','"owned_actual_PASS": 2').replace('"accepted_factor_evidence": FACTOR_EVIDENCE_PINS','"accepted_mod11_authority": MOD11_COPY_POLICY_PIN, "accepted_history_evidence": HISTORY_EVIDENCE_PINS');
  replace(fn(base,"hydrate_providers"),hydrate,"hydrate_exact_twelve_copies");
  let pre=fn(base,"preflight");
  pre=pre.replace("FRESH_REPAIRED_SEMANTICS_AND_INDEPENDENT_OBSTRUCTION_ACCEPTED_FACTOR_COPY_NO_REPLAY","FOUR_FRESH_CAUSAL_SOURCES_ACCEPTED_MOD11_HISTORY_COPY_NO_REPLAY").replace("Exact repaired semantics and independent obstruction catalog","Exact four reviewed causal source catalog").replace("Exact first-ten current-provider and accepted carry-factor copy catalog","Exact canonical first-ten and mod11/history copied-provider catalog").replace("len(TARGETS) != 2 or len(TARGET_SPECS) != 2","len(TARGETS) != 4 or len(TARGET_SPECS) != 4").replace("Exactly the two fresh reviewed original196 carry sources are selected","Exactly the four fresh reviewed causal original196 sources are selected");
  const edgeCode='    expected_edges = []\n    for consumer_index, target in enumerate(TARGETS, 1):\n        for provider_index, parent in enumerate(TARGETS[:consumer_index - 1], 1):\n            if parent["module"] in target["imports"]:\n                expected_edges.append({"consumer_index": consumer_index, "provider_index": provider_index,\n                                       "module": parent["module"], "source": parent["source"],\n                                       "required_status": "REQUIRE_FULL_PASS"})\n';
  pre=changeInside(pre,"    expected_edges = []\n",edgeCode,"source_dependency_edges");
  pre=pre.replace('CATALOG["audit_vector"] != [4,5]','CATALOG["audit_vector"] != [17,22,6,6]').replace("Exact zero selected-edge policy or ordered audit vector differs","Exact causal selected-edge policy or ordered audit vector differs").replace('"targets": 2, "inline_audits": 9, "imported_audits": 9','"targets": 4, "inline_audits": 51, "imported_audits": 51').replace('"owned_PASS": 1','"owned_PASS": 2');
  replace(fn(base,"preflight"),pre,"four_source_preflight_and_chain");
  let context=fn(base,"preserve_initial_context").replace('"original_FULL_PASS_providers": 1','"original_FULL_PASS_providers": 2');
  replace(fn(base,"preserve_initial_context"),context,"context_metadata_count");
  replace(fn(base,"upload_package"),fn(base,"upload_package").replace(oldStem,scope.stem),"artifact_namespace");
  replace(fn(base,"root_file_creation_authority"),fn(base,"root_file_creation_authority").replace("if len(ids) > 2","if len(ids) > 4"),"root_four_source_admission_bound");
  replace(fn(base,"await_root_bindings"),fn(base,"await_root_bindings").replace("len(INITIAL_PROVIDER_MODULES) != 11","len(INITIAL_PROVIDER_MODULES) != 12"),"exact_twelve_before_binding_wait");
  replace(fn(base,"main"),fn(base,"main").replace("EXACT_TWO_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_TWELVE_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_TWO_FRESH_MEASURED_REPAIR_SOURCE_CHECKS","ORIGINAL_FOUR_FRESH_CAUSAL_SOURCE_CHECKS"),"current_stage_labels");
  if(/\bFACTOR_PROVIDER\b|\bFACTOR_EVIDENCE_PINS\b|\bvalidate_accepted_factor\b/.test(out))throw Error("Stale current factor code");
  return{code:out,changes,excluded,specs,mod11_validator:mod11,history_helper:historyHelper,original_two:jc(history,"PROVIDER_SPECS").value};
}
