function assembleGapBadCurrent24(base, F, data, helperText) {
  let c=base; const edits=[];
  const once=(oldText,newText,label)=>{if(oldText===newText)return;if(c.split(oldText).length!==2)throw Error("not unique "+label);c=c.replace(oldText,newText);edits.push({label,old:oldText,new:newText});};
  const line=(name,rhs)=>{const re=new RegExp("^"+name+" = .*?$","m"),m=c.match(re);if(!m)throw Error("missing constant "+name);once(m[0],name+" = "+rhs,"constant "+name);};
  const j=v=>"json.loads("+JSON.stringify(JSON.stringify(v))+")";
  const cfg=data.cfg,cat=data.catalog;
  line("PREFIX",JSON.stringify(cfg.prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(cfg.stem+"-")+' + RUN)');
  line("OWNER_ANCHOR",String(cfg.owner));line("CLAIM_MARKER",JSON.stringify(cfg.claim_marker));
  line("TARGET_SOURCES","("+cat.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+")");
  line("EXCLUDED_PRIOR_SOURCES","("+data.excluded.map(x=>JSON.stringify(x)).join(", ")+")");
  line("ROOT_ADMISSION_BEGIN",JSON.stringify(cfg.admission_begin));line("ROOT_ADMISSION_END",JSON.stringify(cfg.admission_end));
  line("TARGET_SPECS",j(data.specs));line("SELECTED_DEPENDENCY_EDGES",j(cat.selected_target_dependencies));
  line("SOURCE_DIAGNOSTICS",j(data.diagnostics));line("TYPED_DRIVER_SPECS",j(data.typed_drivers));
  line("CONTINUED_SOURCES",'("b832173d2245d747840f2706c2589c1295170d18",)');
  line("ZERO_ENTRY_POLICY",j(data.policy));
  const continuationLine=c.match(/^CONTINUATION_PREFIX = .*$/m)[0];
  once(continuationLine,continuationLine+"\nCONTINUATION_ENTRY_PREFIX = CONTINUATION_PREFIX","defined continuation prefix alias");
  const newConstants="SAFE_PROVIDER_SPEC = "+j(data.safe_provider)+"\nSAFE_EVIDENCE_PINS = "+j(data.safe_pins)+"\nSAFE_COPY_VALIDATED = False\nZERO_ENTRY_POLICY_PIN = "+j(data.policy_pin)+"\n";
  once("\nPART03_COPY_VALIDATED = False\n","\nPART03_COPY_VALIDATED = False\n"+newConstants,"new Safe and continuation constants");
  const compiledLine=c.match(/^COMPILED_PROVIDER_SPECS = .*$/m)[0];
  once(compiledLine,compiledLine+" + [SAFE_PROVIDER_SPEC]","append exact Safe copied row");
  const replaceFn=(name,text)=>once(F[name],text,"function "+name);
  let v=F.validate_d434_original_pass;
  v=v.replace('PROVIDERS["count"] == 23','PROVIDERS["count"] == 24').replace("current exact23 provider tuples differ","current exact24 provider tuples differ");
  replaceFn("validate_d434_original_pass",v);
  v=F.validate_legacy_copy_catalog;
  v=v.replace("P196_HISTORY_GAP_BAD_SINGLETON_CURRENT23_EXACT_COPY_CONTEXT_V1",cfg.provider_schema)
     .replace('PROVIDERS["count"] != 23','PROVIDERS["count"] != 24')
     .replace('PROVIDERS["required_union"] != 23','PROVIDERS["required_union"] != 24')
     .replace("current twelve plus eleven qualified copied pairs","current twelve plus twelve qualified copied pairs")
     .replace('(PART02_PROVIDER_SPEC, validate_part02_original_pass)):', '(PART02_PROVIDER_SPEC, validate_part02_original_pass),\n                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):')
     .replace("len(available) != 23 or len(proof_edges) != 14","len(available) != 24 or len(proof_edges) != 15")
     .replace("Exact twenty-three-provider source/object closure differs","Exact twenty-four-provider source/object closure differs");
  replaceFn("validate_legacy_copy_catalog",v);
  v=F.hydrate_providers.replace('(PART02_PROVIDER_SPEC, validate_part02_original_pass)):', '(PART02_PROVIDER_SPEC, validate_part02_original_pass),\n                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):')
    .replace("len(PROVIDER_PINS) != 23 or len(INITIAL_PROVIDER_MODULES) != 23","len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24")
    .replace("canonical twelve plus eleven accepted proof copies","canonical twelve plus twelve accepted proof copies")
    .replace("ORIGINAL196_HISTORY_GAP_BAD_SINGLETON_CURRENT23_PROVIDER_CONTEXT_V1","ORIGINAL196_GAP_BAD_ATTACHMENT_KEYED_CURRENT24_PROVIDER_CONTEXT_V1")
    .replace('"owned_actual_PASS": 11','"owned_actual_PASS": 12')
    .replace('"current17_original_and_transport_evidence": CURRENT17_EVIDENCE_PINS,','"current17_original_and_transport_evidence": CURRENT17_EVIDENCE_PINS,\n        "safe_original_and_physical_evidence": SAFE_EVIDENCE_PINS,');
  replaceFn("hydrate_providers",v);
  v=F.configure_deadline.replace("target_reserve = 3 * 1200 + 2 * upload + 120 + 120","target_reserve = 3 * 1200 + 2 * upload + 120 + 120 + 3 * 120")
    .replace('"per_metadata_transaction_seconds": 120,','"per_metadata_transaction_seconds": 120,\n        "continuation_guard_actual_seconds": ZERO_ENTRY_POLICY["per_native_guard_metadata_seconds"],\n        "continuation_guard_reserved_seconds_per_stage": 120,');
  replaceFn("configure_deadline",v);
  replaceFn("await_root_bindings",F.await_root_bindings.replace("len(INITIAL_PROVIDER_MODULES) != 23","len(INITIAL_PROVIDER_MODULES) != 24"));
  v=F.api.replace('        or path == "/issues/comments/" + str(OWNER_ANCHOR)','        or path == "/contents/"+CONTINUATION_PREFIX+"/b832173d2245d747840f2706c2589c1295170d18.json?ref=main"\n        or path == "/issues/comments/" + str(OWNER_ANCHOR)');
  replaceFn("api",v);
  v=data.mixed_root_authority.replace("FFBA_ROOT_OBSERVATION_PART01_REPAIR_PARTS02_03_CURRENT9_ADMISSIONS_V1",cfg.admission_schema);
  replaceFn("root_file_creation_authority",v);

  v=F.preflight;
  v=v.replace("FOUR_FRESH_HISTORY_OBSTRUCTIONS_ALL_OLD_DRAFTS_UNSELECTED","THREE_FRESH_SUBJECTS_ONE_ORIGINAL_HELD_ATTACHMENT_CURRENT24")
    .replace("Exact four-source history obstruction catalog","Exact Gap Bad held attachment and keyed catalog")
    .replace("Exact twenty-three-provider copy catalog","Exact twenty-four-provider copy catalog")
    .replace("P196_HISTORY_OBSTRUCTIONS_FOUR_SOURCE_CURRENT23_CATALOG_V1",cfg.catalog_schema)
    .replace("Exactly four reviewed fresh history sources are selected","Exactly three fresh and one held history source are selected")
    .replace('or target["predecessor"] != specification["predecessor"] or target["original_catalog_sequence"] is not None','or target["predecessor"] != specification["predecessor"]\n                or target["full_imported_type_assertions"] != specification["full_imported_type_assertions"]');
  const oldEntry='        if (CONTINUED_SOURCES != () or index not in (1, 2, 3, 4)\n                or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"\n                or target["native_entries_at_preparation"] != 0):\n            raise RuntimeError("Fresh timeout repair was given an unreviewed entry kind")\n';
  const newEntry='        if source["git_blob"] in CONTINUED_SOURCES:\n            if (index != 3 or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"\n                    or target["original_catalog_sequence"] != 4 or target["native_entries_at_preparation"] != 0):\n                raise RuntimeError("Only original target4 may use current target3 first-entry continuation")\n        elif (index not in (1, 2, 4) or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION"\n                or target["original_catalog_sequence"] is not None or target["native_entries_at_preparation"] != 0):\n            raise RuntimeError("Fresh Gap Bad or keyed source has an unreviewed entry kind")\n';
  if(v.split(oldEntry).length!==2)throw Error("exact source-loop entry boundary");
  v=v.replace(oldEntry,newEntry).replace("[0, 0, 163, 6][index - 1]","[0, 0, 6, 0][index - 1]")
    .replace("Only the exact169 reviewed history diagnostic lines are permitted","Only the exact six attachment diagnostic lines are permitted")
    .replace('CATALOG["audit_vector"] != [1, 10, 7, 2]','CATALOG["audit_vector"] != [1, 11, 2, 5]\n            or CATALOG["full_imported_type_vector"] != [1, 11, 2, 6]')
    .replace("Exact zero-selected-edge policy or twenty ordered audits differ","Exact two-selected-edge policy or nineteen ordered audits differ")
    .replace('    assert_continuation_paths_absent()\n','    if (CONTINUED_SOURCES != ("b832173d2245d747840f2706c2589c1295170d18",)\n            or ZERO_ENTRY_POLICY["continued_target_indices"] != [3]\n            or ZERO_ENTRY_POLICY["fresh_target_indices"] != [1, 2, 4]\n            or M["zero_entry_continuation_policy_identity"] != ZERO_ENTRY_POLICY_PIN):\n        raise RuntimeError("Only the exact reviewed held attachment continuation is selected")\n    validate_zero_entry_evidence()\n    assert_continuation_paths_absent()\n')
    .replace('"targets": 4, "inline_audits": 20, "imported_audits": 20','"targets": 4, "inline_audits": 19, "imported_audits": 19')
    .replace('"accepted": 12, "owned_PASS": 11','"accepted": 12, "owned_PASS": 12');
  replaceFn("preflight",v);
  v=F.upload_package.replace("original196-history-obstructions-four-source-current23-artifact-only-",cfg.stem+"-");
  replaceFn("upload_package",v);
  v=F.main.replace("EXACT_TWENTY_THREE_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_TWENTY_FOUR_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION")
    .replace("ORIGINAL_FOUR_FRESH_HISTORY_OBSTRUCTION_CHECKS","ORIGINAL_THREE_FRESH_AND_ONE_HELD_ATTACHMENT_CHECKS");
  replaceFn("main",v);
  if(helperText)replaceFn("validate_zero_entry_evidence",helperText.endsWith("\n\n")?helperText:helperText+"\n\n");
  once(F.validate_legacy_copy_catalog.includes("\n")?"def validate_legacy_copy_catalog():\n":"<missing>",data.safe_validator+"\n\ndef validate_legacy_copy_catalog():\n","new exact Safe validator body");
  return {text:c,edits,helper_present:!!helperText};
}
