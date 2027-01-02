function assembleR4(zeroHelper) {
  const old=load("HC:blob:64f691e888977ee038a6db8becdbe14b49e26dac").text;
  const mixed=load("HC:blob:d23e43e712cd4af4d21f58380641962ac81f2721").text;
  const oldRanges=load("R4:six_function_ranges"),mixRanges=load("R4:mixed_function_ranges");
  const fn=(text,rs,n)=>{const r=rs.find(x=>x.name===n);if(!r)throw Error("function "+n);return text.slice(r.start,r.end);};
  const S=load("R4:scope"),C=load("R4:catalog_draft"),P=load("R4:providers_draft");
  let code=old;const changes=[];
  const replace=(label,before,after)=>{if(before===after)return;const at=code.indexOf(before);if(at<0||code.indexOf(before,at+1)>=0)throw Error("nonunique "+label);code=code.slice(0,at)+after+code.slice(at+before.length);changes.push({label,start_utf16:at,before,after});};
  const sub=(text,before,after,label)=>{const i=text.indexOf(before);if(i<0||text.indexOf(before,i+1)>=0)throw Error("nonunique sub "+label);return text.slice(0,i)+after+text.slice(i+before.length);};
  const jsonConst=(name,value)=>name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')";
  const originalStem="original196-full-depth-two-collision-six-source-current15-artifact-only";
  replace("Current cohort documentation",old.match(/"""[\s\S]*?"""/)[0],'"""Four original196 repair/continuation subjects over seventeen exact copied providers.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, stages, activates and creates current authorities.\nThe two unchanged blocked consumers retain their original global files and sole first-entry continuations.\nThe Base object uses a bounded exact zlib carrier; no accepted source is rebuilt or replayed.\n"""');
  replace("Unique static prefix",'PREFIX = "research/checkpoints/'+originalStem+'"','PREFIX = "'+S.prefix+'"');
  replace("Unique runner directory",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+originalStem+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+S.stem+'-" + RUN)');
  replace("Unique owner claim",old.match(/^CLAIM_MARKER = .*$/m)[0],'CLAIM_MARKER = "'+S.claim+'"');
  replace("Four selected source identities",old.match(/^TARGET_SOURCES = .*$/m)[0],"TARGET_SOURCES = ("+C.sources.map(x=>JSON.stringify(x.source_identity.git_blob)).join(", ")+")");
  const oldExcluded=old.match(/^EXCLUDED_PRIOR_SOURCES = .*$/m)[0],xs=JSON.parse("["+oldExcluded.slice(oldExcluded.indexOf("(")+1,-1)+"]");
  for(const source of ["52a20d0ab91c4eaf509007603a416f1876ab014e","19bfc1854a431c69ebbdcf9b2ad136c38cacedc4","595341b060a99fa758a1d9ccd1f08f0e79ccc003","8610cc84df29e818dbf7169ff52bf5093696adf1"])if(!xs.includes(source))xs.push(source);
  replace("Preserve consumed originals",oldExcluded,"EXCLUDED_PRIOR_SOURCES = ("+xs.map(JSON.stringify).join(", ")+")");
  replace("Current typed admission markers",'ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"\nROOT_ADMISSION_END = "<!-- /FFBA_ROOT_CREATE_FILE_ADMISSIONS_V1 -->"','ROOT_ADMISSION_BEGIN = "<!-- FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"\nROOT_ADMISSION_END = "<!-- /FFBA_ROOT_ACTUAL17_FIRST_ENTRY_ADMISSIONS_V1 -->"');
  const specs=C.sources.map(x=>({module:x.module,source:x.source_identity,imports:x.imports,audits:x.exact_ordered_audit_names,type_checks:[],verification_scope:x.verification_scope,proof_claim:x.proof_claim,predecessor:x.predecessor}));
  replace("Four exact source audit contracts",old.match(/^TARGET_SPECS = json.loads\(r'''[\s\S]*?'''\)/m)[0],jsonConst("TARGET_SPECS",specs));
  const globals=[
    jsonConst("COLLISION_PROVIDER_SPECS",load("R4:collision_specs")),
    jsonConst("COLLISION_COPIED_PROVIDERS",P.compiled_proof_providers.slice(3)),
    "COMPILED_PROVIDER_SPECS = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS",
    jsonConst("COLLISION_EVIDENCE_PINS",load("R4:collision_evidence_pins")),
    jsonConst("COLLISION_TRANSPORT_EVIDENCE_PINS",load("R4:collision_transport_pins")),
    jsonConst("COLLISION_TRANSPORT_EXPECTATIONS",load("R4:collision_transport_expectations")),
    "CONTINUED_SOURCES = ("+C.sources.slice(2).map(x=>JSON.stringify(x.source_identity.git_blob)).join(", ")+")",
    'CONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"',
    "ZERO_ENTRY_AUTHORITIES = {}","ZERO_ENTRY_CONTROLLER_BYTES = None",
    jsonConst("ZERO_ENTRY_POLICY",load("R4:zero_policy_draft")),""
  ].join("\n");
  const firstDef=oldRanges[0].name;
  replace("Current collision and continuation constants","def "+firstDef+"(",globals+"\ndef "+firstDef+"(");
  for(const name of ["validate_accepted_weighted_originals","validate_accepted_factor"]){
    const before=fn(old,oldRanges,name);
    const after=sub(before,'PROVIDERS["compiled_proof_providers"] != WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER]','PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS',name);
    replace("Exact five-proof list in "+name,before,after);
  }
  const added=[load("HC:blob:9879ce49f67c4e8d674ae533c04e0edfbb277318").text, "\n\n", load("R4:collision_transport_helper"), "\n\n", zeroHelper,
    ...["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"].map(n=>fn(mixed,mixRanges,n))].join("");
  replace("Bounded evidence and literal continuation helpers","def validate_legacy_copy_catalog(",added+"def validate_legacy_copy_catalog(");
  const legacyBefore=fn(old,oldRanges,"validate_legacy_copy_catalog");let legacy=legacyBefore;
  legacy=sub(legacy,"ORIGINAL196_CURRENT_TWELVE_PLUS_THREE_ORIGINAL_PROOF_COPIES_V1","ORIGINAL196_CURRENT_TWELVE_PLUS_FIVE_ORIGINAL_PROOF_COPIES_V1","schema");
  legacy=sub(legacy,'PROVIDERS["count"] != 15','PROVIDERS["count"] != 17',"count");
  legacy=sub(legacy,'PROVIDERS["compiled_proof_providers"] != WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER]','PROVIDERS["compiled_proof_providers"] != COMPILED_PROVIDER_SPECS',"compiled");
  legacy=sub(legacy,'PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER]','PROVIDER_SPECS + COMPILED_PROVIDER_SPECS',"topology");
  legacy=sub(legacy,'PROVIDERS["required_union"] != 15','PROVIDERS["required_union"] != 17',"union");
  legacy=sub(legacy,"Only the exact current twelve plus three qualified copied pairs are selected","Only the exact current twelve plus five qualified copied pairs are selected","diagnostic");
  legacy=sub(legacy,'    proof_edges = [{"module": p["module"], "dependency": i}',`    collision_originals = validate_accepted_collision_originals(available)
    validate_accepted_collision_transports(collision_originals)
    for provider in COLLISION_COPIED_PROVIDERS:
        if provider["module"] in available or any(i not in available for i in provider["imports"]):
            raise RuntimeError("Original collision proof copies are not topologically closed")
        available.add(provider["module"])
    proof_edges = [{"module": p["module"], "dependency": i}`,"new source qualification");
  legacy=sub(legacy,'for p in WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER]','for p in COMPILED_PROVIDER_SPECS',"proof edges");
  legacy=sub(legacy,"len(available) != 15 or len(proof_edges) != 3","len(available) != 17 or len(proof_edges) != 5","finalclosure");
  legacy=sub(legacy,"Exact fifteen-provider source/object closure differs","Exact seventeen-provider source/object closure differs","closure diagnostic");
  replace("Add two exact accepted providers",legacyBefore,legacy);
  const hydBefore=fn(old,oldRanges,"hydrate_providers");let hyd=hydBefore;
  const marker='    if len(PROVIDER_PINS) != 15 or len(INITIAL_PROVIDER_MODULES) != 15:';
  hyd=sub(hyd,marker,`    for provider in COLLISION_COPIED_PROVIDERS:
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], provider["module"] + " copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], provider["module"] + " original retained payload")
        if transport["kind"] == "BOUNDED_ZLIB_GIT":
            decoder = zlib.decompressobj()
            obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
            if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                    or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()):
                raise RuntimeError("Base compressed carrier is truncated, oversized or has trailing data")
        elif transport["kind"] == "RAW_GIT":
            obj = payload
        else:
            raise RuntimeError("Unreviewed collision object transport")
        checked(obj, provider["object"], provider["module"] + " exact original object")
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_COLLISION_THREE_GATE_PASS_COPY",
             "original_evidence": COLLISION_EVIDENCE_PINS,
             "transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,
             "original_native_invocations": 1, "original_separate_official_checker": True,
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "retained_transport": transport, "no_compile": True, "no_replay": True}))
    if len(PROVIDER_PINS) != 17 or len(INITIAL_PROVIDER_MODULES) != 17:`,"collision hydration");
  hyd=sub(hyd,"Exact canonical twelve plus three accepted proof copies are incomplete","Exact canonical twelve plus five accepted proof copies are incomplete","hydration diagnostic");
  hyd=sub(hyd,"ORIGINAL196_CURRENT_TWELVE_PLUS_THREE_RESTORED_PROVIDER_CONTEXT_V1","ORIGINAL196_CURRENT_TWELVE_PLUS_FIVE_RESTORED_PROVIDER_CONTEXT_V1","contextschema");
  hyd=sub(hyd,'"owned_actual_PASS": 3','"owned_actual_PASS": 5',"ownedcount");
  hyd=sub(hyd,'        "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,','        "accepted_factor_evidence": FACTOR_EVIDENCE_PINS,\n        "collision_native_evidence": COLLISION_EVIDENCE_PINS,\n        "collision_transport_evidence": COLLISION_TRANSPORT_EVIDENCE_PINS,',"context evidence");
  replace("Hydrate exact seventeen sources and objects",hydBefore,hyd);
  for(const name of ["root_binding_expected","read_root_binding","reserve_original","check_target"]){replace("Literal executed mixed "+name,fn(old,oldRanges,name),fn(mixed,mixRanges,name));}
  let ra=fn(mixed,mixRanges,"root_file_creation_authority");
  ra=sub(ra,"len(ids) > 2","len(ids) > 4","four typed current entries");
  replace("Four-entry typed original creation authority",fn(old,oldRanges,"root_file_creation_authority"),ra);
  let api=fn(mixed,mixRanges,"api");
  const oldPath='        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/4574ec3d8d3a86efc5210b19c3714c761f57d780.json?ref=main"';
  const newPaths=C.sources.slice(2).map(t=>'        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/'+t.source_identity.git_blob+'.json?ref=main"').join("\n");
  api=sub(api,oldPath,newPaths,"two exact continuation GET paths");
  replace("Two exact read-only continuation routes",fn(old,oldRanges,"api"),api);
  let wait=fn(old,oldRanges,"await_root_bindings");
  wait=sub(wait,"len(INITIAL_PROVIDER_MODULES) != 15","len(INITIAL_PROVIDER_MODULES) != 17","await current17");
  replace("Current17 binding wait",fn(old,oldRanges,"await_root_bindings"),wait);
  let preserve=fn(old,oldRanges,"preserve_initial_context");
  preserve=sub(preserve,"EXACT_CURRENT_TWELVE_PLUS_THREE_ORIGINAL196_QUALIFIED_COPY_ONLY_REFERENCE","EXACT_CURRENT_TWELVE_PLUS_FIVE_ORIGINAL196_QUALIFIED_COPY_ONLY_REFERENCE","preserve name");
  preserve=sub(preserve,'"original_FULL_PASS_providers": 3','"original_FULL_PASS_providers": 5',"preserve count");
  replace("Current17 context metadata",fn(old,oldRanges,"preserve_initial_context"),preserve);
  let up=fn(old,oldRanges,"upload_package");up=sub(up,originalStem,S.stem,"artifact namespace");replace("Unique artifact namespace",fn(old,oldRanges,"upload_package"),up);
  let main=fn(old,oldRanges,"main");
  main=sub(main,"EXACT_FIFTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_SEVENTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","main context");
  main=sub(main,"ORIGINAL_SIX_FRESH_PREFIX_PROJECTION_COLLISION_SOURCE_CHECKS","ORIGINAL_FOUR_TWO_FRESH_TWO_HELD_CONTINUATION_CHECKS","main targets");
  replace("Current original four scope",fn(old,oldRanges,"main"),main);
  let pf=fn(old,oldRanges,"preflight");
  pf=sub(pf,'M["unentered_original_admissions"] != []','M["unentered_original_admissions"] != ZERO_ENTRY_POLICY["source_contracts"]',"unentered");
  pf=sub(pf,'            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX','            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX\n            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX\n            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY',"policy scope");
  pf=sub(pf,"SIX_FRESH_FULL_COLLISION_SOURCES_FIVE_SELECTED_EDGES_NO_ACCEPTED_REPLAY","TWO_FRESH_REPAIRS_TWO_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_ALL_ORIGINAL_FILES_HELD","disposition");
  pf=sub(pf,"Exact original196 six-source full collision catalog","Exact original196 four-source repair and continuation catalog","cataloglabel");
  pf=sub(pf,"Exact current fifteen-provider copy catalog","Exact current seventeen-provider copy catalog","providerlabel");
  pf=sub(pf,"len(TARGETS) != 6 or len(TARGET_SPECS) != 6","len(TARGETS) != 4 or len(TARGET_SPECS) != 4","selectedcount");
  pf=sub(pf,"Exactly the six reviewed prefix/projection and collision sources are selected","Exactly the four reviewed repair and continuation sources are selected","targetlabel");
  pf=sub(pf,'        module_path(module, ".lean")',`        continued = source["git_blob"] in CONTINUED_SOURCES
        if continued:
            contracts = [c for c in ZERO_ENTRY_POLICY["source_contracts"] if c["source"] == source]
            if (len(contracts) != 1 or index not in (3, 4)
                    or contracts[0]["current_target_index"] != index
                    or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                    or target["original_target_index"] != contracts[0]["original_target_index"]
                    or target["original_binding_identity"] != contracts[0]["original_binding_identity"]):
                raise RuntimeError("Original unchanged continuation source/index/identity differs")
        elif index not in (1, 2) or target["entry_kind"] != "FRESH_ORIGINAL_FIRST_COMPILATION":
            raise RuntimeError("Fresh measured repair was given an unreviewed entry kind")
        module_path(module, ".lean")`,"entry kind");
  const oldEdge=pf.match(/    expected_edges = json.loads\(r'''[\s\S]*?'''\)/)[0];
  pf=sub(pf,oldEdge,"    expected_edges = json.loads(r'''"+JSON.stringify(load("R4:selected_edges"))+"''')","edges");
  pf=sub(pf,'CATALOG["audit_vector"] != [5, 1, 4, 7, 4, 4]','CATALOG["audit_vector"] != [5, 4, 7, 4]',"auditvector");
  pf=sub(pf,"twenty-five ordered audits","twenty ordered audits","auditlabel");
  pf=sub(pf,"    configure_deadline()",`    validate_zero_entry_evidence()
    for target in TARGETS:
        if target["source"]["git_blob"] in CONTINUED_SOURCES:
            read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    SUMMARY["original_zero_entry_terminal_adoption"] = ZERO_ENTRY_POLICY["pins"]["adoption"]
    SUMMARY["original_zero_entry_run_id"] = ZERO_ENTRY_POLICY["original_run_id"]
    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)
    SUMMARY["original_global_source_files_preserved"] = True
    SUMMARY["recursive_continuation"] = False`,"preflight original authority");
  pf=sub(pf,'"targets": 6, "inline_audits": 25, "imported_audits": 25','"targets": 4, "inline_audits": 20, "imported_audits": 20',"countrecord");
  pf=sub(pf,'"accepted": 12, "owned_PASS": 3','"accepted": 12, "owned_PASS": 5',"copyrecord");
  replace("Four-source mixed preflight",fn(old,oldRanges,"preflight"),pf);
  return {code,changes,excluded:xs,specs};
}
