function buildLiteralContinuationController(base,F,G,policy,helper,cfg){
 const change=(s,a,b,label)=>{if(s.split(a).length!==2)throw Error("nonunique span "+label);return s.replace(a,b);};
 const oldStem="original196-literal-initialization-two-source-current4-artifact-only";
 let c=base.split(oldStem).join(cfg.stem).split("ORIGINAL196_LITERAL_INITIALIZATION_TWO_SOURCE_CURRENT4_ARTIFACT_ONLY_HOSTED_RESERVED").join(cfg.marker).split("FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1").join(cfg.admission);
 c=change(c,'"""Two fresh literal initialization sources over four exact accepted canonical copies.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates the original bindings.\nOriginal verification/resource/source-entry guards remain fixed; no accepted proof is rebuilt.\nThe geometry consumer requires the same-run support FULL PASS before local entry.\n"""','"""Two unchanged literal initialization sources under exact original-zero-entry continuation.\nSOURCE_ONLY_REVIEW_REQUIRED. Root alone freezes, activates and creates only continuation bindings.\nThe original global files, distinct zero-entry statuses and four accepted copies remain literal.\nThe geometry consumer requires the same-run support FULL PASS before local intent and each process.\n"""',"doc");
 const adapted={};
 adapted.configure_deadline=G.configure_deadline;
 adapted.check_target=G.check_target;
 adapted.read_root_binding=G.read_root_binding;
 adapted.reserve_original=G.reserve_original;
 adapted.root_binding_expected=change(G.root_binding_expected,'"status": ZERO_ENTRY_POLICY["original_terminal_status"]','"status": authority["original_summary_row"]["status"]',"per-source original status");
 adapted.root_file_creation_authority=G.root_file_creation_authority.split("FFBA_ROOT_FULL_COLLISION_HELD_ZERO_CONTINUATION01_ADMISSIONS_V1").join(cfg.admission);
 adapted.root_file_creation_authority=change(adapted.root_file_creation_authority,'if len(ids) > 1 or len(ids) != len(set(ids))','if len(ids) > len(TARGET_SOURCES) or len(ids) != len(set(ids))',"two-source admission bound");
 adapted.api=change(F.api,
 '        or path == "/issues/comments/" + str(OWNER_ANCHOR)',
 '        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/6c50ae21375785baf7a50bb111901d632795f878.json?ref=main"\n        or path == "/contents/research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations/72f84996bd55006839ad1d316733b646d7b154b0.json?ref=main"\n        or path == "/issues/comments/" + str(OWNER_ANCHOR)',"exact two continuation GETs");
 let p=F.preflight;
 p=change(p,'            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX','            or M["global_source_entry_prefix"] != GLOBAL_ENTRY_PREFIX\n            or M["global_continuation_entry_prefix"] != CONTINUATION_PREFIX\n            or M["zero_entry_continuation_policy"] != ZERO_ENTRY_POLICY',"policy boundary");
 p=p.replace('"TWO_FRESH_LITERAL_INITIALIZATION_CANONICAL_FOUR_COPIES_NO_REPLAY"',JSON.stringify(cfg.disposition));
 p=p.replace('Exactly two fresh literal initialization sources are selected','Exactly two unchanged zero-entry literal initialization sources are selected');
 p=change(p,'        module_path(module, ".lean")',
 `        contract = ZERO_ENTRY_POLICY["source_contracts"][index - 1]
        if (CONTINUED_SOURCES != TARGET_SOURCES
                or contract["original_target_index"] != index or contract["current_target_index"] != index
                or target["entry_kind"] != "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION"
                or target["native_entries_at_preparation"] != 0
                or target["original_zero_entry"]["original_status"] != contract["original_status"]
                or target["original_zero_entry"]["original_native_entries"] != 0
                or target["original_zero_entry"]["original_global_binding"]["identity"] != contract["original_binding_identity"]):
            raise RuntimeError("Exact held source, distinct original status or original binding differs")
        module_path(module, ".lean")`,"held source scope");
 p=change(p,'    configure_deadline()\n',
 `    validate_zero_entry_evidence()
    for target in TARGETS:
        read_original_zero_entry_authority(target)
    assert_continuation_paths_absent()
    configure_deadline()
    SUMMARY["continued_source_ids"] = list(CONTINUED_SOURCES)
    SUMMARY["original_global_source_files_preserved"] = True
    SUMMARY["recursive_continuation"] = False
`,"original evidence and live paths");
 adapted.preflight=p;
 adapted.main=F.main.replace('"ORIGINAL_TWO_FRESH_LITERAL_INITIALIZATION_CHECK"','"ORIGINAL_TWO_UNCHANGED_LITERAL_INITIALIZATION_CONTINUATION_CHECK"');
 for(const[name,t]of Object.entries(adapted)){
   let old=F[name].split(oldStem).join(cfg.stem).split("FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1").join(cfg.admission);
   c=change(c,old,t,name);
 }
 const compact=JSON.stringify(policy);
 const globals='\nCONTINUED_SOURCES = TARGET_SOURCES\nCONTINUATION_PREFIX = "research/checkpoints/ffba-left-tail-verified52/original_source_entry_continuations"\nZERO_ENTRY_AUTHORITIES = {}\nZERO_ENTRY_CONTROLLER_BYTES = None\nZERO_ENTRY_POLICY = json.loads(r\\\'\\\'\\\''+compact+"\\'\\'\\')\nEXPECTED_ZERO_ENTRY_POLICY = json.loads(r\\'\\'\\'"+compact+"\\'\\'\\')\n";
 const fixedGlobals=globals.replaceAll("\\'","'");
 c=change(c,"\ndef ident(",fixedGlobals+"\ndef ident(","continuation globals");
 const additions=helper+["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"].map(n=>G[n]).join("");
 c=change(c,"\ndef preflight(", "\n"+additions+"def preflight(","continuation functions");
 return{controller:c,adapted_functions:Object.keys(adapted),added_functions:["validate_zero_entry_evidence","current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"]};
}
