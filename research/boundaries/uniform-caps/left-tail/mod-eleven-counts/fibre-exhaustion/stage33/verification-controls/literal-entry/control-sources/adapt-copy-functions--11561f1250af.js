function adaptLiteral33CopyFunctions(basis, legacyBasis, mod11Body) {
 const get=(s,n)=>{const m=new RegExp("^def "+n+"\\(","m").exec(s);if(!m)throw Error(n);const e=s.indexOf("\ndef ",m.index+1);return s.slice(m.index,e<0?s.length:e).trimEnd()+"\n";};
 const rep=(s,a,b)=>{if(s.split(a).length!==2)throw Error("exact replacement "+a.slice(0,100));return s.replace(a,b);};
 const f={};
 let s=get(legacyBasis,"validate_legacy_copy_catalog");
 for(const [a,b]of[
 ["ORIGINAL196_PREBADGE_GEOMETRY_OBSERVATION_EIGHT_COPY_CATALOG_V1","ORIGINAL196_LITERAL_STAGE33_FOUR_COPY_CATALOG_V1"],
 ['PROVIDERS["count"] != 8','PROVIDERS["count"] != 4'],
 ['PROVIDERS["compiled_proof_providers"] != [CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC]','PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC]'],
 ['[CORE_PROVIDER_SPEC["module"], SUPPORT_PROVIDER_SPEC["module"]]','[MOD11_PROVIDER_SPEC["module"], WORDS_PROVIDER_SPEC["module"]]'],
 ['PROVIDERS["required_union"] != 8','PROVIDERS["required_union"] != 4'],
 ['[1, 2, 3, 5, 6, 7]','[1, 2]'],
 ["Only six exact canonical indices1,2,3,5,6,7 and the separately qualified Core and CausalSupport may be copied","Only exact canonical Foundation/Defs and the separately qualified seed1da8 and Words544a may be copied"],
 ['len(available) != 6 or len(edges) != 6','len(available) != 2 or len(edges) != 1'],
 ['for p in (CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC) for m in p["imports"]','for p in (MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC) for m in p["imports"]'],
 ["Exact six-legacy plus Core and CausalSupport provider topology differs","Exact Foundation/Defs plus seed1da8 and Words544a topology differs"]
 ])s=rep(s,a,b);
 s=rep(s,"    return available\n","    validate_mod11_original_pass()\n    available.add(MOD11_PROVIDER_SPEC[\"module\"])\n    validate_stage33_words_original(available)\n    available.add(WORDS_PROVIDER_SPEC[\"module\"])\n    if len(available) != 4:\n        raise RuntimeError(\"Exact four copied modules are required\")\n    return available\n");
 f.validate_legacy_copy_catalog=s;
 s=get(basis,"hydrate_providers");
 s=rep(s,'    original17, _ = pinned_json(CURRENT_PROVIDER_AUTHORITY_PINS["original17_catalog"],\n                                "Complete original qualification for copied-context evidence")',
 '    canonical, _ = pinned_json(COPY_AUTHORITIES["current_provider_catalog"],\n                               "Complete original qualification for the two canonical copies")');
 s=rep(s,"        if index <= 12:","        if index <= 2:");
 s=rep(s,'original17["canonical_provider_records"][index - 1]','canonical["providers"][index - 1]');
 s=rep(s,'        else:\n            evidence = {','        elif provider["module"] == MOD11_PROVIDER_SPEC["module"]:\n            evidence = validate_mod11_original_pass()\n        else:\n            evidence = {');
 s=rep(s,"if len(PROVIDER_PINS) != 26 or len(INITIAL_PROVIDER_MODULES) != 26:","if len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4:");
 s=rep(s,"The exact twenty-six copied providers are incomplete","The exact four copied providers are incomplete");
 const at=s.indexOf('    write_json("provider_context_index.json", {');if(at<0)throw Error("context tail");
 s=s.slice(0,at)+String.raw`    write_json("provider_context_index.json", {
        "schema": "P196_LITERAL_STAGE33_FOUR_COPY_CONTEXT_V1",
        "accepted": 2, "owned_actual_PASS": 2, "native_inline_only": 0, "installed": restoration,
        "original_authorities": COPY_AUTHORITIES, "archive_donor_downloads": 0,
        "mod11_copy_authority": MOD11_COPY_POLICY_PIN,
        "words_original_evidence": WORDS_EVIDENCE_PINS,
        "accepted_compiles": 0, "accepted_replays": 0,
        "owned_provider_compiles": 0, "owned_provider_replays": 0,
        "native_inline_provider_compiles": 0, "native_inline_provider_replays": 0,
    })
    return restoration
`;
 f.hydrate_providers=s;
 s=rep(mod11Body,"len(PROVIDER_SPECS) != 10","len(PROVIDER_SPECS) != 2");
 s=rep(s,'PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC]','PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, WORDS_PROVIDER_SPEC]');
 f.validate_mod11_original_pass=s;
 s=get(basis,"validate_stage33_words_original");s=rep(s,"len(available) != 22","len(available) != 3");f.validate_stage33_words_original=s;
 return f;
}
