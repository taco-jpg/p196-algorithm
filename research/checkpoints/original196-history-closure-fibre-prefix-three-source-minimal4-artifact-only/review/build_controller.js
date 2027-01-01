function buildHistoryFibreController(x){
 const spans=[];let c=x.base;
 const rep=(label,before,after)=>{if(c.split(before).length!==2)throw Error("nonunique "+label);spans.push({index:spans.length+1,label,before,after,before_identity:x.id(before),after_identity:x.id(after)});c=c.replace(before,after);};
 const fn=n=>{const a=c.indexOf("def "+n+"("),b=c.indexOf("\ndef ",a+5);if(a<0)throw Error(n);return c.slice(a,b<0?c.length:b);};
 const adapt=(n,rs)=>{const a=fn(n);let b=a;for(const [old,nw]of rs){if(b.split(old).length!==2)throw Error("function "+n+" / "+old);b=b.replace(old,nw);}rep(n,a,b);};
 const oldSlug="original196-mod11-count-nine-two-source-minimal2-artifact-only",slug="original196-history-closure-fibre-prefix-three-source-minimal4-artifact-only",prefix="research/checkpoints/"+slug,claim="ORIGINAL196_HISTORY_CLOSURE_FIBRE_PREFIX_THREE_SOURCE_MINIMAL4_ARTIFACT_ONLY_HOSTED_RESERVED";
 rep("description",'"""Measured mod11 proof-cost repair and count-nine obstruction, two exact accepted copied providers, no selected edges.','"""Repaired history closure, repaired subset inverse and prefix matching; four exact copied providers, edge3<-2.');
 rep("prefix",'PREFIX = "research/checkpoints/'+oldSlug+'"','PREFIX = "'+prefix+'"');
 rep("workspace",'ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+oldSlug+'-" + RUN)','ROOT = Path(os.environ["RUNNER_TEMP"]) / ("'+slug+'-" + RUN)');
 rep("claim marker",'CLAIM_MARKER = "ORIGINAL196_MOD11_COUNT_NINE_TWO_SOURCE_MINIMAL2_ARTIFACT_ONLY_HOSTED_RESERVED"','CLAIM_MARKER = "'+claim+'"');
 rep("source sequence",c.match(/^TARGET_SOURCES = .+$/m)[0],"TARGET_SOURCES = ("+x.specs.map(t=>JSON.stringify(t.source.git_blob)).join(", ")+")");
 const el=c.match(/^EXCLUDED_PRIOR_SOURCES = .+$/m)[0],excluded=[...new Set([...el.matchAll(/"([0-9a-f]{40})"/g)].map(m=>m[1]).concat(x.excluded_additions))];
 rep("accepted/consumed exclusions",el,"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(v=>JSON.stringify(v)).join(", ")+")");
 const sa=c.indexOf("TARGET_SPECS = json.loads(r'''"),sb=c.indexOf("''')",sa)+4;
 rep("three source specifications",c.slice(sa,sb),"TARGET_SPECS = json.loads(r'''"+JSON.stringify(x.specs,null,2)+"''')");
 const py=(n,v)=>n+" = json.loads(r'''"+JSON.stringify(v,null,2)+"''')\n";
 const globals=py("MOD11_PROVIDER_SPEC",x.mod11_provider)+py("MOD11_COPY_POLICY_PIN",x.mod11_policy_pin)+py("MOD11_COPY_POLICY",x.mod11_policy)+"MOD11_COPY_VALIDATED = False\n"+py("HISTORY_PROVIDER_SPEC",x.history_provider)+py("HISTORY_EVIDENCE_PINS",x.history_evidence_pins)+"HISTORY_COPY_VALIDATED = False\n"+py("LEGACY_PROVIDER_CATALOG_PIN",x.legacy_provider_pin)+"\n";
 rep("two exact original proof-copy authorities","def ident(data):",globals+"def ident(data):");
 const ml=x.mod11_validator.replace('PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC]','PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]');
 if(ml===x.mod11_validator)throw Error("mod11 current list");
 rep("original proof-copy validators","def validate_legacy_copy_catalog():",ml.trimEnd()+"\n\n"+x.history_validator.trimEnd()+"\n\ndef validate_legacy_copy_catalog():");
 const ext=`    if PROVIDERS["legacy_provider_catalog"] != LEGACY_PROVIDER_CATALOG_PIN:
        raise RuntimeError("Literal accepted legacy provider catalog differs")
    validate_mod11_original_pass()
    validate_history_original_pass()
    if MOD11_COPY_VALIDATED is not True or HISTORY_COPY_VALIDATED is not True:
        raise RuntimeError("Both original FULL PASS copied authorities must validate")
    for provider in (MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC):
        if provider["module"] in available:
            raise RuntimeError("Original FULL PASS provider shadows a copied module")
        for imported in provider["imports"]:
            if imported not in available:
                raise RuntimeError("Original FULL PASS provider import closure is incomplete")
            edges.append({"module": provider["module"], "dependency": imported})
        available.add(provider["module"])
    if len(available) != 4 or PROVIDERS["project_edges"] != edges:
        raise RuntimeError("Exact four-provider import topology differs")
    return available`;
 adapt("validate_legacy_copy_catalog",[
 ['PROVIDERS["schema"] != "ORIGINAL196_EXACT_LEGACY_COPY_CATALOG_V1"','PROVIDERS["schema"] != "ORIGINAL196_EXACT_LEGACY_PLUS_FULL_PASS_COPY_CATALOG_V1"'],
 ['PROVIDERS["count"] != 2','PROVIDERS["count"] != 4'],['PROVIDERS["compiled_proof_providers"] != []','PROVIDERS["compiled_proof_providers"] != [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]'],
 ['[p["module"] for p in PROVIDER_SPECS]','[p["module"] for p in PROVIDER_SPECS + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]]'],
 ['PROVIDERS["required_union"] != 2','PROVIDERS["required_union"] != 4'],['Only the exact two accepted Git-copied source/object pairs are selected','Only the exact four accepted Git-copied source/object pairs are selected'],
 ['if len(available) != 2 or len(edges) != 1 or PROVIDERS["project_edges"] != edges:','if len(available) != 2 or len(edges) != 1:'],['    return available',ext]]);
 adapt("hydrate_providers",[
 ["for provider in PROVIDER_SPECS:","for provider in PROVIDER_SPECS + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]:"],
 ['        restoration.append(install_provider(','        if provider == MOD11_PROVIDER_SPEC:\n            origin = validate_mod11_original_pass()\n        elif provider == HISTORY_PROVIDER_SPEC:\n            origin = validate_history_original_pass()\n        else:\n            origin = {"kind": "EXACT_RETIMING628_ACCEPTED_COPY",\n                      "original_receipt": COPY_AUTHORITIES["retiming628"],\n                      "original_registry": COPY_AUTHORITIES["providers528"], "retained_transport": transport,\n                      "no_compile": True, "no_replay": True}\n        restoration.append(install_provider('],
 ['{"kind": "EXACT_RETIMING628_ACCEPTED_COPY", "original_receipt": COPY_AUTHORITIES["retiming628"],\n             "original_registry": COPY_AUTHORITIES["providers528"], "retained_transport": transport,\n             "no_compile": True, "no_replay": True}))','origin))'],
 ['if len(PROVIDER_PINS) != 2 or len(INITIAL_PROVIDER_MODULES) != 2:','if len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4:'],
 ['Exact two accepted copy-only providers are incomplete','Exact four accepted copy-only providers are incomplete'],
 ['ORIGINAL196_TWO_RESTORED_PROVIDER_CONTEXT_V1','ORIGINAL196_FOUR_RESTORED_PROVIDER_CONTEXT_V1'],['"accepted": 2, "owned_actual_PASS": 0','"accepted": 2, "owned_actual_PASS": 2']]);
 adapt("preflight",[
 ['FRESH_MOD11_COST_REPAIR_AND_COUNT_NINE_CERTIFICATE_NO_SELECTED_EDGES_NO_ACCEPTED_REPLAY','FRESH_HISTORY_CLOSURE_INVERSE_PREFIX_THREE_EDGE3_FROM2_NO_ACCEPTED_REPLAY'],
 ['Exact original196 mod11 and count-nine two-source catalog','Exact repaired history closure and subset-fibre three-source catalog'],['Exact two-provider copy catalog','Exact four-provider copy catalog'],
 ['len(TARGETS) != 2 or len(TARGET_SPECS) != 2','len(TARGETS) != 3 or len(TARGET_SPECS) != 3'],
 ['Exactly the two independently reviewed original196 mod11 and count-nine sources are selected','Exactly the three reviewed history closure and subset-fibre sources are selected'],
 ['all_providers = PROVIDERS["accepted_pairs"]','all_providers = PROVIDERS["accepted_pairs"] + PROVIDERS["compiled_proof_providers"]'],
 ['expected_edges = []','expected_edges = '+JSON.stringify(x.edges)],['CATALOG["audit_vector"] != [6, 4]','CATALOG["audit_vector"] != [3, 5, 9]'],
 ['Exact selected dependency policy or ten ordered audits differ','Exact selected dependency policy or seventeen ordered audits differ'],
 ['"source_commit": HEAD, "targets": 2, "inline_audits": 10, "imported_audits": 10,','"source_commit": HEAD, "targets": 3, "inline_audits": 17, "imported_audits": 17,'],
 ['"accepted": 2, "owned_PASS": 0','"accepted": 2, "owned_PASS": 2']]);
 adapt("preserve_initial_context",[['EXACT_TWO_ORIGINAL196_ACCEPTED_COPY_ONLY_REFERENCE','EXACT_FOUR_ORIGINAL196_ACCEPTED_COPY_ONLY_REFERENCE'],['"accepted_providers": 2, "original_FULL_PASS_providers": 0','"accepted_providers": 2, "original_FULL_PASS_providers": 2']]);
 adapt("upload_package",[[oldSlug+"-",slug+"-"]]);adapt("root_file_creation_authority",[["if len(ids) > 2","if len(ids) > 3"]]);adapt("await_root_bindings",[["len(INITIAL_PROVIDER_MODULES) != 2","len(INITIAL_PROVIDER_MODULES) != 4"]]);
 let inverse=c;for(const s of [...spans].reverse()){if(inverse.split(s.after).length!==2)throw Error("inverse "+s.label);inverse=inverse.replace(s.after,s.before);}if(inverse!==x.base)throw Error("inverse mismatch");
 return{controller:c,spans,excluded,mod11_validator:ml,prefix,slug,claim};
}
