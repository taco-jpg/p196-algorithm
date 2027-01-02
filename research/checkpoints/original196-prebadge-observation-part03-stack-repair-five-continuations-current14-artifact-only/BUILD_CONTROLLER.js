function buildObservationContinuationController(I){
 const U=I.utilities,F=U.pythonFunctionSpans(I.base),G=U.pythonFunctionSpans(I.mixed),spans=[];let out=I.base;
 function edit(role,before,after){const p=out.indexOf(before);if(p<0||out.indexOf(before,p+before.length)>=0)throw Error("Nonunique edit "+role);spans.push({role,offset_utf16:p,before,after});out=out.slice(0,p)+after+out.slice(p+before.length);}
 function fn(name,after){edit("function/"+name,F[name].text,after);}
 function jc(name,value){const c=U.pythonJSONConstant(out,name);edit("constant/"+name,c.before,name+" = json.loads("+JSON.stringify(JSON.stringify(value))+")");}
 const src=I.catalog.sources.map(t=>t.source_identity.git_blob),oldStem="original196-prebadge-observation-cache-and-remaining-nine-current11-artifact-only";
 const lineEdits=out.split("\n").filter(l=>l.includes(oldStem));
 if(lineEdits.length!==3)throw Error("Namespace count differs");
 for(let k=0;k<lineEdits.length;k++)edit("live-namespace/"+k,lineEdits[k],lineEdits[k].replaceAll(oldStem,I.stem));
 edit("description",out.slice(out.indexOf('"""'),out.indexOf('"""',out.indexOf('"""')+3)+3),'"""One fresh Observation Part03 repair and five original zero-entry continuations.\nFourteen exact accepted copies preserve their original qualification and physical custody.\nRoot alone freezes, activates and creates the fresh and first-continuation binding files.\nSix complete drivers retain 36 full types and 10 ordered imported axiom reports.\nAll native, HTTP and artifact limits remain unchanged; the finite entry cutoff may leave later subjects unentered.\n"""');
 const claimLine=out.split("\n").find(l=>l.startsWith("CLAIM_MARKER = "));
 edit("claim",claimLine,"CLAIM_MARKER = "+JSON.stringify(I.claim));
 const sourceLine=out.split("\n").find(l=>l.startsWith("TARGET_SOURCES = "));
 edit("selected-sources",sourceLine,"TARGET_SOURCES = ("+src.map(JSON.stringify).join(", ")+")");
 const excluded=out.split("\n").find(l=>l.startsWith("EXCLUDED_PRIOR_SOURCES = "));
 const oldIds=[...excluded.matchAll(/"([0-9a-f]{40})"/g)].map(m=>m[1]),add=I.cacheSpecs.map(p=>p.source.git_blob).concat("cddd907dc1982ad2c5556136a6f52c22d66882cc");
 const ex=[...new Set([...oldIds,...add])];if(src.some(s=>ex.includes(s)))throw Error("Selected ID excluded");
 edit("consumed-exclusions",excluded,"EXCLUDED_PRIOR_SOURCES = ("+ex.map(JSON.stringify).join(", ")+")");
 for(const [name,value]of [["ROOT_ADMISSION_BEGIN","<!-- "+I.admissionSchema+" -->"],["ROOT_ADMISSION_END","<!-- /"+I.admissionSchema+" -->"]]){const l=out.split("\n").find(l=>l.startsWith(name+" = "));edit("delimiter/"+name,l,name+" = "+JSON.stringify(value));}
 jc("TARGET_SPECS",I.specs);jc("IMPORTED_DRIVERS",I.drivers);jc("SOURCE_REVIEW",I.sourceReview);
 const globals=[
  "CACHE_PROVIDER_SPECS = json.loads("+JSON.stringify(JSON.stringify(I.cacheSpecs))+")",
  "CACHE_EVIDENCE_PINS = json.loads("+JSON.stringify(JSON.stringify(I.cacheEvidencePins))+")",
  "CACHE_PHYSICAL_PINS = json.loads("+JSON.stringify(JSON.stringify(I.cachePhysicalPins))+")",
  "CACHE_TRANSPORT_EXECUTIONS = json.loads("+JSON.stringify(JSON.stringify(I.cacheExecutions))+")",
  "CACHE_COPY_VALIDATED = False","CACHE_PHYSICAL_VALIDATED = False",
  "ZERO_ENTRY_POLICY_PIN = json.loads("+JSON.stringify(JSON.stringify(I.policyIdentity))+")",
  "ZERO_ENTRY_POLICY = json.loads("+JSON.stringify(JSON.stringify(I.policy))+")",
  "CONTINUED_SOURCES = ("+src.slice(1).map(JSON.stringify).join(", ")+")",
  "CONTINUATION_PREFIX = "+JSON.stringify(I.policy.continuation_entry_prefix),
  "CONTINUATION_ENTRY_PREFIX = CONTINUATION_PREFIX","ZERO_ENTRY_AUTHORITIES = {}","ZERO_ENTRY_CONTROLLER_BYTES = None",""
 ].join("\n");
 edit("new-exact-globals","def ident(data):",globals+"\ndef ident(data):");
 let f=F.validate_legacy_copy_catalog.text
 .replace("ORIGINAL196_OBSERVATION_CACHE_REMAINING_ELEVEN_COPY_CATALOG_V1",I.providers.schema)
 .replace('PROVIDERS["count"] != 11','PROVIDERS["count"] != 14')
 .replace('PROVIDERS["required_union"] != 11','PROVIDERS["required_union"] != 14')
 .replaceAll("[CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS","[CORE_PROVIDER_SPEC, SUPPORT_PROVIDER_SPEC, GEOMETRY_PROVIDER_SPEC] + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS")
 .replace('[p["module"] for p in OBSERVATION_PROVIDER_SPECS]','[p["module"] for p in OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS]')
 .replace("and five separately qualified original PASS copies","and eight separately qualified original PASS copies").replace("Exact eleven-provider topology","Exact fourteen-provider topology");
 fn("validate_legacy_copy_catalog",f);
 for(const n of ["validate_literal_core_original_pass","validate_causal_support_original_pass","validate_fixed_geometry_original_pass"]){
  f=F[n].text.replaceAll(" + OBSERVATION_PROVIDER_SPECS"," + OBSERVATION_PROVIDER_SPECS + CACHE_PROVIDER_SPECS");fn(n,f);
 }
 f=F.validate_observation_original_pass.text.replace('PROVIDERS["compiled_proof_providers"] == legacy + [p1, p2]','PROVIDERS["compiled_proof_providers"] == legacy + [p1, p2] + CACHE_PROVIDER_SPECS').replace("exact current eleven copied rows","exact current fourteen copied rows");
 fn("validate_observation_original_pass",f);
 const afterObs='    available.update(p["module"] for p in OBSERVATION_PROVIDER_SPECS)\n';
 const cacheQualification=afterObs+'    original_caches = validate_observation_cache_original_pass(available)\n    validate_observation_cache_physical_copies(original_caches)\n    available.update(p["module"] for p in CACHE_PROVIDER_SPECS)\n';
 f=F.hydrate_providers.text.replace(afterObs,cacheQualification);
 const cacheInstall=String.raw`    for i, provider in enumerate(CACHE_PROVIDER_SPECS):
        source = blob(provider["source"]["git_blob"])
        checked(source, provider["source"], "Accepted Observation cache copied source")
        transport = provider["transport"]
        payload = blob(transport["payload"]["git_blob"])
        checked(payload, transport["payload"], "Accepted cache exact compressed payload")
        if transport["kind"] != "BOUNDED_ZLIB_GIT":
            raise RuntimeError("Unreviewed cache copied-object transport")
        decoder = zlib.decompressobj()
        obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
        if (len(obj) != provider["object"]["bytes"] or not decoder.eof
                or decoder.unused_data or decoder.unconsumed_tail):
            raise RuntimeError("Cache compressed stream is truncated, oversized or has trailing data")
        checked(obj, provider["object"], "Same original accepted cache object")
        name = ["cache_terminal_receipt", "cache_middle_receipt", "cache_start_receipt"][i]
        restoration.append(install_provider(
            provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
            {"kind": "EXACT_ORIGINAL_OBSERVATION_CACHE_THREE_GATE_FULL_TYPE_PASS_COPY",
             "original_receipt": CACHE_EVIDENCE_PINS[name],
             "Root_adoption": CACHE_EVIDENCE_PINS["Root_adoption"],
             "original_actual_authority": CACHE_EVIDENCE_PINS["original_actual_authority"],
             "physical_evidence": CACHE_PHYSICAL_PINS[i], "retained_transport": transport,
             "original_entry_kind": "FRESH_ORIGINAL", "original_native_invocations": 1,
             "full_imported_type_count": [73, 148, 274][i],
             "source_axiom_report_count": [0, 0, 3][i], "imported_axiom_report_count": [0, 0, 3][i],
             "current_source_compiler_invocations": 0, "current_checker_invocations": 0,
             "new_official_checker_credit": False, "no_compile": True, "no_replay": True}))
`;
 f=f.replace('    if len(PROVIDER_PINS) != 11 or len(INITIAL_PROVIDER_MODULES) != 11:\n',cacheInstall+'    if len(PROVIDER_PINS) != 14 or len(INITIAL_PROVIDER_MODULES) != 14:\n')
 .replace("Exact eleven accepted copied providers","Exact fourteen accepted copied providers").replace("ORIGINAL196_OBSERVATION_CACHE_REMAINING_ELEVEN_CONTEXT_V1","ORIGINAL196_OBSERVATION_STACK_REPAIR_FOURTEEN_CONTEXT_V1").replace('"owned_actual_PASS": 5','"owned_actual_PASS": 8');
 fn("hydrate_providers",f);
 const newBodies=I.cacheOriginalHelper+I.cachePhysicalHelper+I.zeroHelper+["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process"].map(n=>G[n].text).join("");
 edit("new-record-and-process-guards","def hydrate_providers():",newBodies+"def hydrate_providers():");
 fn("configure_deadline",G.configure_deadline.text);
 f=F.preflight.text
 .replace('M["unentered_original_admissions"] != []','M["unentered_original_admissions"] != list(CONTINUED_SOURCES)')
 .replace("NINE_FRESH_OBSERVATION_CACHE_AND_REMAINING_EXACT_CURRENT11_NO_REPLAY","ONE_FRESH_OBSERVATION_REPAIR_AND_FIVE_ORIGINAL_ZERO_ENTRY_CONTINUATIONS_CURRENT14_NO_REPLAY")
 .replace("Exact cache-four and unchanged-five closed source reviews","Exact repaired Part03 and unchanged-five closed source reviews")
 .replace("Exact nine reviewed Observation source catalog","Exact six reviewed Observation source catalog").replace("Exact eleven original accepted copied-provider catalog","Exact fourteen original accepted copied-provider catalog")
 .replace('CATALOG["schema"] != "FFBA_PADDED_ARTIFACT_ONLY_SOURCE_CATALOG_V1"','CATALOG["schema"] != '+JSON.stringify(I.catalog.schema))
 .replace("len(TARGETS) != 9 or len(TARGET_SPECS) != 9","len(TARGETS) != 6 or len(TARGET_SPECS) != 6")
 .replace("Exactly cache four and unchanged remaining five are selected","Exactly one fresh repaired Part03 and five unchanged continuations are selected")
 .replace(afterObs,cacheQualification)
 .replace('target["original_catalog_sequence"] is not None','target["original_catalog_sequence"] != (None if index == 1 else index + 3)')
 .replace('target["entry_kind"] != specification["entry_kind"] or target["entry_kind"] != "FRESH_ORIGINAL"','target["entry_kind"] != specification["entry_kind"]\n                or target["entry_kind"] != ("FRESH_ORIGINAL" if index == 1 else "ORIGINAL_UNCHANGED_ZERO_ENTRY_CONTINUATION")')
 .replace("Exact fresh source/audit/scope/order changed","Exact source/audit/scope/order/first-entry kind changed")
 .replace('CATALOG["audit_vector"] != [0, 0, 3, 1, 0, 0, 0, 0, 9]','CATALOG["audit_vector"] != [1, 0, 0, 0, 0, 9]')
 .replace('CATALOG["imported_full_type_vector"] != [73, 148, 274, 1, 4, 4, 4, 4, 19]','CATALOG["imported_full_type_vector"] != [1, 4, 4, 4, 4, 19]')
 .replace("Exact eight-edge Observation policy","Exact five-edge Observation policy")
 .replace('    configure_deadline()\n','    validate_zero_entry_evidence()\n    assert_continuation_paths_absent()\n    configure_deadline()\n')
 .replace('"targets": 9, "inline_audits": 13, "imported_audits": 13','"targets": 6, "inline_audits": 10, "imported_audits": 10')
 .replace('"imported_full_type_assertions": 531, "source_diagnostic_lines": 178','"imported_full_type_assertions": 36, "source_diagnostic_lines": 222')
 .replace('"accepted": 6, "owned_PASS": 5','"accepted": 6, "owned_PASS": 8');
 fn("preflight",f);
 f=F.api.text.replace('        or path == "/issues/comments/" + str(OWNER_ANCHOR)','        or re.fullmatch(r"/contents/" + re.escape(CONTINUATION_PREFIX)\n                        + r"/(?:" + "|".join(CONTINUED_SOURCES) + r")\\.json\\?ref=main", path)\n        or path == "/issues/comments/" + str(OWNER_ANCHOR)');
 fn("api",f);
 for(const n of ["root_binding_expected","read_root_binding","reserve_original"])fn(n,G[n].text);
 fn("root_file_creation_authority",G.root_file_creation_authority.text.replace("FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1",I.admissionSchema));
 fn("await_root_bindings",F.await_root_bindings.text.replace("len(INITIAL_PROVIDER_MODULES) != 11","len(INITIAL_PROVIDER_MODULES) != 14"));
 f=G.check_target.text.replace('    name = "target" + str(index).zfill(3)','    type_names = (target["full_imported_type_names"]\n                  if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX"\n                  else target["imported_type_check_names"])\n    name = "target" + str(index).zfill(3)')
 .replaceAll('"expected_existing_api_type_checks": target["imported_type_check_names"]','"expected_existing_api_type_checks": type_names')
 .replaceAll('"names": target["imported_type_check_names"]','"names": type_names')
 .replaceAll('"imported_api_type_checks": target["imported_type_check_names"]','"imported_api_type_checks": type_names')
 .replace('"command_template": "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS"','"command_template": ("LITERAL_REVIEWED_FULL_TYPE_EXAMPLES_AND_EXACT_ORDERED_AXIOM_REPORTS"\n                                     if target["verification_scope"] == "FRESH_REVIEWED_ORIGINAL196_STRUCTURAL_PREFIX"\n                                     else "LITERAL_REVIEWED_CHECK_AND_PRINT_AXIOMS")');
 fn("check_target",f);
 fn("preserve_initial_context",F.preserve_initial_context.text.replace("EXACT_OBSERVATION_ELEVEN_COPY_REFERENCE","EXACT_OBSERVATION_FOURTEEN_COPY_REFERENCE").replace('"original_FULL_PASS_providers": 5','"original_FULL_PASS_providers": 8'));
 fn("main",F.main.text.replace("EXACT_ELEVEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_FOURTEEN_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_NINE_FRESH_OBSERVATION_CACHE_AND_REMAINING_CHECK","ORIGINAL_ONE_FRESH_AND_FIVE_HELD_OBSERVATION_CHECKS"));
 let restored=out;
 for(const e of [...spans].reverse()){if(restored.slice(e.offset_utf16,e.offset_utf16+e.after.length)!==e.after)throw Error("Inverse span "+e.role);restored=restored.slice(0,e.offset_utf16)+e.before+restored.slice(e.offset_utf16+e.after.length);}
 if(restored!==I.base)throw Error("Whole inverse differs");
 return {controller:out,spans,excluded:ex};
}