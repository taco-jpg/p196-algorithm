function buildV3ScopeParts(input) {
 const {basis_controller:basis,functions:F,catalog:C,providers:P,config:cfg}=input;
 const parts={};
 function rep(s,old,value,label){const n=s.split(old).length-1;if(n!==1)throw Error(label+" match count "+n);return s.replace(old,value);}
 function edit(name,pairs){let s=F[name];for(const[a,b]of pairs)s=rep(s,a,b,name);parts[name]=s;}
 edit("validate_legacy_copy_catalog",[
 ['ORIGINAL196_LITERAL_INITIALIZATION_FOUR_COPY_CATALOG_V1','ORIGINAL196_PREBADGE_FIXED_CORRELATION_SEVEN_COPY_CATALOG_V1'],
 ['PROVIDERS["count"] != 4','PROVIDERS["count"] != 7'],
 ['PROVIDERS["compiled_proof_providers"] != []','PROVIDERS["compiled_proof_providers"] != [CORE_PROVIDER_SPEC]'],
 ['PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS]','PROVIDERS["topological_order"] != [p["module"] for p in PROVIDER_SPECS] + [CORE_PROVIDER_SPEC["module"]]'],
 ['PROVIDERS["required_union"] != 4','PROVIDERS["required_union"] != 7'],
 ['[1, 2, 3, 5]','[1, 2, 3, 5, 6, 7]'],
 ['Only the four literal canonical indices1,2,3,5 may be copied','Only six exact canonical indices1,2,3,5,6,7 and the separately qualified Core may be copied'],
 ['if len(available) != 4 or len(edges) != 3 or PROVIDERS["project_edges"] != edges:',
  'if (len(available) != 6 or len(edges) != 6\n            or PROVIDERS["project_edges"] != edges + [{"module": CORE_PROVIDER_SPEC["module"], "dependency": m} for m in CORE_PROVIDER_SPEC["imports"]]):'],
 ['Exact four-provider topology differs','Exact six-legacy plus one-Core provider topology differs'],
 ['    for provider, row in zip(PROVIDER_SPECS[6:], portability["rows"]):',
  '    for provider in (p for p in PROVIDER_SPECS if p["canonical_provider_index"] >= 7):\n        matches = [r for r in portability["rows"] if r["module"] == provider["module"]]\n        if len(matches) != 1:\n            raise RuntimeError("Missing unique selected original binary portability row")\n        row = matches[0]']
 ]);
 edit("hydrate_providers",[
 ['    validate_legacy_copy_catalog()',
  '    available = validate_legacy_copy_catalog()\n    original_core = validate_literal_core_original_pass(available)\n    core_physical = validate_literal_core_physical_copy(original_core)'],
 ['    if len(PROVIDER_PINS) != 4 or len(INITIAL_PROVIDER_MODULES) != 4:',
  '    provider = CORE_PROVIDER_SPEC\n    source = blob(provider["source"]["git_blob"])\n    checked(source, provider["source"], "Accepted LiteralCore copied source")\n    obj = blob(provider["transport"]["payload"]["git_blob"])\n    checked(obj, provider["object"], "Accepted LiteralCore exact original object")\n    restoration.append(install_provider(\n        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],\n        {"kind": "EXACT_ORIGINAL_LITERAL_CORE_THREE_GATE_PASS_COPY",\n         "original_receipt": CORE_EVIDENCE_PINS["original_receipt"],\n         "Root_adoption": CORE_EVIDENCE_PINS["Root_adoption"],\n         "physical_evidence": CORE_PHYSICAL_PINS, "retained_transport": provider["transport"],\n         "original_native_run": original_core["Root_adoption"]["run_id"],\n         "original_native_invocations": 1, "historical_zero_entry_invocations": 0,\n         "current_source_compiler_invocations": 0, "current_checker_invocations": 0,\n         "new_official_checker_credit": False, "no_compile": True, "no_replay": True}))\n    if len(PROVIDER_PINS) != 7 or len(INITIAL_PROVIDER_MODULES) != 7:'],
 ['Exact four canonical accepted providers are incomplete','Exact six legacy and one accepted Core providers are incomplete'],
 ['ORIGINAL196_LITERAL_INITIALIZATION_FOUR_CONTEXT_V1','ORIGINAL196_PREBADGE_FIXED_CORRELATION_SEVEN_CONTEXT_V1'],
 ['"accepted": 4, "owned_actual_PASS": 0','"accepted": 7, "owned_actual_PASS": 1']
 ]);
 edit("preflight",[
 ['TWO_FRESH_LITERAL_INITIALIZATION_CANONICAL_FOUR_COPIES_NO_REPLAY','THREE_FRESH_PREBADGE_FIXED_CORRELATION_SEVEN_COPIES_NO_REPLAY'],
 ['Exact two-source literal initialization catalog','Exact three-source prebadge fixed-correlation catalog'],
 ['Exact four canonical accepted copied providers','Exact six legacy and one accepted LiteralCore copied providers'],
 ['len(TARGETS) != 2 or len(TARGET_SPECS) != 2','len(TARGETS) != 3 or len(TARGET_SPECS) != 3'],
 ['Exactly two fresh literal initialization sources are selected','Exactly three fresh prebadge fixed-correlation sources are selected'],
 ['    available = validate_legacy_copy_catalog()',
  '    available = validate_legacy_copy_catalog()\n    original_core = validate_literal_core_original_pass(available)\n    validate_literal_core_physical_copy(original_core)\n    available.add(CORE_PROVIDER_SPEC["module"])'],
 ['CATALOG["audit_vector"] != [4, 3]','CATALOG["audit_vector"] != [17, 11, 9]'],
 ['Exact single selected-edge policy or ordered audit vector differs','Exact two selected edges or ordered audit vector differs'],
 ['"source_commit": HEAD, "targets": 2, "inline_audits": 7, "imported_audits": 7','"source_commit": HEAD, "targets": 3, "inline_audits": 37, "imported_audits": 37'],
 ['"accepted": 4, "owned_PASS": 0','"accepted": 7, "owned_PASS": 1']
 ]);
 edit("await_root_bindings",[['len(INITIAL_PROVIDER_MODULES) != 4','len(INITIAL_PROVIDER_MODULES) != 7']]);
 edit("root_file_creation_authority",[
 ['FFBA_ROOT_LITERAL_INITIALIZATION4_FIRST_ENTRY_ADMISSIONS_V1',cfg.admission_schema],
 ['if len(ids) > 1 or','if len(ids) > 3 or']
 ]);
 edit("upload_package",[['original196-literal-initialization-two-source-current4-artifact-only-',cfg.stem+'-']]);
 edit("preserve_initial_context",[
 ['EXACT_LITERAL_INITIALIZATION_FOUR_COPY_REFERENCE','EXACT_PREBADGE_FIXED_CORRELATION_SEVEN_COPY_REFERENCE'],
 ['"accepted_providers": 4, "original_FULL_PASS_providers": 0','"accepted_providers": 7, "original_FULL_PASS_providers": 1']
 ]);
 let pre=basis.slice(0,basis.indexOf("\ndef ident("));
 pre=rep(pre,"Two fresh literal initialization sources over four exact accepted canonical copies.","Three fresh prebadge fixed-correlation sources over seven exact accepted copies.","current docstring");
 pre=rep(pre,"The geometry consumer requires the same-run support FULL PASS before local entry.","The second and third sources require their same-run parent FULL PASS before local entry.","current dependency docstring");
 const globals={
  PREFIX:JSON.stringify(cfg.prefix),ROOT:'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(cfg.stem+"-")+' + RUN)',
  OWNER_ANCHOR:String(cfg.owner_anchor),CLAIM_MARKER:JSON.stringify(cfg.claim_marker),
  TARGET_SOURCES:'('+C.sources.map(t=>JSON.stringify(t.source_identity.git_blob)).join(", ")+')',
  ROOT_ADMISSION_BEGIN:JSON.stringify("<!-- "+cfg.admission_schema+" -->"),
  ROOT_ADMISSION_END:JSON.stringify("<!-- /"+cfg.admission_schema+" -->")
 };
 for(const[name,value]of Object.entries(globals)){
  const re=new RegExp("^"+name+" = [^\\n]+$","m"),m=pre.match(re);if(!m)throw Error("missing global "+name);pre=rep(pre,m[0],name+" = "+value,name);
 }
 const excluded=JSON.parse("["+pre.match(/^EXCLUDED_PRIOR_SOURCES = \(([^\n]+)\)$/m)[1]+"]");
 for(const x of ["6c50ae21375785baf7a50bb111901d632795f878","72f84996bd55006839ad1d316733b646d7b154b0","994a7e69a80cafe30ba2e1c873d86e76fa3ee70b","deefa852a33bb36b3453898fae41bbe482581f65","81c24ad8b1b0c5de670a61e5593f8c045ab45866"])if(!excluded.includes(x))excluded.push(x);
 pre=pre.replace(/^EXCLUDED_PRIOR_SOURCES = \([^\n]+\)$/m,"EXCLUDED_PRIOR_SOURCES = ("+excluded.map(JSON.stringify).join(", ")+")");
 const specs=C.sources.map(t=>({module:t.module,source:t.source_identity,imports:t.imports,audits:t.exact_ordered_audit_names,type_checks:t.imported_type_check_names,verification_scope:t.verification_scope,proof_claim:t.proof_claim,predecessor:t.predecessor}));
 for(const[name,value]of [["TARGET_SPECS",specs],["PROVIDER_SPECS",P.accepted_pairs]]){
  const re=new RegExp("^"+name+" = json.loads\\(r'''([\\s\\S]*?)'''\\)","m"),m=pre.match(re);if(!m)throw Error("missing data "+name);pre=rep(pre,m[0],name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')",name);
 }
 const appended='\nCORE_PROVIDER_SPEC = json.loads(r\'\'\''+JSON.stringify(P.compiled_proof_providers[0],null,2)+'\'\'\')\nCORE_EVIDENCE_PINS = json.loads(r\'\'\''+JSON.stringify(input.core_evidence_pins,null,2)+'\'\'\')\nCORE_PHYSICAL_PINS = json.loads(r\'\'\''+JSON.stringify(input.core_physical_pins,null,2)+'\'\'\')\n';
 pre+=appended;
 return {preamble:pre,functions:parts,excluded_prior_source_ids:excluded,target_specs:specs};
}
