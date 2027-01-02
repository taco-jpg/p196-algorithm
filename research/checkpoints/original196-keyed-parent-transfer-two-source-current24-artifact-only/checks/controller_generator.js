function buildController(I,U,H){
 let code=I.basis,ops=[];const original=code,D=I.data,C=D.catalog,scope=D.scope;
 const replace=(before,after,label)=>{if(before===after)return;const n=code.split(before).length-1;if(n!==1)throw Error(label+" expected unique, got "+n);const start=code.indexOf(before);ops.push({label,start_utf16:start,before,after});code=code.slice(0,start)+after+code.slice(start+before.length);};
 const line=(name,value)=>{const m=code.match(new RegExp("^"+name+" = .*?$","m"));if(!m)throw Error("Missing line "+name);replace(m[0],name+" = "+value,"global/"+name);};
 const json=(name,value,newName=name)=>{const m=U.pythonJSONConstant(code,name);replace(m.before,newName+" = json.loads("+JSON.stringify(JSON.stringify(value))+")","data/"+name);};
 const func=(name,fn)=>{const old=U.pythonFunctionSpans(code)[name];if(!old)throw Error("Missing function "+name);replace(old.text,typeof fn==="function"?fn(old.text):fn,"function/"+name);};
 const once=(s,a,b)=>{if(s.split(a).length!==2)throw Error("Function span not unique: "+a);return s.replace(a,b);};
 replace(code.slice(0,code.indexOf("import base64")),'#!/usr/bin/env python3\n"""Two exact keyed-parent sources over twenty-four original accepted copied providers.\nINERT_PREPARATION_REQUIRES_DISTINCT_ROOT_CONTROL. Root alone freezes and creates authority.\nOriginal b87 has one unused first continuation; fresh aecf consumes its same-run full PASS.\nThe unchanged Bad original rejection and separate corrected-evidence acceptance remain distinct.\n"""\n',"module/docstring");
 line("PREFIX",JSON.stringify(scope.prefix));line("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ('+JSON.stringify(scope.stem+"-")+' + RUN)');
 line("CLAIM_MARKER",JSON.stringify(scope.claim));line("TARGET_SOURCES","("+scope.sourceIDs.map(JSON.stringify).join(", ")+")");
 const oldExcluded=[...code.match(/^EXCLUDED_PRIOR_SOURCES = (.*)$/m)[1].matchAll(/"([0-9a-f]{40})"/g)].map(x=>x[1]);
 const excluded=[...new Set([...oldExcluded,"08a08efcb18dd68cc75d03d783bac603433e2f53","f66276ad5134aef8292251d85c426f079b8e161d","b832173d2245d747840f2706c2589c1295170d18"])];
 if(scope.sourceIDs.some(x=>excluded.includes(x)))throw Error("selected protected by exclusion");
 line("EXCLUDED_PRIOR_SOURCES","("+excluded.map(JSON.stringify).join(", ")+")");
 line("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+scope.admission_schema+" -->"));line("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+scope.admission_schema+" -->"));
 const specs=C.sources.map(s=>({module:s.module,source:s.source_identity,imports:s.imports,audits:s.exact_ordered_audit_names,imported_audits:s.exact_ordered_imported_audit_names,type_checks:[],verification_scope:s.verification_scope,proof_claim:s.proof_claim,predecessor:s.predecessor,entry_kind:s.entry_kind,full_imported_type_assertions:s.full_imported_type_assertions,imported_driver:s.imported_audit_source_identity,diagnostic_directives:[]}));
 json("TARGET_SPECS",specs);
 json("TYPED_DRIVER_SPECS",Object.fromEntries(C.sources.map(s=>[s.module,{bindings:s.audit_bindings,text:s.imported_audit_source_utf8,identity:s.imported_audit_source_identity}])));
 json("SOURCE_DIAGNOSTICS",{schema:"P196_KEYED_PARENT_TWO_CURRENT24_EXACT_DIAGNOSTICS_V1",source_manifest:I.catalogPin,allowed_commands:["check"],excluded_commands:["eval","reduce"],sources:C.sources.map(s=>s.diagnostics)});
 json("SELECTED_DEPENDENCY_EDGES",C.selected_target_dependencies);
 json("SAFE_PROVIDER_SPEC",D.bad,"BAD_PROVIDER_SPEC");json("SAFE_EVIDENCE_PINS",D.evidence,"BAD_EVIDENCE_PINS");
 json("ZERO_ENTRY_POLICY_PIN",I.policyPin);
 line("COMPILED_PROVIDER_SPECS",'WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1] + CURRENT17_COPIED_PROVIDERS[1:] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC, BAD_PROVIDER_SPEC]');
 replace("\nSAFE_COPY_VALIDATED = False","\nBAD_COPY_VALIDATED = False\nBAD_PHYSICAL_VALIDATED = False\nBAD_PROVIDER_SPECS = [BAD_PROVIDER_SPEC]\nBAD_PHYSICAL_PINS = json.loads("+JSON.stringify(JSON.stringify([D.physical]))+")\nBAD_TRANSPORT_EXECUTIONS = json.loads("+JSON.stringify(JSON.stringify([D.execution]))+")","global/Bad-physical-interface");
 line("CONTINUED_SOURCES","("+JSON.stringify(scope.sourceIDs[0])+",)");
 json("ZERO_ENTRY_POLICY",I.policy);
 func("validate_zero_entry_evidence",I.zeroHelper);
 func("validate_safe_ancestry_original_pass",I.originalHelper+I.physicalHelper);
 func("validate_legacy_copy_catalog",s=>{
  s=once(s,"P196_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_EXACT_COPY_CONTEXT_V1",D.providers.schema);
  s=once(s,'(PART02_PROVIDER_SPEC, validate_part02_original_pass),\n                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):', '(PART02_PROVIDER_SPEC, validate_part02_original_pass)):');
  s=once(s,'    proof_edges = [{"module": p["module"], "dependency": i}',String.raw`    provider = BAD_PROVIDER_SPEC
    if provider["module"] in available or any(i not in available for i in provider["imports"]):
        raise RuntimeError("Accepted BadSingleton copy is not topologically closed")
    bad_original = validate_bad_singleton_original_pass()
    validate_bad_singleton_physical_copy(bad_original)
    available.add(provider["module"])
    proof_edges = [{"module": p["module"], "dependency": i}`);
  s=once(s,"len(proof_edges) != 15","len(proof_edges) != 16");return s;
 });
 func("hydrate_providers",s=>{
  s=once(s,'(PART02_PROVIDER_SPEC, validate_part02_original_pass),\n                                (SAFE_PROVIDER_SPEC, validate_safe_ancestry_original_pass)):', '(PART02_PROVIDER_SPEC, validate_part02_original_pass)):');
  s=once(s,'    if len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24:',String.raw`    provider = BAD_PROVIDER_SPEC
    source = blob(provider["source"]["git_blob"])
    checked(source, provider["source"], provider["module"] + " copied source")
    bad_original = validate_bad_singleton_original_pass()
    validate_bad_singleton_physical_copy(bad_original)
    transport = provider["transport"]
    payload = blob(transport["payload"]["git_blob"])
    checked(payload, transport["payload"], provider["module"] + " exact retained compressed payload")
    decoder = zlib.decompressobj()
    obj = decoder.decompress(payload, transport["maximum_decoded_bytes"])
    if (len(obj) != provider["object"]["bytes"] or not decoder.eof
            or decoder.unused_data or decoder.unconsumed_tail or decoder.flush()):
        raise RuntimeError("Bad compressed carrier is truncated, oversized or has trailing data")
    checked(obj, provider["object"], provider["module"] + " same original accepted object")
    restoration.append(install_provider(
        provider["module"], source, obj, provider["source"], provider["object"], provider["imports"],
        {"kind":"EXACT_ORIGINAL_BAD_SINGLETON_CORRECTED_METADATA_THREE_GATE_PASS_COPY",
         "original_evidence":BAD_EVIDENCE_PINS, "physical_evidence":BAD_PHYSICAL_PINS,
         "original_controller_status":"IMPORTED_AXIOM_AUDIT_REJECTED",
         "separate_corrected_original_evidence_acceptance":True, "original_source_invocations":1,
         "current_source_compiler_invocations":0,"current_checker_invocations":0,
         "retained_transport":transport,"no_compile":True,"no_replay":True}))
    if len(PROVIDER_PINS) != 24 or len(INITIAL_PROVIDER_MODULES) != 24:`);
  s=s.replace("ORIGINAL196_GAP_BAD_ATTACHMENT_KEYED_CURRENT24_PROVIDER_CONTEXT_V1","ORIGINAL196_KEYED_PARENT_TWO_CURRENT24_PROVIDER_CONTEXT_V1");
  s=once(s,'"safe_original_and_physical_evidence": SAFE_EVIDENCE_PINS,','"bad_original_evidence": BAD_EVIDENCE_PINS,\n        "bad_physical_evidence": BAD_PHYSICAL_PINS,');return s;
 });
 func("preflight",s=>{
  const pairs=[
   ['M["unentered_original_admissions"] != []','M["unentered_original_admissions"] != list(CONTINUED_SOURCES)'],
   ['THREE_FRESH_SUBJECTS_ONE_ORIGINAL_HELD_ATTACHMENT_CURRENT24','ONE_HELD_FIRST_CONTINUATION_ONE_FRESH_KEYED_PARENT_CURRENT24'],
   ['Exact Gap Bad held attachment and keyed catalog','Exact keyed-parent continuation and fresh attachment catalog'],
   ['P196_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_CATALOG_V1',C.schema],
   ['len(TARGETS) != 4 or len(TARGET_SPECS) != 4','len(TARGETS) != 2 or len(TARGET_SPECS) != 2'],
   ['Exactly three fresh and one held history source are selected','Exactly one first continuation and one fresh keyed-parent source are selected'],
   ['index != 3 or target["entry_kind"]','index != 1 or target["entry_kind"]'],
   ['Only original target4 may use current target3 first-entry continuation','Only original target4 may use current target1 first-entry continuation'],
   ['index not in (1, 2, 4)','index not in (2,)'],
   ['Fresh Gap Bad or keyed source has an unreviewed entry kind','Fresh guarded-parent source has an unreviewed entry kind'],
   ['[0, 0, 6, 0][index - 1]','[0, 0][index - 1]'],
   ['Only the exact six attachment diagnostic lines are permitted','No inline diagnostics are selected for these exact sources'],
   ['CATALOG["audit_vector"] != [1, 11, 2, 5]','CATALOG["audit_vector"] != [5, 3]'],
   ['CATALOG["full_imported_type_vector"] != [1, 11, 2, 6]','CATALOG["full_imported_type_vector"] != [6, 4]'],
   ['Exact two-selected-edge policy or nineteen ordered audits differ','Exact one-edge policy or eight ordered audits differ'],
   ['CONTINUED_SOURCES != ("b832173d2245d747840f2706c2589c1295170d18",)','CONTINUED_SOURCES != ("b87bf2295d6699bb25c02b38ec8797bf7e65a0c7",)'],
   ['ZERO_ENTRY_POLICY["continued_target_indices"] != [3]','ZERO_ENTRY_POLICY["continued_target_indices"] != [1]'],
   ['ZERO_ENTRY_POLICY["fresh_target_indices"] != [1, 2, 4]','ZERO_ENTRY_POLICY["fresh_target_indices"] != [2]'],
   ['"source_commit": HEAD, "targets": 4, "inline_audits": 19, "imported_audits": 19','"source_commit": HEAD, "targets": 2, "inline_audits": 8, "imported_audits": 8']
  ];for(const[a,b]of pairs)s=once(s,a,b);return s;
 });
 func("api",s=>once(s,'/b832173d2245d747840f2706c2589c1295170d18.json?ref=main','/b87bf2295d6699bb25c02b38ec8797bf7e65a0c7.json?ref=main'));
 func("root_file_creation_authority",s=>once(s,"FFBA_ROOT_GAP_BAD_REPAIR_ATTACHMENT_CURRENT24_ADMISSIONS_V1",scope.admission_schema));
 func("upload_package",s=>once(s,"original196-gap-bad-repair-attachment-continuation-current24-artifact-only-",scope.stem+"-"));
 func("preserve_initial_context",s=>s.replace("EXACT_CURRENT_TWELVE_PLUS_ELEVEN_HISTORY_OBSTRUCTION_COPY_ONLY_REFERENCE","EXACT_CURRENT_TWELVE_PLUS_TWELVE_KEYED_PARENT_COPY_ONLY_REFERENCE").replace('"original_FULL_PASS_providers": 11','"original_FULL_PASS_providers": 12'));
 let forward=original;for(const o of ops){if(forward.slice(o.start_utf16,o.start_utf16+o.before.length)!==o.before)throw Error("forward span");forward=forward.slice(0,o.start_utf16)+o.after+forward.slice(o.start_utf16+o.before.length);}if(forward!==code)throw Error("forward mismatch");
 let inverse=code;for(const o of [...ops].reverse()){if(inverse.slice(o.start_utf16,o.start_utf16+o.after.length)!==o.after)throw Error("inverse span");inverse=inverse.slice(0,o.start_utf16)+o.before+inverse.slice(o.start_utf16+o.after.length);}if(inverse!==original)throw Error("inverse mismatch");
 const before=U.pythonFunctionSpans(original),after=U.pythonFunctionSpans(code);const inventory=Object.entries(after).map(([name,q])=>({name,kind:!before[name]?"new":before[name].text===q.text?"literal":"adapted",before:before[name]?H(before[name].text):null,after:H(q.text)}));
 for(const n of ["current_entry_path","read_original_zero_entry_authority","assert_continuation_paths_absent","revalidate_continuation_before_process","check_target","reserve_original","resolve_direct_dependencies","root_binding_expected","await_root_bindings","run_process","configure_deadline","build_imported_audit"])if(before[n].text!==after[n].text)throw Error("Guard changed "+n);
 return {text:code,delta:{schema:"EXACT_SEQUENTIAL_UTF16_CONTROLLER_DELTA_V1",basis:H(original),current:H(code),operations:ops,forward_inverse_exact:true},inventory,excluded,source_specs:specs};
}
