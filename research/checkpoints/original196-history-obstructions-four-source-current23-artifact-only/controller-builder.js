function buildHistoryPairControl(input){
 const {base,baseConstants,h14,h14Constants,targets,part02Provider,part02Helper}=input;
 const fnParse=eval("("+input.fnParser+")"),assignment=eval("("+input.assignmentParser+")");
 let code=base;const ops=[];
 function replace(oldText,newText,label){if(oldText===newText)return;const hits=code.split(oldText).length-1;if(hits!==1)throw Error(label+" occurrences "+hits);ops.push({label,before:oldText,after:newText,start_utf16:code.indexOf(oldText)});code=code.replace(oldText,newText);}
 function set(name,expression,label){const a=assignment(code,name);replace(a.text,name+" = "+expression+"\n",label||"constant "+name);}
 function jsonExpr(x){return "json.loads("+JSON.stringify(JSON.stringify(x))+")";}
 function setj(n,x,l){set(n,jsonExpr(x),l);}
 function fn(n){const f=fnParse(code).find(x=>x.name===n);if(!f)throw Error("no fn "+n);return f.text;}
 function changeFn(n,transform,label){const before=fn(n);replace(before,transform(before),label||"function "+n);}
 function insert(before,text,label){replace(before,text+before,label);}
 function sub(t,a,b,label){if(t.split(a).length-1!==1)throw Error(label);return t.replace(a,b);}
 const stem="original196-history-obstructions-four-source-current23-artifact-only";
 const oldStem="original196-full-collision-reached-path-one-source-current20-artifact-only";
 const adm="FFBA_ROOT_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_ADMISSIONS_V1";
 replace(base.slice(base.indexOf('"""'),base.indexOf('"""',base.indexOf('"""')+3)+3),'"""Four exact history obstruction sources over twenty-three exact copied providers.\nINERT_PREPARATION_REQUIRES_DISTINCT_ROOT_CONTROL. Root alone freezes, activates and creates authority.\nAccepted sources and objects are copied only; old unentered drafts remain unselected.\nAll four complete source-author public-type and axiom drivers are retained literally.\n"""',"current scope docstring");
 set("PREFIX",JSON.stringify("research/checkpoints/"+stem));
 set("ROOT",'Path(os.environ["RUNNER_TEMP"]) / ("'+stem+'-" + RUN)');
 set("CLAIM_MARKER",JSON.stringify("ORIGINAL196_HISTORY_OBSTRUCTIONS_FOUR_CURRENT23_HOSTED_RESERVED"));
 set("TARGET_SOURCES","("+targets.map(x=>JSON.stringify(x.source.git_blob)).join(", ")+")");
 set("ROOT_ADMISSION_BEGIN",JSON.stringify("<!-- "+adm+" -->"));
 set("ROOT_ADMISSION_END",JSON.stringify("<!-- /"+adm+" -->"));
 setj("TARGET_SPECS",targets);
 const oldExc=assignment(code,"EXCLUDED_PRIOR_SOURCES").expression;
 const extra=input.extraExcluded.filter(x=>!oldExc.includes(x));
 set("EXCLUDED_PRIOR_SOURCES",oldExc.replace(/\)\s*$/,", "+extra.map(JSON.stringify).join(", ")+")"),"retain historical excluded sources and unselected drafts");
 setj("SOURCE_DIAGNOSTICS",input.sourceDiagnostics);
 insert(assignment(code,"SOURCE_DIAGNOSTICS").text,"SELECTED_DEPENDENCY_EDGES = "+jsonExpr(input.selectedEdges)+"\n","fixed reviewed same-run dependency edges");
 set("IMPORTED_CONTRACT_ASSERTION",'""',"remove unrelated dc7 imported assertion");
 set("COMPILED_PROVIDER_SPECS","WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1] + CURRENT17_COPIED_PROVIDERS[1:] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC, PART02_PROVIDER_SPEC]");
 const extraConstants={};
 for(const n of ["MOD11_ORIGINAL_PROVIDER_SPECS","MOD11_ORIGINAL_COPY_AUTHORITIES","MOD11_PROVIDER_SPEC","MOD11_COPY_POLICY_PIN","MOD11_COPY_POLICY","HISTORY_PROVIDER_SPEC","HISTORY_EVIDENCE_PINS","D434_ORIGINAL_PROVIDER_CATALOG_PIN","D434_PROVIDER_SPEC","D434_COPY_POLICY_PIN","D434_COPY_POLICY","PART01_COPY_POLICY_PIN","PART01_COPY_POLICY","PART01_PROVIDER_SPEC"])extraConstants[n]=h14Constants[n];
 extraConstants.H10_ACCEPTED_ORIGINAL_POLICY_PIN=h14Constants.ZERO_ENTRY_POLICY_PIN;
 extraConstants.H10_ACCEPTED_ORIGINAL_POLICY=h14Constants.ZERO_ENTRY_POLICY;
 extraConstants.PART02_PROVIDER_SPEC=part02Provider;
 extraConstants.H10_CURRENT14_COPY_POLICY_PIN=input.current14CopyPolicyPin;
 extraConstants.H10_CURRENT14_COPY_POLICY=input.current14CopyPolicy;
 extraConstants.CURRENT17_CONSUMED_TIMEOUT_SPEC=baseConstants.TARGET_SPECS[0].predecessor.prior_consumed_history;
 extraConstants.TYPED_DRIVER_SPECS=input.driverSpecs;
 const constants=Object.entries(extraConstants).map(([n,v])=>n+" = "+jsonExpr(v)+"\n").join("")+"MOD11_COPY_VALIDATED = False\nHISTORY_COPY_VALIDATED = False\nD434_COPY_VALIDATED = False\nPART01_COPY_VALIDATED = False\nPART02_COPY_VALIDATED = False\nPART03_COPY_VALIDATED = False\nH10_UTF8_CACHE = {}\n";
 insert(assignment(code,"COMPILED_PROVIDER_SPECS").text,constants,"literal accepted history constants and two typed drivers");
 changeFn("validate_accepted_collision_originals",t=>sub(t,'rows = PROVIDERS["compiled_proof_providers"][:5]','rows = WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS',"old collision five-row historical view"),"historical two-result qualification without installing unused physical proof");
 changeFn("validate_accepted_current17_copies",t=>{
  t=sub(t,'PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS}','PROVIDER_SPECS + WEIGHTED_PROVIDER_SPECS + [FACTOR_PROVIDER] + COLLISION_COPIED_PROVIDERS[:1]}',"current17 selected precontext");
  t=t.replaceAll('TARGET_SPECS[0]["predecessor"]["prior_consumed_history"]',"CURRENT17_CONSUMED_TIMEOUT_SPEC");
  t=sub(t,"if len(local_available) != 20:","if len(local_available) != 19:","historical validation working set");
  return t.replace("not the exact twenty-provider closure","not the exact nineteen-record qualification closure");
 },"preserve all three original current17 records and separate current selected copies");
 const hFns=fnParse(h14);
 const importedFunctions=[];
 for(const n of ["validate_mod11_original_pass","validate_history_original_pass","validate_d434_original_pass","validate_h10_original_evidence","validate_part01_original_pass"]){
  let t=hFns.find(x=>x.name===n).text;
  if(n==="validate_mod11_original_pass")t=sub(t,"len(PROVIDER_SPECS) != 10","len(PROVIDER_SPECS) != 12","mod11 current canonical count");
  if(n==="validate_mod11_original_pass"||n==="validate_d434_original_pass")t=t.replaceAll('[MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC]','COMPILED_PROVIDER_SPECS');
  if(n==="validate_history_original_pass")t=t.replace('[MOD11_PROVIDER_SPEC, p, D434_PROVIDER_SPEC, PART01_PROVIDER_SPEC]','COMPILED_PROVIDER_SPECS');
  if(n==="validate_d434_original_pass"){
   t=sub(t,'PROVIDERS["count"] == 14','PROVIDERS["count"] == 23',"d434 current count");
   t=sub(t,'original_p["accepted_pairs"] == PROVIDER_SPECS','original_p["accepted_pairs"] == PROVIDER_SPECS[:10]',"d434 historical ten literal");
   t=sub(t,'original_p["topological_order"] == PROVIDERS["topological_order"][:-2]','original_p["topological_order"] == [q["module"] for q in PROVIDER_SPECS[:10] + [MOD11_PROVIDER_SPEC, HISTORY_PROVIDER_SPEC]]',"d434 original topology literal");
   t=t.replace("current exact14 provider tuples differ","current exact23 provider tuples differ");
  }
  if(n==="validate_h10_original_evidence"||n==="validate_part01_original_pass")t=t.replace(/\bZERO_ENTRY_POLICY_PIN\b/g,"H10_ACCEPTED_ORIGINAL_POLICY_PIN").replace(/\bZERO_ENTRY_POLICY\b/g,"H10_ACCEPTED_ORIGINAL_POLICY");
  importedFunctions.push({name:n,before:hFns.find(x=>x.name===n).text,after:t});
 }
 insert(fn("validate_legacy_copy_catalog"),importedFunctions.map(x=>x.after).join("\n")+"\n"+part02Helper+"\n","reuse accepted history original-record qualifiers plus reviewed Part02 helper");
 changeFn("validate_legacy_copy_catalog",t=>{
  t=t.replace('ORIGINAL196_CURRENT_TWELVE_PLUS_EIGHT_ORIGINAL_PROOF_COPIES_V1','P196_HISTORY_GAP_BAD_SINGLETON_CURRENT23_EXACT_COPY_CONTEXT_V1');
  t=sub(t,'PROVIDERS["count"] != 20','PROVIDERS["count"] != 23',"catalog count");
  t=sub(t,'PROVIDERS["required_union"] != 20','PROVIDERS["required_union"] != 23',"required union");
  t=t.replace("current twelve plus eight qualified copied pairs","current twelve plus eleven qualified copied pairs");
  t=sub(t,"for provider in COLLISION_COPIED_PROVIDERS:\n        if provider", "for provider in COLLISION_COPIED_PROVIDERS[:1]:\n        if provider","installed Base only");
  t=sub(t,"for provider in CURRENT17_COPIED_PROVIDERS:\n        if provider","for provider in CURRENT17_COPIED_PROVIDERS[1:]:\n        if provider","installed Raw and Image only");
  const add='    for provider, validator in ((MOD11_PROVIDER_SPEC, validate_mod11_original_pass),\n                                (HISTORY_PROVIDER_SPEC, validate_history_original_pass),\n                                (D434_PROVIDER_SPEC, validate_d434_original_pass),\n                                (PART01_PROVIDER_SPEC, validate_part01_original_pass),\n                                (PART02_PROVIDER_SPEC, validate_part02_original_pass)):\n        if provider["module"] in available or any(i not in available for i in provider["imports"]):\n            raise RuntimeError("Accepted history copies are not topologically closed")\n        validator()\n        available.add(provider["module"])\n';
  t=sub(t,'    proof_edges = [{"module": p["module"], "dependency": i}',add+'    proof_edges = [{"module": p["module"], "dependency": i}',"history qualifiers in installed order");
  t=sub(t,'len(available) != 20 or len(proof_edges) != 10','len(available) != 23 or len(proof_edges) != 14',"exact23 edge closure");
  return t.replace("Exact twenty-provider source/object closure differs","Exact twenty-three-provider source/object closure differs");
 });
 changeFn("hydrate_providers",t=>{
  t=sub(t,"for provider in COLLISION_COPIED_PROVIDERS:","for provider in COLLISION_COPIED_PROVIDERS[:1]:","hydrate Base only");
  t=sub(t,"for provider in CURRENT17_COPIED_PROVIDERS:","for provider in CURRENT17_COPIED_PROVIDERS[1:]:","hydrate Raw/Image only");
  const hHyd=hFns.find(x=>x.name==="hydrate_providers").text;
  const start=hHyd.indexOf("    for provider, validator in "),end=hHyd.indexOf("    if len(PROVIDER_PINS)");
  let block=hHyd.slice(start,end).replace('(PART01_PROVIDER_SPEC, validate_part01_original_pass)):', '(PART01_PROVIDER_SPEC, validate_part01_original_pass),\n                                (PART02_PROVIDER_SPEC, validate_part02_original_pass)):');
  t=sub(t,"    if len(PROVIDER_PINS) != 20 or len(INITIAL_PROVIDER_MODULES) != 20:",block+"    if len(PROVIDER_PINS) != 23 or len(INITIAL_PROVIDER_MODULES) != 23:","hydrate history five and exact23");
  t=t.replace("canonical twelve plus eight accepted proof copies","canonical twelve plus eleven accepted proof copies").replace("ORIGINAL196_CURRENT_TWELVE_PLUS_EIGHT_RESTORED_PROVIDER_CONTEXT_V1","ORIGINAL196_HISTORY_GAP_BAD_SINGLETON_CURRENT23_PROVIDER_CONTEXT_V1").replace('"owned_actual_PASS": 8','"owned_actual_PASS": 11');
  return t;
 });
 const imported=fnParse(input.literal4).find(x=>x.name==="build_imported_audit").text;
 const marker=imported.indexOf('    canonical = target["verification_scope"]');
 const branch='def build_imported_audit(target):\n    matches = [s for s in TARGET_SPECS if s["module"] == target["module"]]\n    if len(matches) != 1 or target["module"] not in TYPED_DRIVER_SPECS:\n        raise RuntimeError("Unselected history source imported driver")\n    specification = matches[0]\n    driver = TYPED_DRIVER_SPECS[target["module"]]\n    if (target["source_identity"] != specification["source"]\n            or target["audit_bindings"] != driver["bindings"]\n            or target["expected_audit_count"] != len(specification["audits"])\n            or target["expected_imported_audit_count"] != len(specification["imported_audits"])\n            or target["exact_ordered_audit_names"] != specification["audits"]\n            or target["exact_ordered_imported_audit_names"] != specification["imported_audits"]\n            or target["imported_api_bindings"] != [] or target["imported_type_check_names"] != []\n            or target["imported_audit_source_utf8"] != driver["text"]\n            or target["imported_audit_source_identity"] != driver["identity"]):\n        raise RuntimeError("Exact source-author public-type driver differs")\n    checked(driver["text"].encode(), driver["identity"], "Exact history public-type and axiom driver")\n    return driver["text"]\n\n';
 replace(fn("build_imported_audit"),branch,"reuse literal full-type driver gate for two exact public namespaces");
 changeFn("preflight",t=>{
  t=t.replaceAll("ONE_FRESH_REACHED_PATH_REPAIR_ALL_CONSUMED_SOURCES_EXCLUDED","FOUR_FRESH_HISTORY_OBSTRUCTIONS_ALL_OLD_DRAFTS_UNSELECTED").replace("P196_FULL_COLLISION_REACHED_PATH_ONE_SOURCE_CURRENT20_CATALOG_V1","P196_HISTORY_OBSTRUCTIONS_FOUR_SOURCE_CURRENT23_CATALOG_V1");
  t=t.replace("Exact original196 one-source timeout repair catalog","Exact four-source history obstruction catalog").replace("Exact current twenty-provider copy catalog","Exact twenty-three-provider copy catalog");
  t=sub(t,"len(TARGETS) != 1 or len(TARGET_SPECS) != 1","len(TARGETS) != 4 or len(TARGET_SPECS) != 4","two source preflight");
  t=t.replace("Exactly the single reviewed fresh timeout repair is selected","Exactly four reviewed fresh history sources are selected");
  t=sub(t,"CONTINUED_SOURCES != () or index != 1","CONTINUED_SOURCES != () or index not in (1, 2, 3, 4)","two fresh indices");
  t=sub(t,'target["exact_ordered_imported_audit_names"] != specification["audits"]','target["exact_ordered_imported_audit_names"] != specification["imported_audits"]',"exact source-wrapper imported reports");
  t=sub(t,'or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"]))','or any(b["declaration_visibility"] != "public" for b in target["audit_bindings"])\n                or [b["source_directive"] for b in target["audit_bindings"]] != directives)',"literal source directive map");
  const a=t.indexOf('        diagnostic_lines = '),b=t.indexOf('        target.update(',a);if(a<0||b<0)throw Error("diagnostic block");
  const diagnosticGate='        diagnostic_lines = [{"line": i + 1, "text": line}\n                            for i, line in enumerate(target["full_source_utf8"].splitlines())\n                            if re.match(r"^\\s*#(?:eval|reduce|check)\\b", line)]\n        diagnostic = SOURCE_DIAGNOSTICS["sources"][index - 1]\n        if (target["diagnostics"] != diagnostic or diagnostic["source"] != source\n                or len(diagnostic["lines"]) != [0, 0, 163, 6][index - 1]\n                or diagnostic_lines != diagnostic["positions"]\n                or [row["text"] for row in diagnostic_lines] != diagnostic["lines"]\n                or any(not line.startswith("#check ") for line in diagnostic["lines"])):\n            raise RuntimeError("Only the exact169 reviewed history diagnostic lines are permitted")\n';
  t=t.slice(0,a)+diagnosticGate+t.slice(b);
  t=sub(t,"    expected_edges = []","    expected_edges = SELECTED_DEPENDENCY_EDGES","fixed two selected same-run edges");
  t=t.replace('CATALOG["audit_vector"] != [4]','CATALOG["audit_vector"] != [1, 10, 7, 2]').replace("four ordered audits differ","twenty ordered audits differ");
  t=t.replace('"source_commit": HEAD, "targets": 1, "inline_audits": 4, "imported_audits": 4','"source_commit": HEAD, "targets": 4, "inline_audits": 20, "imported_audits": 20').replace('"accepted": 12, "owned_PASS": 8','"accepted": 12, "owned_PASS": 11');
  return t;
 });
 changeFn("await_root_bindings",t=>sub(t,"len(INITIAL_PROVIDER_MODULES) != 20","len(INITIAL_PROVIDER_MODULES) != 23","binding wait exact23"));
 changeFn("root_file_creation_authority",t=>sub(t,"len(ids) > 1","len(ids) > 4","exact two supported original creation admissions"));
 changeFn("preserve_initial_context",t=>t.replace("EXACT_CURRENT_TWELVE_PLUS_FIVE_ORIGINAL196_QUALIFIED_COPY_ONLY_REFERENCE","EXACT_CURRENT_TWELVE_PLUS_ELEVEN_HISTORY_OBSTRUCTION_COPY_ONLY_REFERENCE").replace('"original_FULL_PASS_providers": 5','"original_FULL_PASS_providers": 11'));
 changeFn("main",t=>t.replace("EXACT_TWENTY_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION","EXACT_TWENTY_THREE_ORIGINAL196_ACCEPTED_COPY_ONLY_HYDRATION").replace("ORIGINAL_ONE_FRESH_FULL_COLLISION_REACHED_PATH_REPAIR_CHECKS","ORIGINAL_FOUR_FRESH_HISTORY_OBSTRUCTION_CHECKS"));
 for(const [from,to] of [[oldStem,stem],["FFBA_ROOT_FULL_COLLISION_REACHED_PATH_ONE_CURRENT20_ADMISSIONS_V1",adm]]){const occurrences=code.split(from).length-1;if(occurrences){const positions=[];for(let at=code.indexOf(from);at>=0;at=code.indexOf(from,at+from.length))positions.push(at);ops.push({label:"remaining current artifact/admission namespace only",before:from,after:to,occurrences,positions_before_utf16:positions,positions_after_utf16:positions.map((p,i)=>p+i*(to.length-from.length)),kind:"literal_all"});code=code.split(from).join(to);}}
 return {code,operations:ops,imported_functions:importedFunctions,extraConstants,stem,admission:adm};
}