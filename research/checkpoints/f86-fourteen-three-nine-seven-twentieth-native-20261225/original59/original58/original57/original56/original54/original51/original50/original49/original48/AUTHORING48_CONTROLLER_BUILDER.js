function buildTwelveFourteenController(input,H) {
  let source=input.baseline;const original=source,groups=[];
  const replace=(id,before,after,occurrences=1)=>{if(source.split(before).length-1!==occurrences)throw Error(id+" forward count");source=source.split(before).join(after);groups.push({id,before,after,occurrences});};
  const header=source.slice(0,source.indexOf("def need("));
  let nextHeader=header.replace('"""Ordered QFour/QOneTwo original17/14 consumers; forty-six accepted inputs are restored without execution."""',
    '"""Ordered Twelve/Fourteen original17/14 consumers; forty-eight accepted inputs are restored without execution."""');
  nextHeader=nextHeader.replace("SCHEMA = 'p196-r64-eight17-qfour-qonetwo-native-v1'","SCHEMA = 'p196-r64-eight17-twelve-fourteen-native-v1'");
  const oldTargets=header.slice(header.indexOf("EXACT_TARGETS = ("),header.indexOf("EXACT_ENDPOINTS = "));
  const tuple="EXACT_TARGETS = (\n"+input.targets.map(t=>"    ("+[t.module,t.source_sha256,t.audit_sha256].map(JSON.stringify).join(", ")+"),").join("\n")+"\n)\n";
  nextHeader=nextHeader.replace(oldTargets,tuple+oldTargets.replace("EXACT_TARGETS","ACCEPTED46_TARGETS"));
  nextHeader=nextHeader.replace(/^EXACT_ENDPOINTS = .+$/m,"EXACT_ENDPOINTS = "+JSON.stringify(Object.fromEntries(input.targets.map(t=>[t.module,t.endpoints[0]]))));
  nextHeader=nextHeader.replace(/^EXACT_TUPLE_COORDINATES = .+$/m,"EXACT_TUPLE_COORDINATES = "+JSON.stringify(Object.fromEntries(input.targets.map(t=>[t.module,["U10","Q9","Q10","carry Q(L-10)"]]))));
  nextHeader=nextHeader.replace(/^EXACT_SOURCE_AUTHORITIES = .+$/m,"EXACT_SOURCE_AUTHORITIES = "+JSON.stringify(input.authorities));
  nextHeader=nextHeader.replace("TASK = 'p196-r64-eight17-qfour-qonetwo-native-46-2-2'","TASK = 'p196-r64-eight17-twelve-fourteen-native-48-2-2'");
  nextHeader=nextHeader.replace("BRANCH = 'research/f86-eight17-qfour-qonetwo-retry1-native-20261225'","BRANCH = 'research/f86-eight17-twelve-fourteen-native-20261225'");
  nextHeader=nextHeader.replace('SCOPE = {"accepted_inputs":46,"new_modules":2,"new_endpoints":2,"native_stages":6}','SCOPE = {"accepted_inputs":48,"new_modules":2,"new_endpoints":2,"native_stages":6}');
  replace("current_names_targets_reviews_scope_and_preserved_accepted46_targets",header,nextHeader);
  const oldAuthority=source.slice(source.indexOf("def validate_original_authority("),source.indexOf("def source_review_field("));
  const retained=oldAuthority.replace("def validate_original_authority(","def validate_accepted46_authority(")
    .replaceAll('packet / "accepted_imports.json"','packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json"')
    .replaceAll('packet / "EXACT_SOURCE_CLOSURE.json"','packet / "prior/accepted46_qfour_qonetwo/EXACT_SOURCE_CLOSURE.json"')
    .replace(/\bEXACT_TARGETS\b/g,"ACCEPTED46_TARGETS");
  replace("preserved_accepted46_validator_names_and_original_metadata_paths",oldAuthority,retained);
  replace("genuine48_admission_extension","def source_review_field(",input.new_authority+"def source_review_field(");
  const oldBoundary=source.slice(source.indexOf("def validate_retry1_boundary("),source.indexOf("def preflight("));
  replace("current48_source_resolution_and_baseline_inverse_guard",oldBoundary,input.new_boundary);
  replace("complete_current48_required_bindings",
    '    original_pins_path = packet / "original44/gate_pins.json"',
    '    required.update({"ACCEPTED48_HANDOFF.json","BASELINE48_CONTRACT.json","BASELINE48_PRESERVATION.json",\n'+
    '        "QFOUR_QONETWO_REUSE_RECORDS.json","CURRENT48_DEPENDENCY_RESOLUTION.json",\n'+
    '        "admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json","admitted_qfour_qonetwo/run.json",\n'+
    '        "admitted_qfour_qonetwo/intake.json","admitted_qfour_qonetwo/export-manifest.json",\n'+
    '        "prior/accepted46_qfour_qonetwo/gate_pins.json","prior/accepted46_qfour_qonetwo/run_gate.py",\n'+
    '        "prior/accepted46_qfour_qonetwo/INDEPENDENT_CONTROL_REVIEW.json",\n'+
    '        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json"})\n'+
    '    original_pins_path = packet / "original44/gate_pins.json"');
  replace("current_genuine_control_status",
    'review.get("status") == "PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"',
    'review.get("status") == "PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE"');
  replace("current_accepted48_review_handoff",
    'review.get("approved_input_handoff_sha256") == files["ACCEPTED46_HANDOFF.json"]',
    'review.get("approved_input_handoff_sha256") == files["ACCEPTED48_HANDOFF.json"]');
  replace("current_strict_closure_count",'"expected_import_count":46},','"expected_import_count":48},');
  replace("current_strict_claim_fence",'type(claim.get("fence")) is int and claim["fence"] == 3','type(claim.get("fence")) is int and claim["fence"] == 1');
  replace("current_strict_pin_fence",'type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 3','type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1');
  replace("current_target_message","Exact ordered QFour/QOneTwo target or genuine review bindings differ","Exact ordered Twelve/Fourteen target or genuine review bindings differ");
  const tailStart=source.indexOf('    four_public = read_json(packet / "repaired_sources/QFour/PUBLIC_TYPES.json")');
  const tailEnd=source.indexOf("    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)",tailStart);
  const oldTail=source.slice(tailStart,tailEnd);
  const newTail=
'    twelve_public = read_json(packet / "current_sources/Twelve/PUBLIC_TYPES.json")\n'+
'    fourteen_public = read_json(packet / "current_sources/Fourteen/PUBLIC_TYPES.json")\n'+
'    need(endpoints[0]["public_telescope"] == endpoints[1]["public_telescope"]\n'+
'         and endpoints[0]["literal_support"] == endpoints[1]["literal_support"] == twelve_public["literal_rows"]\n'+
'         and len(endpoints[0]["literal_support"]) == 12\n'+
'         and twelve_public["retained_full_QOneTwo_and_prior_conclusions"] is True\n'+
'         and twelve_public["new_bounds"] == ["U10 <= U11 + 9","U11 <= U10 + 1"]\n'+
'         and fourteen_public["retained_Twelve_conclusion_exact"] is True\n'+
'         and fourteen_public["retained_support_count"] == 12 and fourteen_public["tuple_deletions"] == 0\n'+
'         and fourteen_public["new_conditional_antecedent"] == "columnSum d L 10 = 14"\n'+
'         and fourteen_public["new_public_width_or_witness_premises"] == twelve_public["new_public_width_or_witness_premises"] == 0,\n'+
'         "Original full17/14/five Twelve result or conditional SAME plateau changed")\n'+
'    validate_twelve_fourteen_boundary(packet,pins,files,targets)\n';
  if(tailStart<0||tailEnd<0)throw Error("preflight current target tail absent");
  replace("current_twelve_fourteen_conclusions_and_separate_dependency_resolution",oldTail,newTail);
  replace("all48_physical_input_bindings",
    'and len(intake["modules"]) == 46, "Forty-six original inputs were not restored"',
    'and len(intake["modules"]) == 48, "Forty-eight original inputs were not restored"');
  replace("original_qfour_qone_reuse_counts",
    '                      accepted_twenty_count=1, accepted_nineteen_count=1,\n',
    '                      accepted_twenty_count=1, accepted_nineteen_count=1,\n                      accepted_qfour_count=1, accepted_qonetwo_count=1,\n');
  replace("current_success_description",
    'Only the ordered QFour and QOneTwo full original17/14 targets with five existing branch implications. Exactly46 accepted inputs, including the original admitted Twenty/Nineteen objects, remain unchanged.',
    'Only the ordered Twelve and Fourteen full original17/14 targets with five existing branch implications. Exactly48 accepted inputs, including the original admitted QFour/QOneTwo objects, remain unchanged.');
  let inverse=source;for(const g of groups.slice().reverse()){if(inverse.split(g.after).length-1!==g.occurrences)throw Error(g.id+" inverse count");inverse=inverse.split(g.after).join(g.before);}
  if(inverse!==original)throw Error("whole controller inverse");
  const stage=x=>x.slice(x.indexOf("        def stage("),x.indexOf('        need(len(record["targets"]) == 2'));
  if(stage(source)!==stage(original))throw Error("native stage changed");
  return {source,delta:{schema:1,status:"EXACT_FORWARD_AND_INVERSE_SOURCE_EDITS",before:H.pins(original),after:H.pins(source),groups,whole_inverse_passed:true,
    unchanged_native_stage:H.pins(stage(source)),old_proof_execution:0,author_controller_execution:0,author_python_ast_execution:0}};
}
