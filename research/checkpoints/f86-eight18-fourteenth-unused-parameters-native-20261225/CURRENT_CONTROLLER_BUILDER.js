(function buildController(old, config, authorityCode, hash) {
  let source=old; const groups=[];
  function replace(label,before,after,count=1) {
    const actual=source.split(before).length-1;
    if(!before||actual!==count)throw Error(label+": exact span count "+actual+" expected "+count);
    groups.push({label,before,after,count,before_identity:hash(before),after_identity:hash(after)});
    source=source.split(before).join(after);
  }
  replace("module_description",'"""Five original17/14 Eight18 tail consumers; forty-seven accepted inputs are restored without execution."""',
    '"""Four repaired original17/14 Eight18 consumers; forty-eight accepted inputs including Seven restore without execution."""');
  replace("current_schema","SCHEMA = 'p196-r64-eight18-seven-fourteenth-repaired-native-v1'",
    "SCHEMA = 'p196-r64-eight18-twelfth-fourteenth-repair-native-v1'");
  const oldTargets=source.slice(source.indexOf("EXACT_TARGETS = ("),source.indexOf("\nEXACT_TEN_HISTORY"));
  const newTargets="EXACT_TARGETS = (\n"+config.targets.map(t=>"    ("+JSON.stringify(t.module)+", "+JSON.stringify(t.source_sha256)+", "+JSON.stringify(t.audit_sha256)+"),").join("\n")+
    "\n)\nEXACT_ENDPOINTS = "+JSON.stringify(Object.fromEntries(config.targets.map(t=>[t.module,t.endpoints[0]])))+
    "\nEXACT_SOURCE_AUTHORITIES = "+JSON.stringify(config.authorities)+"\n";
  replace("four_actual_source_and_review_authorities",oldTargets,newTargets);
  replace("current_task","TASK = 'p196-r64-eight18-seven-fourteenth-repaired-native-47-5-5'",
    "TASK = 'p196-r64-eight18-twelfth-fourteenth-repair-native-48-4-4'");
  replace("current_branch","BRANCH = 'research/f86-eight18-seven-fourteenth-repaired-native-20261225'",
    "BRANCH = '"+config.branch+"'");
  replace("current_scope","SCOPE = {'accepted_inputs': 47, 'new_modules': 5, 'new_endpoints': 5, 'native_stages': 15}",
    "SCOPE = {'accepted_inputs': 48, 'new_modules': 4, 'new_endpoints': 4, 'native_stages': 12}");
  const codeLine=source.match(/^CODE = (.+)$/m)[0],code=JSON.parse(codeLine.slice(7));
  code.push("prior/five_actual/run_gate.py");
  replace("baseline_controller_identity_pin",codeLine,"CODE = "+JSON.stringify(code));
  replace("accepted_seven_constants",
    "ZEROTAIL_ENDPOINT = ZEROTAIL_MODULE + '.actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail'\n",
    "ZEROTAIL_ENDPOINT = ZEROTAIL_MODULE + '.actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail'\n"+
    "SEVEN_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven'\n"+
    "SEVEN_ENDPOINT = SEVEN_MODULE + '.actual196_0001000_ten_eight_eighteen_zero_twelfth_seven'\n");
  const authorityStart=source.indexOf("def validate_original_authority("),authorityEnd=source.indexOf("def preflight(");
  const oldAuthority=source.slice(authorityStart,authorityEnd);
  const historicalAuthority=oldAuthority
    .replace("def validate_original_authority(","def validate_original47_authority(")
    .replace('manifest = read_json(packet / "accepted_imports.json")',
      'manifest = read_json(packet / "prior/five_actual/accepted_imports.json")')
    .replace('closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")',
      'closure = read_json(packet / "prior/five_actual/EXACT_SOURCE_CLOSURE.json")')
    .replace('handoff["accepted47_manifest_sha256"] == digest(packet / "accepted_imports.json")',
      'handoff["accepted47_manifest_sha256"] == digest(packet / "prior/five_actual/accepted_imports.json")');
  replace("historical47_validator_exact_path_projection_and_new_seven_admission",
    oldAuthority,historicalAuthority+authorityCode);
  const preStart=source.indexOf("def preflight("),preEnd=source.indexOf("def bind_restored("),oldPre=source.slice(preStart,preEnd);
  let pre=oldPre;
  function p(a,b,n=1){if(pre.split(a).length-1!==n)throw Error("Preflight selector "+a);pre=pre.split(a).join(b);}
  p(".github/workflows/research-f86-eight18-seven-fourteenth-repaired-native-20261225.yml",
    ".github/workflows/research-f86-eight18-twelfth-fourteenth-repair-native-20261225.yml");
  p('"ACCEPTED47_HANDOFF.json", "ACTUAL_NATIVE_CLAIM.json"', '"ACCEPTED47_HANDOFF.json", "ACCEPTED48_HANDOFF.json", "ACTUAL_NATIVE_CLAIM.json"');
  p('        "SOURCE_REVIEW_BINDING.json", "SOURCE_CHAIN_GRAFT.json"\n',
    '        "SOURCE_REVIEW_BINDING.json", "SOURCE_CHAIN_GRAFT.json",\n'+
    '        "CURRENT_REPAIR_BODY_BINDINGS.json", "CURRENT_REPAIR_GRAFT.json",\n'+
    '        "ACTUAL47_BASELINE_PRESERVATION.json", "prior/five_actual/gate_pins.json",\n'+
    '        "prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json",\n'+
    '        "prior/five_actual/accepted_imports.json", "prior/five_actual/EXACT_SOURCE_CLOSURE.json",\n'+
    '        "SEVEN_ACCEPTED_COMPONENT.json", "SEVEN_PROVIDER_ADAPTER.json",\n'+
    '        "SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json", "SOURCE_INPUT_INTERFACE.json",\n'+
    '        "accepted_seven/ROOT_NATIVE_ACCEPTANCE.json", "accepted_seven/run.json",\n'+
    '        "accepted_seven/Source.lean.txt", "accepted_seven/FullTypeAudit.lean.txt",\n'+
    '        "accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"\n');
  p("PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE",config.status);
  p('files["ACCEPTED47_HANDOFF.json"]','files["ACCEPTED48_HANDOFF.json"]');
  p('"expected_import_count": 47','"expected_import_count": 48');
  p('claim["fence"] == pins.get("native_task_fence") == 1',
    'claim["fence"] == pins.get("native_task_fence") == 3');
  p('and len(targets) == 5, "Exact five source/audit pairs or dependency order differ"',
    'and len(targets) == 4, "Exact four repaired source/audit pairs or dependency order differ"');
  p('len(endpoints) == 5 and len({r["endpoint"] for r in endpoints}) == 5',
    'len(endpoints) == 4 and len({r["endpoint"] for r in endpoints}) == 4');
  p('"Five complete original endpoints differ"','"Four complete original endpoints differ"');
  p('and source_review["native_acceptance"] is None,',
    'and source_review["native_acceptance"] is False\n'+
    '             and source_review["shared_chain_scope"] == {"accepted_inputs": 48, "new_modules": 4,\n'+
    '                  "endpoints": 4, "prospective_native_stages": 12}\n'+
    '             and source_review["current_accepted_boundary"]["seven_restore_only"] is True\n'+
    '             and source_review["current_accepted_boundary"]["seven_admission"] ==\n'+
    '                  "8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7",');
  const newCheck = [
    '    repair_bodies = read_json(packet / "CURRENT_REPAIR_BODY_BINDINGS.json")',
    '    repair_graft = read_json(packet / "CURRENT_REPAIR_GRAFT.json")',
    '    need(repair_graft["source_commit"] == "843d9f45c944cba4fdb0f9b76717e162a21fe8a8"',
    '         and repair_graft["source_review_commit"] == "020145166ecd658765efa40cfcab9c79aef8c172"',
    '         and repair_graft["packet_tree"] == "db9d79d9ca8f573fcc7004c6d7963b0be3a5ef20"',
    '         and repair_graft["files"] == len(repair_bodies["rows"]) == 191',
    '         and repair_graft["original_source_and_all_genuine_review_bytes_unchanged"] is True',
    '         and repair_bodies["current_prefix"] == "current_repair/"',
    '         and {p.relative_to(packet / "current_repair").as_posix()',
    '              for p in (packet / "current_repair").rglob("*") if p.is_file()} ==',
    '                  {r["path"] for r in repair_bodies["rows"]},',
    '         "Complete current191-body repair/source-review graft differs")',
    '    for row in repair_bodies["rows"]:',
    '        selected = packet / "current_repair" / relative(row["path"])',
    '        raw = selected.read_bytes()',
    '        need(row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]',
    '             and digest(selected) == row["sha256"] == files["current_repair/" + row["path"]]',
    '             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\\0" + raw).hexdigest() ==',
    '                  row["git_blob_sha1"], "Complete current repair byte identity differs: " + row["path"])',
    '    contracts = read_json(packet / "TARGET_CONTRACTS.json")["targets"]',
    '    need([r["module"] for r in contracts] == [t["module"] for t in targets],',
    '         "Current four repaired contracts differ")',
    '    for target, contract in zip(targets, contracts):',
    '        source = (packet / target["source_file"]).read_bytes()',
    '        audit = (packet / target["audit_file"]).read_bytes()',
    '        need(source == (packet / "current_repair" / target["source_file"]).read_bytes()',
    '             and audit == (packet / "current_repair" / target["audit_file"]).read_bytes()',
    '             and (packet / EXACT_SOURCE_AUTHORITIES[target["module"]]["file"]).read_bytes() ==',
    '                  (packet / "current_repair/reviews" / contract["name"] / "INDEPENDENT_SOURCE_REVIEW.json").read_bytes()',
    '             and len(re.findall(r"(?m)^#print axioms\\s+(\\S+)\\s*$", source.decode("utf-8"))) ==',
    '                  contract["compile_print_axioms"]',
    '             and len(re.findall(r"(?m)^#print axioms\\s+(\\S+)\\s*$", audit.decode("utf-8"))) ==',
    '                  contract["audit_print_axioms"] == 1,',
    '             "Current source/audit copies or actual compile-output contract differ")',
    ''
  ].join("\n");
  p('    bindings = read_json(packet / "SOURCE_REVIEW_BINDING.json")',
    newCheck+'    bindings = read_json(packet / "SOURCE_REVIEW_BINDING.json")');
  replace("current_preflight_four_source_real_schema_fence3_and_complete_graft",oldPre,pre);
  replace("restored48_count",'and len(intake["modules"]) == 47, "Forty-seven original accepted inputs were not restored"',
    'and len(intake["modules"]) == 48, "Forty-eight original accepted inputs were not restored"');
  replace("restore_only_seven_cache_identity",'modules[ZEROTAIL_MODULE]):','modules[ZEROTAIL_MODULE], modules[SEVEN_MODULE]):');
  replace("accepted_seven_receipt_count",'                      accepted_zero_tail_count=1,\n',
    '                      accepted_zero_tail_count=1, accepted_seven_count=1,\n');
  const start=source.indexOf('        need(len(record["targets"])'),end=source.indexOf('        record["status"] = "passed"',start);
  const oldCount=source.slice(start,end);
  const newCount=oldCount.replaceAll('== 5','== 4').replaceAll('== 15','== 12')
    .replace("Exact five-module/five-endpoint/fifteen-stage scope differs","Exact four-module/four-endpoint/twelve-stage scope differs");
  replace("exact_four_target_twelve_stage_completion",oldCount,newCount);
  replace("acceptance_scope_description",
    'Only five full-type same-history Eight18 Seven-through-Fourteenth consumers; forty-seven accepted inputs unchanged, no canonical ledger/key or main publication.',
    'Only four repaired full-type same-history Eight18 Twelfth-through-Fourteenth consumers; forty-eight accepted inputs including Seven restored unchanged, no canonical ledger/key or main publication.');
  let inverse=source;
  for(const g of [...groups].reverse()){if(inverse.split(g.after).length-1!==g.count)throw Error("Inverse count "+g.label);inverse=inverse.split(g.after).join(g.before);}
  if(inverse!==old)throw Error("Controller whole inverse differs");
  const native = s => s.slice(s.indexOf("        def stage("),s.indexOf('        need(len(record["targets"])'));
  if(native(old)!==native(source)||hash(native(source)).sha256!=="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4")throw Error("Native unit changed");
  return {source,groups,code,native:hash(native(source))};
})
