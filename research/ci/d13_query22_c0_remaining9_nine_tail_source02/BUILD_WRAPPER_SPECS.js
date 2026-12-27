(function(I,U){const old=I.caller,bh=I.baselineHandoff,newList=U.json(old.target_order.slice(2)).trimEnd(),oldList=U.json(old.target_order).trimEnd(),prefix=U.json(I.group.modules).trimEnd();const specs=[
["scope_docstring",'"""Copy-only373: 371 hosted pairs plus two qualified local original pairs; only11 remaining C0 sources are new."""','"""Copy-only375: 373 hosted pairs plus two qualified local original pairs; only9 remaining C0 sources are new."""'],
["current_and_prior_context","CONTEXT_SHA = '"+bh.context.sha256+"'","CONTEXT_SHA = '"+I.closedPins.context.sha256+"'\nBASE373_SHA = '"+bh.context.sha256+"'"],
["two_added_hosted_modules",'  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift"\n])','  "P196.UniformSixRelaxationProbe.Query22C0MiddlePairEleventhLift",\n'+I.group.modules.map(m=>"  "+JSON.stringify(m)).join(",\n")+'\n])',2],
["current_target_list_and_closed_prefix","NEW = "+oldList,"C0PREFIX2 = set("+prefix+")\nNEW = "+newList],
["prior373_context_read","    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base373_raw = public(c['base373_context'])\n    assert digest(base373_raw) == BASE373_SHA\n    base373 = json.loads(base373_raw)\n    assert len(base373['modules']) == 373 and len(base373['files']) == 926\n"],
["current_module_count","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 373","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 375"],
["current_file_count","assert len(ctx['files']) == 926","assert len(ctx['files']) == 930"],
["base365_exact_relation","(ADDED - LATER1 - ZERO1 - C0PREFIX4)","(ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2)"],
["new_context_exact_relation","    assert set(ctx['modules']) == set(base369['modules']) | C0PREFIX4","    assert set(base373['modules']) == set(base369['modules']) | C0PREFIX4\n    assert not C0PREFIX2 & set(base373['modules'])\n    assert set(ctx['modules']) == set(base373['modules']) | C0PREFIX2"],
["prior373_complete_row_preservation","base357, base365, base367, base368, base369):","base357, base365, base367, base368, base369, base373):"],
["twentyfirst_original_group","len(c['accepted_after322_groups']) == 20","len(c['accepted_after322_groups']) == 21",2],
["copy_and_staging_comments","# All49 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the11 frozen reviewed remaining C0 sources.","# All51 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the9 frozen reviewed remaining C0 sources."],
["staged_file_count","len(expected_files) == 937","len(expected_files) == 939"],
["recovery_status","EXACT_371_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_373_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"],
["prior373_recovery_hash","        'base369_context_sha256': digest(base369_raw),","        'base373_context_sha256': digest(base373_raw),\n        'base369_context_sha256': digest(base369_raw),"],
["hosted_recovery_count","'hosted_accepted_pairs': 371","'hosted_accepted_pairs': 373"],
["recovery_filename","accepted373-mixed-recovery.json","accepted375-mixed-recovery.json"]
];specs[2][1]+="\nLATER1 =";specs[2][2]+="\nLATER1 =";specs[2][3]=1;return specs;})