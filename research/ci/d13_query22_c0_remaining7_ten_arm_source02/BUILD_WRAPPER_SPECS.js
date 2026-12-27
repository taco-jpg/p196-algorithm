(function(I,U){
 const old=I.caller,bh=I.baselineHandoff,newList=U.json(old.target_order.slice(2)).trimEnd(),oldList=U.json(old.target_order).trimEnd(),prefix=U.json(I.group.modules).trimEnd();
 return [
 ["scope_docstring",'"""Copy-only375: 373 hosted pairs plus two qualified local original pairs; only9 remaining C0 sources are new."""','"""Copy-only377: 375 hosted pairs plus two qualified local original pairs; only7 remaining C0 sources are new."""'],
 ["current_and_prior_context","CONTEXT_SHA = '"+bh.accepted_context.sha256+"'","CONTEXT_SHA = '"+I.closedPins.context.sha256+"'\nBASE375_SHA = '"+bh.accepted_context.sha256+"'"],
 ["two_added_hosted_modules",'  "P196.UniformSixRelaxationProbe.Query22C0ThreeNinthCore"\n])\nLATER1 =','  "P196.UniformSixRelaxationProbe.Query22C0ThreeNinthCore",\n'+I.group.modules.map(m=>"  "+JSON.stringify(m)).join(",\n")+'\n])\nLATER1 ='],
 ["current_target_list_and_closed_prefix","NEW = "+oldList,"C0NINE2 = set("+prefix+")\nNEW = "+newList],
 ["prior375_context_read","    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base375_raw = public(c['base375_context'])\n    assert digest(base375_raw) == BASE375_SHA\n    base375 = json.loads(base375_raw)\n    assert len(base375['modules']) == 375 and len(base375['files']) == 930\n"],
 ["current_module_count","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 375","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 377"],
 ["current_file_count","assert len(ctx['files']) == 930","assert len(ctx['files']) == 934"],
 ["base365_exact_relation","(ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2)","(ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2 - C0NINE2)"],
 ["new_context_exact_relation","    assert set(ctx['modules']) == set(base373['modules']) | C0PREFIX2","    assert set(base375['modules']) == set(base373['modules']) | C0PREFIX2\n    assert not C0NINE2 & set(base375['modules'])\n    assert set(ctx['modules']) == set(base375['modules']) | C0NINE2"],
 ["prior375_complete_row_preservation","base357, base365, base367, base368, base369, base373):","base357, base365, base367, base368, base369, base373, base375):"],
 ["twentysecond_original_group","len(c['accepted_after322_groups']) == 21","len(c['accepted_after322_groups']) == 22",2],
 ["copy_and_staging_comments","# All51 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the9 frozen reviewed remaining C0 sources.","# All53 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the7 frozen reviewed remaining C0 sources."],
 ["staged_file_count","len(expected_files) == 939","len(expected_files) == 941"],
 ["recovery_status","EXACT_373_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_375_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"],
 ["prior375_recovery_hash","        'base373_context_sha256': digest(base373_raw),","        'base375_context_sha256': digest(base375_raw),\n        'base373_context_sha256': digest(base373_raw),"],
 ["hosted_recovery_count","'hosted_accepted_pairs': 373","'hosted_accepted_pairs': 375"],
 ["recovery_filename","accepted375-mixed-recovery.json","accepted377-mixed-recovery.json"],
 ["inherited_current_scope_comment","# Copy those four originals and forty-one further hosted objects, then the two local pairs and15 new sources.","# Copy those four originals and forty-nine further hosted objects, then the two local pairs and7 new sources."]
 ];
})