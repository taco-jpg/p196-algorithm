(function remaining2WrapperSpecs(I,U){
 const old=I.caller,bh=I.baselineHandoff,newList=U.json(old.target_order.slice(5)).trimEnd(),oldList=U.json(old.target_order).trimEnd(),prefix=U.json(I.group.modules).trimEnd();
 return [
 ["scope_docstring",'"""Copy-only377: 375 hosted pairs plus two qualified local original pairs; only7 remaining C0 sources are new."""','"""Copy-only382: 380 hosted pairs plus two qualified local original pairs; only2 remaining C0 sources are new."""'],
 ["current_and_prior_context","CONTEXT_SHA = '"+bh.accepted_context.sha256+"'","CONTEXT_SHA = '"+I.closedPins.context.sha256+"'\nBASE377_SHA = '"+bh.accepted_context.sha256+"'"],
 ["five_added_hosted_modules",'  "P196.UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement"\n])\nLATER1 =','  "P196.UniformSixRelaxationProbe.Query22C0SevenEleventhRefinement",\n'+I.group.modules.map(m=>"  "+JSON.stringify(m)).join(",\n")+'\n])\nLATER1 ='],
 ["current_target_list_and_closed_prefix","NEW = "+oldList,"C0SEVEN5 = set("+prefix+")\nNEW = "+newList],
 ["prior377_context_read","    context_raw = public(c['accepted_context'])\n","    context_raw = public(c['accepted_context'])\n    base377_raw = public(c['base377_context'])\n    assert digest(base377_raw) == BASE377_SHA\n    base377 = json.loads(base377_raw)\n    assert len(base377['modules']) == 377 and len(base377['files']) == 934\n"],
 ["current_module_count","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 377","assert ctx['modules'] == c['modules'] and len(ctx['modules']) == 382"],
 ["current_file_count","assert len(ctx['files']) == 934","assert len(ctx['files']) == 944"],
 ["base365_exact_relation","(ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2 - C0NINE2)","(ADDED - LATER1 - ZERO1 - C0PREFIX4 - C0PREFIX2 - C0NINE2 - C0SEVEN5)"],
 ["new_context_exact_relation","    assert set(ctx['modules']) == set(base375['modules']) | C0NINE2","    assert set(base377['modules']) == set(base375['modules']) | C0NINE2\n    assert not C0SEVEN5 & set(base377['modules'])\n    assert set(ctx['modules']) == set(base377['modules']) | C0SEVEN5"],
 ["prior377_complete_row_preservation","base357, base365, base367, base368, base369, base373, base375):","base357, base365, base367, base368, base369, base373, base375, base377):"],
 ["twentythird_original_group","len(c['accepted_after322_groups']) == 22","len(c['accepted_after322_groups']) == 23",2],
 ["copy_and_staging_comments","# All53 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the7 frozen reviewed remaining C0 sources.","# All58 hosted additions and both separately qualified local pairs are now restored.\n    # Stage only the2 frozen reviewed remaining C0 sources."],
 ["staged_file_count","len(expected_files) == 941","len(expected_files) == 946"],
 ["recovery_status","EXACT_375_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS","EXACT_380_HOSTED_PLUS_2_LOCAL_PAIRS_RESTORED_NO_PROOF_CALLS"],
 ["prior377_recovery_hash","        'base375_context_sha256': digest(base375_raw),","        'base377_context_sha256': digest(base377_raw),\n        'base375_context_sha256': digest(base375_raw),"],
 ["hosted_recovery_count","'hosted_accepted_pairs': 375","'hosted_accepted_pairs': 380"],
 ["recovery_filename","accepted377-mixed-recovery.json","accepted382-mixed-recovery.json"],
 ["inherited_current_scope_comment","# Copy those four originals and forty-nine further hosted objects, then the two local pairs and7 new sources.","# Copy those four originals and fifty-four further hosted objects, then the two local pairs and2 new sources."]
 ];
})