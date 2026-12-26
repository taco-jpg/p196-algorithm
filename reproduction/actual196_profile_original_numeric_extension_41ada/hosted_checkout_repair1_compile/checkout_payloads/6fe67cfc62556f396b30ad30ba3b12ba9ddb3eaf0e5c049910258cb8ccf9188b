function(I,H,derive){
 let s=I.parent;const all=[];
 function edit(from,to,label){const count=s.split(from).length-1;if(!count)throw Error("Missing edit "+label);const r=derive(s,[[from,to,count]],H);all.push(...r.derivation.operations.map(o=>({...o,label})));s=r.source;}
 function block(start,end,to,label){const a=s.indexOf(start),b=s.indexOf(end,a);if(a<0||b<=a)throw Error("Block boundary "+label);edit(s.slice(a,b),to,label);}
 block("    original_report = load(D / 'hosted_first_compile/compiled_only_report.json')","    original_inputs = load(D / 'harness/execution_inputs.json')",I.validation,"Actual original strict schemas and separately preserved failure");
 edit("== 1811","== 2849","All2849 original expectations");
 edit("All original1811 expectations","All original2849 expectations","Protection label");
 edit("every original1811 input","every original2849 input","Fresh runtime label");
 edit("len(original_map) == 1812","len(original_map) == 2850","Full2850 compile map");
 block("    preserved = load(INTAKE / 'source_manifest.json')","    for manifest_root, manifest_name, manifest_sha, count in [",I.custody,"Exact twenty-body original custody schema");
 edit("(G / 'history/accepted_scope_preparation', 'manifest.json', SCOPE_MANIFEST, 21)","(G / 'history/accepted_scope_preparation', 'source_manifest.json', SCOPE_MANIFEST, 175)","All176 scope source identities");
 edit("(D / 'original_hosted_compile_source', 'source_manifest.json', PHASE_MANIFEST, 123)","(D / 'original_hosted_compile_source', 'source_manifest.json', PHASE_MANIFEST, 394)","All395 repaired compile source identities");
 block("        if manifest_root == D / 'original_hosted_compile_source':","        seen_source = set()",I.phaseCheck,"Actual source manifest fields");
 edit("INTAKE / 'original/native_runtime_ready.json'","INTAKE / 'raw/native_runtime_ready.json'","Exact retained original raw READY");
 edit("'module_count': 1, 'endpoint_count': 6","'module_count': 1, 'endpoint_count': 1","Sole official endpoint");
 edit("'accepted_import_module_count': 85","'accepted_import_module_count': 90","All90 accepted imports");
 edit("'modules': 1, 'endpoints': 6, 'accepted_imports': 85, 'closure_modules': 86","'modules': 1, 'endpoints': 1, 'accepted_imports': 90, 'closure_modules': 91","Freeze scope1/1 and90/91");
 edit("0344d28146841fdbdbfd4bf0184c7dcf63617e8f","d92d321f69bf424bc7eed4c441050b7c211f4e83","Original repaired strict accepted result");
 edit("4b9d18f65e7d5fba877bb2990693ba3191549a73","6eca469555f8c10fcb7a6dd5fc371be0a4d81abf","Actual original compile source");
 edit("51857553506","51870105182","Actual original run");
 edit("160324699064","160364992560","Actual original job");
 edit("17876283620","17880599003","Unread original artifact locator");
 edit("fff7cbf4c0c7edbacb8b26871920a8d82eab7af64ea109423dec6334ee664a03","80f24228137d97a29cdcfed9aa527f91f4c4531aa5973201a445309c11e41ff3","Original provider artifact digest without reading archive");
 edit("'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'scope_template_review_sha256': SCOPE_REVIEW,","'independent_compiled_only_review_sha256': COMPILED_REVIEW, 'independent_actual_strict_peer_sha256': STRICT_PEER,\n            'independent_actual_strict_peer_commit': '0358486011f6213aa348ea6cd7433443faa85c64',\n            'scope_template_review_sha256': SCOPE_REVIEW,","Independent actual-copy peer");
 edit("'new_profile_compact_native_witness': True, 'chosen_witness_only': True,\n            'candidate_cut_support_required': True, 'both_native_transition_columns_preserved': True,","'new_profile_compact_native_witness': True, 'chosen_witness_only': True,\n            'original_invariant_premise_required': True, 'actual_Reach_cut_support_constructed': True,\n            'symbolic_compact_clauses_only': True, 'invariant_existence_asserted': False,\n            'both_native_transition_columns_preserved': True,","Exact conditional original-invariant scope");
 return{source:s,operations:all,subject_calls:0};
}
