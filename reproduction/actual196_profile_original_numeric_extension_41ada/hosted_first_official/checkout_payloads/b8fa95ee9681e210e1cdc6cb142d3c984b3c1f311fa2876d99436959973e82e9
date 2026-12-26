function(I,H,derive){
 let s=I.parent; const all=[];
 function edit(from,to,label){const count=s.split(from).length-1;if(!count)throw Error("Missing edit "+label);const r=derive(s,[[from,to,count]],H);all.push(...r.derivation.operations.map(o=>({...o,label})));s=r.source;}
 function block(start,end,to,label){const a=s.indexOf(start),b=s.indexOf(end,a);if(a<0||b<=a)throw Error("Block boundary "+label);edit(s.slice(a,b),to,label);}
 for(const [a,b]of [
 ["ProfileCompactNumericClause","ProfileCompactNativeWitness"],
 ["profile_compact_numeric_clause","profile_compact_native_witness"],
 ["profile-compact-numeric-clause","profile-compact-native-witness"],
 ["repair1_first_compile","compile_repair_0001"],
 ["accepted_localized_wrapper.py.template","accepted_family_wrapper.py.template"],
 ["history/accepted_scope_preparation/manifest.json","history/accepted_scope_preparation/source_manifest.json"]
 ])edit(a,b,"Owned target/path label");
 for(const [key,value]of Object.entries(I.constants)){
  const re=new RegExp("^"+key+" = [^\\n]+$","m"),m=s.match(re);if(!m)throw Error("Missing constant "+key);
  edit(m[0],key+" = "+(typeof value==="string"?"'"+value+"'":String(value)),"Actual "+key);
 }
 edit("PHASE_MANIFEST = '"+I.constants.PHASE_MANIFEST+"'","PHASE_MANIFEST = '"+I.constants.PHASE_MANIFEST+"'\nSTRICT_PEER = '"+I.strict_peer+"'\nPHASE_PLAN = '"+I.phase_plan+"'","Independent original strict peer and original phase plan");
 edit("(INTAKE / 'primary.json', COMPILED_REVIEW),","(INTAKE / 'primary.json', COMPILED_REVIEW),\n                      (INTAKE / 'independent_actual_strict_review.json', STRICT_PEER),\n                      (D / 'original_hosted_compile_source/plan.json', PHASE_PLAN),","Additional actual acceptance pins");
 edit("7250eeec277a1c8932bdbf025ca6cdf6f37598a03c2d990a77b3ddd64087742c",I.contract_sha,"Exact two-parent contracts");
 block("def accepted_primary_view(","def main():",I.adapter+"\n","Accepted Image/Compact adapter unchanged");
 let merge=I.merge;
 merge=merge.replace("    ancestor_pairs = dict(inherited)\n","    inventory, spec = load(D / 'harness/import_inventory.json'), load(D / 'harness/endpoint_plan.json')\n    ancestor_pairs = dict(allowed)\n");
 merge=merge.replace("contracts['module'] == module and contracts['source_sha256'] == row['source_sha256']","contracts['module'] == MOD and contracts['source_sha256'] == SOURCE");
 merge=merge.replace("    closures = {}\n","    closures = {}\n    new_dependency_reports = []\n").replace("        report = accepted_primary_view(group, original, acceptance, contract)\n","        report = accepted_primary_view(group, original, acceptance, contract)\n        new_dependency_reports.append(report)\n");
 merge=merge.replaceAll("plan['compiler_sha256']","COMPILER").replaceAll("plan['checker_sha256']","CHECKER");
 merge=merge.replace("    need(len(inherited) == 90 and inherited == plan['accepted_module_pins'],\n         'Exact accepted90 source/object union')","    need(len(inherited) == 90, 'Exact accepted90 source/object union')\n    allowed = inherited");
 block("    ancestor_pairs = dict(allowed)\n","    need(inventory['prospective_total_module_closure']",merge,"Same accepted Image84/Compact85 union");
 edit("inventory['prospective_total_module_closure'] == 86 and inventory['accepted_dependency_modules'] == 85","inventory['prospective_total_module_closure'] == 91 and inventory['accepted_dependency_modules'] == 90","Native transitive scope");
 block("    short_endpoints = [","    source = B.joinpath",`    short_endpoints = ['original_invariant_has_compact_native_witness']
    qualified_endpoints = [NS + '.' + name for name in short_endpoints]
    need(spec['schema'] == 'p196-single-new-compact-native-witness-source-endpoints-v1' and
         spec['module'] == MOD and spec['source_sha256'] == SOURCE and spec['namespace'] == NS and
         spec['source_bytes'] == 4137 and spec['module_count'] == spec['endpoint_count'] == 1 and
         spec['endpoints'] == short_endpoints and spec['qualified_endpoints'] == qualified_endpoints and
         spec['required_import_count'] == spec['accepted_dependency_modules'] == 90 and
         spec['complete_target_closure'] == spec['prospective_total_module_closure'] == 91 and
         spec['direct_imports'] == inventory['direct_imports'] ==
             ['P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileTransitionImage',
              'P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCompactTransitionSeparator'],
         'Exact sole unqualified endpoint, qualified audit and accepted direct imports')
`,"Genuine Native endpoint schema");
 edit("source.stat().st_size == 12883","source.stat().st_size == 4137","Exact repaired source bytes");
 edit("len(inventory['modules']) == 85","len(inventory['modules']) == 90","All90 import rows");
 edit("len(closure) == 86","len(closure) == 91","Complete91 closure");
 block("    derivation = load(G / 'wrapper_derivation.json')","    ast.parse(template)",`    derivation = load(G / 'wrapper_derivation.json')
    need(derivation['parent_sha256'] == PARENT_TEMPLATE and derivation['template_sha256'] == TEMPLATE and
         derivation['forward_exact'] is True and derivation['inverse_exact'] is True and
         derivation['operation_count'] == len(derivation['operations']) == 19 and
         derivation['replacement_count'] == 21,
         'Exact reviewed Family-to-Native cumulative template derivation')
    inverse = template
    for edit in reversed(derivation['operations']):
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['output_sha256'],
             'Exact inverse intermediate template identity')
        positions = edit['positions_in_output']
        need(len(positions) == edit['count'] and positions == sorted(set(positions)),
             'Exact inverse occurrence positions')
        for position in reversed(positions):
            need(inverse[position:position + len(edit['to'])] == edit['to'], 'Exact inverse offset')
            inverse = inverse[:position] + edit['from'] + inverse[position + len(edit['to']):]
        need(hashlib.sha256(inverse.encode()).hexdigest() == edit['input_sha256'],
             'Exact inverse parent intermediate identity')
    need(inverse == old, 'Controller must exactly invert to the reviewed Family template')
`,"Genuine19/21 wrapper derivation shape");
 return{source:s,operations:all,subject_calls:0};
}
