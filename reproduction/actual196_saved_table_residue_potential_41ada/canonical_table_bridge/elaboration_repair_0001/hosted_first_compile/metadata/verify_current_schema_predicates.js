function verifyCurrentSchemaPredicates(S,root){
 const val=p=>JSON.parse(S.raws[p].raw),src=p=>S.raws[p].raw;
 const rows=[
 ["guard binding schema","require_actual_dependencies.py","binding['schema'] == '"+val("dependency_binding.json").schema+"'"],
 ["guard contract schema","require_actual_dependencies.py","contracts['schema'] == '"+val("acceptance_contracts.json").schema+"'"],
 ["guard genuine Root schema","require_actual_dependencies.py","root_review['schema'] == '"+root.value.schema+"'"],
 ["guard source inventory schema","require_actual_dependencies.py","source_inventory['schema'] == '"+val("reference/accepted_source_inventory.json").schema+"'"],
 ["installer compile contract schema","install_new_source.py","contract['schema']=='"+val("compile_source/first_compile_contract.json").schema+"'"],
 ["installer compile contract status","install_new_source.py","contract['status']=='"+val("compile_source/first_compile_contract.json").status+"'"],
 ["coordinator plan status","run_first_compile.py","plan['status'] == '"+val("plan.json").status+"'"],
 ["wrapper reviewed operations status","official/run_same_object.py","'"+val("plan.json").required_review_status+"'"]
 ];
 return rows.map(([name,path,literal])=>({name,path,literal,actual:src(path).includes(literal),expected:true,passed:src(path).includes(literal)}));
}