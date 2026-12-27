function resolveDirectImportSelector(s){
 const raw=s.files['run_first_compile.py'].raw;
 const match=/need\(direct == inventory\['direct_p196_imports'\] ==\s*(\["P196\.FoldedDFAMonitor\.NativeRefinements\.PersistentPrefixRegister0001"\])/.exec(raw);
 const actual=match?JSON.parse(match[1]):null;
 const expected=JSON.parse(s.files['compile_source/harness/import_inventory.json'].raw).direct_p196_imports;
 return{schema:'p196.focused385.repair2.selector_resolution.v1',id:'installed_closure_direct_import_literal',status:JSON.stringify(actual)===JSON.stringify(expected)?'PASS':'FAIL',actual,expected,resolves:'F385R2-REVIEW-001',reason:'The genuine consumed literal is double-quoted; correction is only the reviewer selector.',source_mutations:0,prior_passes_replayed:0};
}