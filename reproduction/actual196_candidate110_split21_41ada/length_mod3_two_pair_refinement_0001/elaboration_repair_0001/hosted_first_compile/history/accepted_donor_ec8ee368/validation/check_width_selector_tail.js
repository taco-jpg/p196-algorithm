function checkGenericLengthWidthSelectorTail(s){
 const actual=Array.from(s.files["restore_inputs.py"].raw.matchAll(/re\.fullmatch\('\[0-9a-f\]\{(\d+)\}'/g)).map(x=>Number(x[1]));
 const expected=[40,64,64,40,40,64,64];
 return{phase:"current_executable_predicates_selector_tail",checks:[{id:"corrected complete hex-width selector",phase:"current_executable_predicates_selector_tail",status:JSON.stringify(actual)===JSON.stringify(expected)?"PASS":"FAIL",actual,expected}],source_changed:false,subject_programs_executed:0,prior_successful_checks_replayed:0};
}
return checkGenericLengthWidthSelectorTail;
