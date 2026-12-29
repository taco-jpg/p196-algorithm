return function reviewIntakePaths(H,raws,actualRunner) {
 const rows=[],add=(id,pass)=>rows.push({id,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const d=JSON.parse(raws.delta);
 const expected=[
 {before:' const target=targets[0],module=target.module,checks=[];',after:' const target=targets[0],module=target.module,objectModulePath=module.split(".").join("/"),checks=[];'},
 {before:'oneBySuffix(s.protected_before,"/objects/"+module+".olean")',after:'oneBySuffix(s.protected_before,"/objects/"+objectModulePath+".olean")'},
 {before:'oneBySuffix(s.protected_after,"/objects/"+module+".olean")',after:'oneBySuffix(s.protected_after,"/objects/"+objectModulePath+".olean")'},
 {before:'scope_qualification:"Conditional SAME-ancestor theorem with complete original hypotheses. No global P196 closure or contradiction."',after:'scope_qualification:"Scoped theorem with its exact complete input hypotheses. No global P196 closure is inferred."'}];
 add("whole_baseline_pin",eq(H.fingerprint(raws.baseline),d.baseline));
 add("whole_candidate_pin",eq(H.fingerprint(raws.candidate),d.candidate));
 add("four_exact_changed_spans",eq(d.edits,expected));
 let forward=raws.baseline;
 for(let i=0;i<expected.length;i++){const e=expected[i];add("unique_forward_"+i,forward.split(e.before).length-1===1);forward=forward.replace(e.before,e.after);}
 add("whole_forward",forward===raws.candidate);
 let inverse=raws.candidate;
 for(let i=expected.length-1;i>=0;i--){const e=expected[i];add("unique_inverse_"+i,inverse.split(e.after).length-1===1);inverse=inverse.replace(e.after,e.before);}
 add("whole_inverse",inverse===raws.baseline);
 add("only_three_path_variable_mentions",raws.candidate.split("objectModulePath").length-1===3);
 add("both_old_object_suffixes_replaced",!raws.candidate.includes('"/objects/"+module+".olean"')&&expected.slice(1,3).every(e=>raws.candidate.includes(e.after)));
 add("source_command_filename_unchanged",raws.candidate.includes('s.command.at(-1)===module+(i===0?"":"Audit")+".lean"'));
 add("source_binding_filename_unchanged",raws.candidate.includes('cf["source/"+module+suffix+".txt"]')&&raws.candidate.includes('oneBySuffix(leaf[0].protected_before,"/source/"+module+suffix)'));
 add("object_uniqueness_guard_unchanged",raws.candidate.includes('ck("unique protected "+suffix,rows.length===1);return rows[0][1];'));
 add("whole_wrapper_bigint_rule_unchanged",raws.candidate.includes('const ns=BigInt(r.current_runner_charge_ns);')&&raws.candidate.includes('ns>0n&&sec===r.current_runner_charge_seconds'));
 add("permanent_unknown_scope_unchanged",raws.candidate.includes('old70705:"INTERRUPTED_UNKNOWN",unknown_remainder:"UNQUANTIFIED"'));
 const helper=actualRunner.slice(actualRunner.indexOf("def module_path("),actualRunner.indexOf("\ndef validate_closed_manifest("));
 add("actual_runner_module_directory_rule",helper.includes('return Path(*name.split(".")).with_suffix(suffix)')&&helper.includes('Unsafe module identity'));
 add("saved_author_examples_retained_without_execution",d.cases.length===4&&d.cases[2].module==="P196.Direct196Nongrowth.KFourUnitFourReflectedEscapeWordCore"&&d.cases[3].module==="P196.Direct196Nongrowth.KFourUnitFourASevenP22Physical");
 let parsed=false;try{new Function(raws.candidate);parsed=true;}catch(e){}
 add("javascript_parse_only_no_invocation",parsed);
 return {schema:"p196-cap-root-intake-module-path-current-checks-v1",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),rows,scope:"Current four-span DATA consumer delta only; no intake/native/provider call or author-case evaluation.",execution:{candidate_invocation:0,old_intake:0,native:0,provider:0,author_examples:0}};
};
