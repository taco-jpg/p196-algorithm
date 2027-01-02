function replayPaddingRelativeCurrent29(bank){
 const H=Function(bank.hash_utility.text+";return lowMemoryTextIdentity;")(),J=x=>JSON.stringify(x,null,2)+"\n",map=JSON.parse(bank.replay_map.text),rows=[];
 const need=(name,ok)=>{rows.push({name,pass:!!ok});if(!ok)throw Error(name);};
 for(const[k,r]of Object.entries(bank))need("identity:"+k,JSON.stringify(H(r.text))===JSON.stringify(r.identity));
 const args=s=>Object.assign(Object.fromEntries(Object.entries(s.records).map(([k,n])=>[k,bank[n]])),s.literals);
 const parsed=Function(bank.parser.text+";return pythonFunctionSpans;")();
 const selection=Function(bank.selection_builder.text+";return buildPaddingRelativeSelection;")()(args(map.selection_builder),H);
 need("complete_selection_regeneration",J(selection)===bank.selection.text);
 const generated=Function(bank.generator.text+";return preparePaddingRelativeTwo29;")()(args(map.generator),H,parsed);
 for(const[k,n]of Object.entries(map.current_output_bank_keys))need("complete_generated:"+k,generated[k].text===bank[n].text&&JSON.stringify(generated[k].identity)===JSON.stringify(bank[n].identity));
 const fixture=Function(bank.fixture_generator.text+";return makePaddingRelativeFixture;")()(args(map.fixture_generator),H);
 need("complete_fixture_regeneration",J(fixture)===bank.fixture.text);
 const B=Object.fromEntries(map.checker_input_order.map(k=>[k,bank[map.checker_bank_keys[k]]]));
 const report=Function(bank.checker.text+";return checkPaddingRelative29;")()(B,H,fixture);
 need("complete_check_report_regeneration",J(report)===bank.checks.text);
 return{schema:"P196_PADDING_RELATIVE_CURRENT29_REPLAY_V1",status:"EXACT_CURRENT_INPUT_REPLAY_PASS",rows,total:rows.length,control_comparisons:report.total,authority_rejections:report.negative_total,python_executed:false,native_executed:false,original_endpoints_read:0};
}
