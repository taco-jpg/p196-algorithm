function fixtureBlocks(source){
 const lines=source.split("\n"),starts=[];let offset=0;
 for(let i=0;i<lines.length;i++){const m=/^( {0,4})def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(m)starts.push({name:m[2],indent:m[1].length,line:i+1,start:offset});offset+=lines[i].length+1;}
 return starts.map(x=>{const next=starts.find(y=>y.start>x.start&&y.indent<=x.indent);let end=next?next.start:source.length;if(x.indent===0){const main=source.indexOf('\nif __name__ == "__main__":',x.start);if(main>=0&&main<end)end=main+1;}return {...x,end,full:source.slice(x.start,end)};});
}
function pythonLexicalBoundary(source){
 const stack=[];let i=0,quote=null,triple=false,comment=false,line=1;
 while(i<source.length){const c=source[i];if(c==="\n"){line++;comment=false;}
  if(comment){i++;continue;}
  if(quote){if(c==="\\"){i+=2;continue;}if(triple){if(source.slice(i,i+3)===quote.repeat(3)){quote=null;triple=false;i+=3;}else i++;}else if(c===quote){quote=null;i++;}else{if(c==="\n")return{pass:false,error:"newline in single-line string",line};i++;}continue;}
  if(c==="#"){comment=true;i++;continue;}
  if(c==="'"||c==='"'){quote=c;triple=source.slice(i,i+3)===c.repeat(3);i+=triple?3:1;continue;}
  if("([{".includes(c))stack.push({c,line});
  if(")]}".includes(c)){const old=stack.pop();if(!old||"([{".indexOf(old.c)!==")]}".indexOf(c))return{pass:false,error:"bracket mismatch",line};}
  i++;
 }
 return{pass:quote===null&&stack.length===0,unclosed_string:quote,unclosed_brackets:stack.length,lines:line};
}
function reviewRemaining19Fixture(input,H){
 const {baseline,current,controller,operations,restoration,api,history,contract,controllerInverse}=input;
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ck=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 for(const [name,d] of Object.entries({baseline,controller,restoration,api,history,contract,controllerInverse}))ck("input_pin:"+name,eq(H.pin(d.text),d.pin),d.pin);
 const old=fixtureBlocks(baseline.text),now=fixtureBlocks(current),oldTests=old.filter(x=>x.indent===4&&x.name.startsWith("test_")),newTests=now.filter(x=>x.indent===4&&x.name.startsWith("test_"));
 ck("fixed38",newTests.length===38&&current.includes("EXPECTED_TESTS = 38\n"),newTests.map(x=>x.name));
 ck("case_numbers",eq(newTests.map(x=>Number(/^test_(\d+)_/.exec(x.name)[1])),Array.from({length:38},(_,i)=>i+1)),newTests.map(x=>x.name));
 ck("all_old35_retained",oldTests.slice(0,35).every((r,i)=>newTests[i].name.slice(0,8)===r.name.slice(0,8)),oldTests.slice(0,35).map(x=>x.name));
 const changedNumbers=new Set([9,10,21,32,35,37]),blockReports=[];
 for(let i=0;i<37;i++){const a=oldTests[i],b=newTests[i],same=a.full===b.full,allowed=changedNumbers.has(i+1);ck("case_preservation:"+String(i+1).padStart(2,"0"),allowed||same,{name_before:a.name,name_after:b.name,before:H.pin(a.full),after:H.pin(b.full),unchanged:same,permitted_adaptation:allowed});blockReports.push({number:i+1,before_name:a.name,after_name:b.name,before:a.full,after:b.full,before_pin:H.pin(a.full),after_pin:H.pin(b.full),unchanged:same});}
 for(const a of old.filter(x=>x.indent===4&&!x.name.startsWith("test_"))){const b=now.find(x=>x.indent===4&&x.name===a.name);ck("helper_unchanged:"+a.name,b&&a.full===b.full,{before:H.pin(a.full),after:b&&H.pin(b.full)});}
 const oldMain=old.find(x=>x.indent===0&&x.name==="main"),newMain=now.find(x=>x.indent===0&&x.name==="main");
 ck("main_body_unchanged",oldMain.full===newMain.full,H.pin(newMain.full));
 ck("report_flag",newMain.full.includes('parser.add_argument("--report", required=True)'),H.pin(newMain.full));
 ck("exact_count_refusal",newMain.full.includes("suite.countTestCases() != EXPECTED_TESTS")&&newMain.full.includes("result.testsRun == EXPECTED_TESTS and not result.skipped"),H.pin(newMain.full));
 let t=baseline.text;for(let i=0;i<operations.length;i++){const o=operations[i];ck("forward:"+i,t.slice(o.at_utf16,o.at_utf16+o.before.length)===o.before,{label:o.label,before:H.pin(o.before),after:H.pin(o.after)});t=t.slice(0,o.at_utf16)+o.after+t.slice(o.at_utf16+o.before.length);}
 ck("whole_forward",t===current,H.pin(t));
 for(let i=operations.length-1;i>=0;i--){const o=operations[i];ck("inverse:"+i,t.slice(o.at_utf16,o.at_utf16+o.after.length)===o.after,o.label);t=t.slice(0,o.at_utf16)+o.before+t.slice(o.at_utf16+o.after.length);}
 ck("whole_inverse",t===baseline.text,H.pin(t));
 const lexer=pythonLexicalBoundary(current);ck("lexical_delimiters_only",lexer.pass,lexer);
 const controlNames=new Set([...controller.text.matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Z][A-Z0-9_]*)\s*=)/gm)].map(x=>x[1]||x[2]));
 const used=[...new Set([...current.matchAll(/\bC\.([A-Za-z_]\w*)/g)].map(x=>x[1]))].sort();
 for(const name of used)ck("called_controller_name:"+name,name==="__file__"||controlNames.has(name),name);
 const M=restoration.value,A=api.value,V=history.value;
 ck("scope_counts",eq([M.scope.subjects,M.scope.original_dependencies,M.scope.accepted191_dependencies,M.scope.other_original_dependencies,M.scope.total_modules,M.scope.new_source_axiom_commands],[19,167,104,63,186,185]),M.scope);
 ck("required_cases",M.required_synthetic_cases===38&&contract.value.required_synthetic_cases===38,M.required_synthetic_cases);
 ck("recent_metadata23",Object.keys(A.metadata_bindings).length===23,Object.keys(A.metadata_bindings));
 ck("recent24",A.selected_modules.length===24&&A.original_objects.length===24,A.selected_modules);
 ck("subject_history19",V.subjects.length===19,V.counts);
 ck("history_counts",eq(V.counts,{current_source_first_invocations:13,observed_failure_repair_invocations:6,source_inferred_blocked_amendments:6,unchanged_blocked_sources:7,qualification_gap_reverifications:0,accepted_original_recompiles:0}),V.counts);
 const test=n=>newTests[n-1].full;
 ck("Forward_full_body_retained",test(6)===oldTests[5].full,H.pin(test(6)));
 ck("audit_install_interrupt_full_body_retained",test(18)===oldTests[17].full,H.pin(test(18)));
 ck("audit_rejections_full_body_retained",test(22)===oldTests[21].full,H.pin(test(22)));
 ck("Std2_full_body_retained",test(36)===oldTests[35].full,H.pin(test(36)));
 ck("case21_only_counts_changed",test(21)===oldTests[20].full.replace("self.assertEqual(total, 200)","self.assertEqual(total, 185)").replace("self.assertEqual(shared_namespace, 187)","self.assertEqual(shared_namespace, 182)"),H.pin(test(21)));
 ck("case35_only_protocol_changed",test(35)===oldTests[34].full.replaceAll("P196_THROUGH36_LIGHT_","P196_THROUGH36_REMAINING19_").replaceAll("p196-through36-light-retained-text-parts-v1","p196-through36-remaining19-retained-text-parts-v1"),H.pin(test(35)));
 ck("current_protocol_binding",controller.text.includes("P196_THROUGH36_REMAINING19_RETAINED_BEGIN_BASE64=")&&test(35).includes("P196_THROUGH36_REMAINING19_RETAINED_BEGIN_BASE64="),H.pin(test(35)));
 ck("case37_four_batches",test(37).includes('for batch_name in ("native7", "global96", "forest7", "native33"):')&&test(37).includes('"batch_counts": {"native7": 5, "global96": 1, "forest7": 4, "native33": 14}'),H.pin(test(37)));
 ck("case37_three_argument_history",test(37).includes("C.authenticate_subject_history(manifest, history, original33)")&&test(37).includes("C.authenticate_subject_history(bm, bh, bo)")&&!test(37).includes("C.authenticate_subject_history(manifest, history)"),H.pin(test(37)));
 ck("case37_truthful_categories",["OBSERVED_FAILURE_PROOF_ONLY_REPAIR","BLOCKED_SOURCE_INFERRED_PROOF_AMENDMENT","UNCHANGED_ORIGINALLY_BLOCKED_SOURCE"].every(x=>test(37).includes(x)),H.pin(test(37)));
 ck("case38_exact_authenticator",test(38).includes("C.authenticate_native33_originals(manifest, api, metadata)")&&test(38).includes("C.authenticate_native33_originals(bm, ba, md)"),H.pin(test(38)));
 ck("case38_mocks",["git_blob","api_json","bounded_gzip","decode_object","copy_original","read_foundation_tar","run_process"].every(x=>test(38).includes('mock.patch.object(C, "'+x+'"')),H.pin(test(38)));
 ck("case38_pending_raw_receipt",test(38).includes('"raw_verification_completed": False, "raw_installations": 0'),H.pin(test(38)));
 ck("case38_full_partition",test(38).includes("[14, 6, 13]")&&test(38).includes('self.assertEqual(len(old_rows), 153)'),H.pin(test(38)));
 ck("case38_no_axiom_empty_index",test(38).includes('if row["module"] in C.NATIVE33_SELECTED_MODULES and row["axioms"]')&&!test(38).includes("module = C.NATIVE33_SELECTED_MODULES[0]"),H.pin(test(38)));
 const statuses=V.subjects.reduce((a,r)=>(a[r.preparation_kind]=(a[r.preparation_kind]||0)+1,a),{});
 ck("history_three_partitions",eq(statuses,{OBSERVED_FAILURE_PROOF_ONLY_REPAIR:6,UNCHANGED_ORIGINALLY_BLOCKED_SOURCE:7,BLOCKED_SOURCE_INFERRED_PROOF_AMENDMENT:6}),statuses);
 const testsAPI=newTests.map(x=>({name:x.name,start_char:x.start,end_char:x.end,start_byte:H.utf8(current.slice(0,x.start)).length,end_byte:H.utf8(current.slice(0,x.end)).length,full:x.full,full_pin:H.pin(x.full)}));
 const failures=checks.filter(x=>!x.pass);
 return {schema:"p196-remaining19-fixture38-static-author-comparison-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_NOT_EXECUTED",counts:{checks:checks.length,failed:failures.length,test_cases:38,old_test_cases:37,unchanged_old_test_cases:blockReports.filter(x=>x.unchanged).length,changed_old_test_cases:blockReports.filter(x=>!x.unchanged).length,operations:operations.length,called_controller_names:used.length},source:H.pin(current),baseline:baseline.pin,controller:controller.pin,lexical_scan:lexer,checks,failures,test_API:testsAPI,full_original_current_blocks:blockReports,activity:{fixture_invocations:0,controller_invocations:0,Python_AST_invocations:0,host_probes:0,original_payload_reads:0,native_calls:0}};
}