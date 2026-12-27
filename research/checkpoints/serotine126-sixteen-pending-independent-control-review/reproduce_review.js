function reproduceSixteenReview(local,readImmutable){
 const makeHash=Function("return ("+local("hash_factory.js")+")")(),H=makeHash(local("streaming_digests.js"),local("hash_text.js"));
 const canon=x=>Array.isArray(x)?"["+x.map(canon).join(",")+"]":x&&typeof x==="object"?"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}":JSON.stringify(x),eq=(a,b)=>canon(a)===canon(b);
 const M=JSON.parse(local("REVIEW_CONTEXT_MANIFEST.json"));let text="";
 for(const part of M.parts){const body=local(part.file);if(!eq(H(body),part.pin))throw Error("Context part pin mismatch: "+part.file);text+=body;}
 if(!eq(H(text),M.complete_pin))throw Error("Complete review context mismatch");
 const C=JSON.parse(text),I=JSON.parse(local("INPUT_REFERENCES.json"));C.files={};C.documentary_reads=[];C.inherited_before_reads=[];
 for(const ref of I.files){
  const content=readImmutable(ref);if(typeof content!=="string")throw Error("Expected full UTF-8 text: "+ref.path);
  const actual=H(content),expected={bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob};
  if(!eq(actual,expected))throw Error("Immutable text pin mismatch: "+ref.commit+":"+ref.path);
  if(ref.group==="current_core")C.files[ref.relative_path]=content;
  else if(ref.group==="current_documentary"){const b=C.documentary_bindings.find(x=>x.commit===ref.commit&&x.path===ref.path);if(!b)throw Error("Documentary binding missing");C.documentary_reads.push({...b,content});}
  else if(ref.group==="historical_before_image"){const b=C.inherited_before_bindings.find(x=>x.name===ref.relative_path);if(!b)throw Error("Historical binding missing");C.inherited_before_reads.push({...b,content});}
  else throw Error("Unrecognized input group");
 }
 const inputPrefix="preparation/sixteen_pending/",A=JSON.parse(C.files[inputPrefix+"INPUTS_MANIFEST.json"]);let authorText="";
 for(const p of A.parts){const body=C.files[inputPrefix+p.file];if(!eq(H(body),p.pin))throw Error("Author input part mismatch");authorText+=body;}
 if(!eq(H(authorText),A.complete_input_pin))throw Error("Whole author input mismatch");C.author_inputs=JSON.parse(authorText);
 const core=Function("return ("+local("check_core.js")+")")()(C,H);
 const documentary=Function("return ("+local("check_documentary.js")+")")()(C,H);
 const report=JSON.parse(local("COMBINED_REVIEW.json"));
 const contract=Function("return ("+local("check_report_contract.js")+")")()(report,C,H);
 for(const[name,result]of [["CORE_CHECKS.json",core],["DOCUMENTARY_CHECKS.json",documentary],["REPORT_CONTRACT_CHECKS.json",contract]]){if(!eq(result,JSON.parse(local(name))))throw Error("Saved result mismatch: "+name);if(result.checks_failed!==0)throw Error("Current static review failure: "+name);}
 if(core.checks_passed+documentary.checks_passed!==report.checks_passed)throw Error("Report count mismatch");
 return{schema:"p196-r126-sixteen-returned-text-reproduction-v1",core_checks:core.checks_passed,documentary_checks:documentary.checks_passed,report_contract_checks:contract.checks_passed,checks_failed:0,current_versions:184,historical_before_images:3,immutable_text_versions:I.files.length,full_context_pin:M.complete_pin,exact_saved_results:true,native_execution:false,original_acquisition:false};
}
