function constructSevenCellProgramsB(input,H){
 const C=input.config,A=input.data,out={},pins={},derivations=[],checks=[];
 const json=x=>JSON.stringify(x,null,2)+"\n";
 function ck(id,pass,actual,expected){checks.push({id,pass:!!pass,actual,expected});if(!pass){const e=new Error(id);e.checks=checks;e.partial={out,pins,derivations};throw e;}}
 function put(path,raw){out[path]=raw;pins[path]={path,...H.pinText(raw)};return pins[path];}
 function builder(path,raw,parent){
  let s=raw;const edits=[];
  function edit(before,after,expected){
   const positions=[];let at=0;
   while((at=s.indexOf(before,at))!==-1){positions.push(at);at+=before.length;}
   ck("B literal exists "+path+" #"+edits.length,before.length>0&&positions.length>0&&(expected===undefined||positions.length===expected),positions.length,expected??"positive");
   edits.push({before,after,count:positions.length,positions});
   s=s.split(before).join(after);
  }
  function finish(){
   let back=s;
   for(const e of [...edits].reverse())for(let i=e.positions.length-1;i>=0;i--){const at=e.positions[i]+i*(e.after.length-e.before.length);ck("B reverse span "+path+" #"+i,back.slice(at,at+e.after.length)===e.after,H.pinText(back.slice(at,at+e.after.length)).sha256,H.pinText(e.after).sha256);back=back.slice(0,at)+e.before+back.slice(at+e.after.length);}
   ck("B exact inverse "+path,back===raw,H.pinText(back),H.pinText(raw));
   const pin=put(path,s);derivations.push({path,parent,original:H.pinText(raw),result:pin,operations:edits.length,substitutions:edits.reduce((n,e)=>n+e.count,0),edits,forward_exact:true,inverse_exact:true});return pin;
  }
  return{edit,finish,get raw(){return s;}};
 }
 const renames=[
 ["P196/FoldedDFAMonitor/NativeEncodingCompleteness/NativeSuccessorNormalization","P196/FoldedDFAMonitor/NativeRefinements/"+C.name],
 ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization",C.module],
 ["Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization",C.namespace],
 ["native_successor_normalization","candidate110_seven_cell"],["native-successor-normalization","candidate110-seven-cell"],
 ["NativeSuccessorNormalization",C.name],["NATIVE_SUCCESSOR_NORMALIZATION","CANDIDATE110_SEVEN_CELL_OBSTRUCTION"]];
 function normal(b){for(const [a,z] of renames)if(b.raw.includes(a))b.edit(a,z);}
 function donor(p){return builder(p,input.donor[p],{commit:C.donor_commit,path:C.donor_prefix+"/"+p});}
 const oldPin=p=>H.pinText(input.donor[p]).sha256,newPin=p=>A.pins[p].sha256;
 let b=donor("compile_source/harness/compile_new_module.py");normal(b);
 b.edit(oldPin("accepted_imports.json"),newPin("accepted_imports.json"),1);
 b.edit(oldPin("compile_source/harness/execution_inputs.json"),newPin("compile_source/harness/execution_inputs.json"),1);
 b.edit("len(rows)!=33","len(rows)!=35",1);b.edit('in rows})!=33','in rows})!=35',1);
 b.finish();
 b=donor("require_actual_dependencies.py");normal(b);
 b.edit("before normalization restoration.","before seven-cell restoration.",1);
 b.edit("== 13859","== 3410",2);b.edit("== 33","== 35",6);b.edit("'protected_paths': 33","'protected_paths': 35",1);
 b.edit("thirty-three protected","thirty-five protected",1);b.edit("== 18","== 20",3);
 b.edit("('source_api_review.json', 'compile_source/independent_source_API_review.json')]", "('source_api_review.json', 'compile_source/independent_source_API_review.json'),\n        ('source_Root_API_review.json', 'reference/current_Root_source_API_review.json'),\n        ('reviewed_input/"+C.name+".lean.txt', 'compile_source/"+C.name+".lean.txt')]",1);
 b.edit("two tools and five evidence files","two tools and seven evidence files",1);
 const anchor="    need(verification['schema'] == original['report_schema'] == 1 and";
 const rootBlock=[
 "    root_contract = contracts['Root_source_api']",
 "    root_review = json.loads(read(package, root_contract['actual_review']))",
 "    need(root_contract['accepted_commit'] == plan['Root_source_API_commit'] and",
 "         root_contract['actual_review'] == binding['Root_source_api_review'] ==",
 "         {'path': 'reference/current_Root_source_API_review.json',",
 "          'sha256': plan['Root_source_api_review_sha256'],",
 "          'bytes': (package / 'reference/current_Root_source_API_review.json').stat().st_size},",
 "         'Exact current Root source/API descriptor')",
 "    for key, expected in root_contract['required_fields'].items():",
 "        need(key in root_review and type(root_review[key]) is type(expected) and",
 "             root_review[key] == expected, 'Root source/API selector: ' + key)",
 "    need(root_review['source_commit'] == plan['compile_preparation_commit'] and",
 "         root_review['source']['sha256'] == plan['source_sha256'] and",
 "         root_review['independent_review']['commit'] == plan['source_api_review_commit'] and",
 "         root_review['independent_review']['record']['sha256'] == plan['source_api_review_sha256'] and",
 "         root_review['actual_object'] is None and root_review['source_compiler_calls'] == 0 and",
 "         root_review['full_kernel_acceptance'] is False,",
 "         'Genuine current source/API adoption without a preexisting target object')",
 ""].join("\n");
 b.edit(anchor,rootBlock+anchor,1);b.finish();
 b=donor("restore_inputs.py");normal(b);
 b.edit(oldPin("requirements.json"),newPin("requirements.json"),2);
 b.edit(oldPin("checkout_payload_index.json"),newPin("checkout_payload_index.json"),1);
 b.edit("CHECKOUT_INDEX_BYTES = 4138","CHECKOUT_INDEX_BYTES = "+A.pins["checkout_payload_index.json"].bytes,1);
 b.edit("ae30424f90cb2286ed792acecadf5c568f04558e",A.counts.checkout_tree,1);
 b.edit("== 18","== 20",2);b.edit("== 1235154","== "+A.counts.checkout_bytes,1);
 b.edit("int('33')","int('35')",3);b.finish();
 b=donor("workflow.yml.draft");normal(b);
 b.edit(C.project+"/source_preparation",C.source_prefix,2);
 b.edit("            /workspace/scratch/41adaf5a294f/candidate110_seven_cell/first_compile/source_api_review.json\n","            /workspace/scratch/41adaf5a294f/candidate110_seven_cell/first_compile/source_api_review.json\n            /workspace/scratch/41adaf5a294f/candidate110_seven_cell/first_compile/source_Root_API_review.json\n            /workspace/scratch/41adaf5a294f/candidate110_seven_cell/first_compile/reviewed_input\n",1);
 b.finish();
 for(const [path,key]of [["print_retained_diagnostics.py","producer"],["decoder/decode_owned_original.js","decoder"]]){
  b=builder(path,input.parent[key],{commit:C.parent_decoder_commit,kind:"Accepted Lookup compile "+key});
  b.edit("native_lookup_clause_capture","candidate110_seven_cell");
  b.edit("native-lookup-clause-capture","candidate110-seven-cell");
  b.edit("NativeLookupClauseCapture",C.name);
  b.finish();
 }
 const pd=out["decoder/decode_owned_original.js"],pp=out["print_retained_diagnostics.py"];
 const roles=Array.from(pd.matchAll(/\['([^']+)',([A-Z]+)\+'([^']+)'\]/g)).map(m=>({role:m[1],root:m[2],suffix:m[3]}));
 const producerRoles=Array.from(pp.matchAll(/\('([^']+)', (package|STATE|D|STAGING|ATTEMPT) \/ '([^']+)', (workspace|ROOT|STAGING)\)/g)).map(m=>({role:m[1],root:m[2]==="package"?"PACKAGE":m[2],suffix:"/"+m[3],owned_root:m[4]}));
 ck("B exact 23 producer and decoder roles",roles.length===23&&producerRoles.length===23,{decoder:roles.length,producer:producerRoles.length},23);
 for(let i=0;i<roles.length;i++)ck("B ordered role "+i,roles[i].role===producerRoles[i].role&&roles[i].root===producerRoles[i].root&&roles[i].suffix===producerRoles[i].suffix,roles[i],producerRoles[i]);
 ck("B decoder whole input cap unchanged",pd.includes("const MAX_ORIGINAL_LOG_UTF8_BYTES=67108864;")&&pd.indexOf("Full original UTF8 log exceeds")<pd.indexOf("log.split"),true,true);
 const roots={ROOT:"/workspace/scratch/41adaf5a294f",D:"/workspace/scratch/41adaf5a294f/"+C.runtime,STATE:"/workspace/scratch/41adaf5a294f/"+C.runtime+"/hosted_first_compile",STAGING:"/tmp/p196_candidate110_seven_cell_first_compile_staging/"+C.name+"/attempt_0001",ATTEMPT:"/workspace/scratch/41adaf5a294f/"+C.runtime+"/compile_history/"+C.name+"/attempt_0001",PACKAGE:"/home/runner/work/p196-algorithm/p196-algorithm/"+C.prefix};
 const canonicalRoles=roles.map((r,i)=>({...r,path:roots[r.root]+r.suffix,producer_expression:producerRoles[i]}));
 return {out,pins,derivations,checks,roots,roles:canonicalRoles,producer:pins["print_retained_diagnostics.py"],decoder:pins["decoder/decode_owned_original.js"]};
}
