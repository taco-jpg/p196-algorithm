function root222ReviewPart1() {
 const H=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const F=load("root222_controller_files"),C=load("root222_controller_carrier"),D=load("root222_controller_descriptor"),B=load("root219_controller_files");
 const checks=[];store("root222_root_control_checks",checks);
 function check(name,ok,detail){const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);store("root222_root_control_checks",checks);if(!ok)throw Error(name);}
 function pin(name,body,p){const q=H.fingerprint(body);check(name,["bytes","sha256","git_blob_sha1"].every(k=>q[k]===p[k]),{actual:q,expected:p});}
 pin("Whole current carrier",load("root222_controller_carrier_raw"),D.carrier);
 pin("Whole current readback",load("root222_controller_readback_raw"),D.readback);
 check("Exactly 48 complete candidate bodies",Object.keys(F).length===48&&Object.keys(C.manifest).length===48);
 for(const [p,s] of Object.entries(F))pin("Whole current body: "+p,s,C.manifest[p]);
 const operative={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",inputs:"INPUT_BINDINGS.json",activation_template:"ACTIVATION.TEMPLATE.json",closed_manifest:"CLOSED_ACCEPTED_OBJECT_MANIFEST.json",import_graph:"SOURCE_IMPORT_CLOSURE.json",physical49:"ACCEPTED_OBJECT_IDENTITIES_49.json",standard1471:"STANDARD_LIBRARY_PINS.json",history:"PRESERVED_HISTORY.json"};
 for(const [k,p] of Object.entries(operative))pin("Descriptor operative: "+k,F[p],D.operative[k]);
 const delta=JSON.parse(F["EXACT_CONTROLLER_DELTA.json"]);pin("Complete exact delta",F["EXACT_CONTROLLER_DELTA.json"],D.exact_adapter);
 for(const p of ["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","SOURCE_IMPORT_CLOSURE.json","CLOSED_ACCEPTED_OBJECT_MANIFEST.json","INPUT_BINDINGS.json","PRESERVED_HISTORY.json"])check("Actually admitted219 baseline body: "+p,F["reference/baseline219/"+p]===B[p]);
 pin("Original genuine219 control peer",F["reference/baseline219/INDEPENDENT_CONTROL_REVIEW.json"],D.baseline.genuine_current_control_review);
 check("Original peer body from Root custody",F["reference/baseline219/INDEPENDENT_CONTROL_REVIEW.json"]===load("root219_control_peer_main_raw"));
 pin("Actual219 admission",F["reference/baseline219/ROOT_COMPONENT_ADMISSION.json"],D.baseline.actual_admission);
 check("Actual219 admission publication",D.baseline.actual_admission_commit==="eb689da4f5f9e525e29af7c4086162d6bb401829");
 function spans(raw,ops,inverse,label){let s=raw;for(const o of inverse?[...ops].reverse():ops){const from=inverse?o.after:o.before,to=inverse?o.before:o.after;check(label+" span multiplicity "+o.label,from.length>0&&s.split(from).length-1===o.count);s=s.split(from).join(to);}return s;}
 for(const [key,p]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
   const x=delta[key];check(key+" exactly five adapter groups",x.groups.length===5&&x.group_count===5);
   pin(key+" baseline pin",B[p],x.before);pin(key+" candidate pin",F[p],x.after);
   check(key+" whole forward equality",spans(B[p],x.groups,false,key+" forward")===F[p]);
   check(key+" whole inverse equality",spans(F[p],x.groups,true,key+" inverse")===B[p]);
 }
 check("Runner adaptation limited to reviewed scope and target inventory",JSON.stringify(delta.runner.groups.map(o=>o.label))===JSON.stringify(["sole scope docstring","dedicated packet root","one exact Q13 target and complete queries","dedicated native receipt schema","dedicated pass and grant scope identifiers"]));
 store("root222_root_control_operative",operative);store("root222_root_control_part1_complete",true);
 return{current_pass:checks.length,fail:0,whole_executable_inverses:true};
}
