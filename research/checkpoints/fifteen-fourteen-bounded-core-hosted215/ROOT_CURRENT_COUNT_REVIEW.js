function review215CountCorrection(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()");
 const old=load("root215_controller_files"),f=load("root215_corrected_carrier").files,desc=load("root215_corrected_descriptor"),rb=load("root215_corrected_readback"),d=load("root215_corrected_delta"),checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});store("root215_corrected_root_checks",checks);if(!pass)throw Error(name);};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b)),clone=x=>JSON.parse(JSON.stringify(x));
 const pin=(b,p)=>{const a=h.fingerprint(b);return["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 ck("full corrected carrier",pin(load("root215_corrected_carrier_raw"),desc.carrier));ck("full corrected readback",pin(load("root215_corrected_readback_raw"),desc.readback));
 const rows=Array.isArray(rb.member_bindings)?rb.member_bindings:Object.entries(rb.member_bindings).map(([path,p])=>({path,...p}));
 ck("complete24 correction bodies",Object.keys(f).length===24&&rows.length===24);for(const row of rows)ck("corrected body "+row.path,pin(f[row.path],row));
 ck("actual failed runner exact",f["history/FAILED_HOSTED_RUNNER.py"]===old["HOSTED_RUNNER.py"]);
 ck("actual failed workflow exact",f["history/FAILED_HOSTED_WORKFLOW.yml.txt"]===old["HOSTED_WORKFLOW.yml.txt"]);
 ck("old actual activation exact",eq(JSON.parse(f["history/ACTUAL_215_ACTIVATION.json"]),load("root215_native_activation")));
 ck("old Root missed coverage preserved",eq(JSON.parse(f["history/ACTUAL_215_ROOT_CURRENT_CONTROL_REVIEW.json"]),load("root215_current_control_review")));
 for(const[n,b,c]of [["runner","history/FAILED_HOSTED_RUNNER.py","HOSTED_RUNNER.py"],["workflow","history/FAILED_HOSTED_WORKFLOW.yml.txt","HOSTED_WORKFLOW.yml.txt"]]){
  let s=f[b];ck(n+" original pin",pin(s,d[n].before));ck(n+" corrected pin",pin(f[c],d[n].after));
  for(const op of d[n].operations){ck(n+" exact changed occurrences",s.split(op.before).length-1===op.count);s=s.split(op.before).join(op.after);}ck(n+" complete forward",s===f[c]);
  for(const op of [...d[n].operations].reverse()){ck(n+" inverse occurrences",s.split(op.after).length-1===op.count);s=s.split(op.after).join(op.before);}ck(n+" full inverse",s===f[b]);
 }
 function apply(value,ops,reverse){const x=clone(value);for(const op0 of reverse?[...ops].reverse():ops){let kind=op0.kind,before=op0.before,after=op0.after;if(reverse){[before,after]=[after,before];kind=kind==="add"?"remove":kind==="remove"?"add":kind;}let p=x;for(const k of op0.path.slice(0,-1))p=p[k];const k=op0.path.at(-1);if(kind==="add"){ck("metadata absent "+op0.path.join("/"),!Object.hasOwn(p,k));p[k]=clone(after);}else{ck("metadata exact "+op0.path.join("/"),eq(p[k],before));if(kind==="remove")delete p[k];else p[k]=clone(after);}}return x;}
 function reorder(x,m){if(Array.isArray(m))return x.map((v,i)=>reorder(v,m[i]));if(m&&typeof m==="object"){if(!eq(Object.keys(x).sort(),Object.keys(m).sort()))throw Error("Metadata key shape");return Object.fromEntries(Object.keys(m).map(k=>[k,reorder(x[k],m[k])]));}return x;}
 for(const[name,path,prior]of [["activation_template","ACTIVATION.TEMPLATE.json","history/ORIGINAL_ACTIVATION.TEMPLATE.json"],["input_bindings","INPUT_BINDINGS.json","history/ORIGINAL_INPUT_BINDINGS.json"]]){
  ck("exact prior "+name,f[prior]===old[path]);const a=JSON.parse(f[prior]),b=JSON.parse(f[path]),meta=d[name];ck(name+" before pin",pin(f[prior],load("root215_controller_descriptor").pins[name]));ck(name+" after pin",pin(f[path],desc.current_pins[path]));ck(name+" complete metadata forward",JSON.stringify(reorder(apply(a,meta.operations,false),b),null,2)+"\n"===f[path]);ck(name+" complete metadata inverse",JSON.stringify(reorder(apply(b,meta.operations,true),a),null,2)+"\n"===f[prior]);
 }
 for(const name of ["CLOSED_ACCEPTED_OBJECT_MANIFEST.json","ORIGINAL_ACCEPTED_OBJECT_IDENTITIES.json","MINIMAL_PROVIDER_CLOSURE.json","QUERY_EXPECTATIONS.json","source/OneEightLow111FifteenFourteenBoundedReturn.lean.txt","source/OneEightLow111FifteenFourteenBoundedReturnAudit.lean.txt"])ck("unchanged complete current "+name,f[name]===old[name]);
 const merged={...old,...f},runner=f["HOSTED_RUNNER.py"],selected=JSON.parse(runner.match(/\nSELECTED_PROVIDERS = ([\s\S]*?)\nTARGETS =/)[1]),manifest=JSON.parse(f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]),identity=JSON.parse(f["ORIGINAL_ACCEPTED_OBJECT_IDENTITIES.json"]),template=JSON.parse(f["ACTIVATION.TEMPLATE.json"]),inputs=JSON.parse(f["INPUT_BINDINGS.json"]);
 ck("literal selected cardinality44",selected.length===44&&new Set(selected).size===44);
 ck("literal manifest cardinality44",manifest.objects.length===44&&new Set(manifest.objects.map(x=>x.module)).size===44);
 ck("original recorded cardinality48",identity.objects.length===48);
 const countGuards=[
 'require(len(recorded) == 48 and len({row["module"] for row in recorded}) == 48,',
 'require(len(SELECTED_PROVIDERS) == 44 and len(set(SELECTED_PROVIDERS)) == 44 and',
 'require(len(carriers) == 44 and len({row["module"] for row in carriers}) == 44 and',
 'require(len(self.provider_paths) == 44, "Selected accepted providers did not all restore")',
 'len(self.report["restored_accepted_objects"]) == 44)',
 '"mode": "EXACT_ACCEPTED_OBJECT_BYTES_ONLY", "accepted_modules": 44'
 ];
 for(const guard of countGuards)ck("explicit cardinality join "+guard,runner.split(guard).length-1===1);
 ck("no stale literal47 restoration or admission",!/len\((?:self\.provider_paths|self\.report\["restored_accepted_objects"\]|SELECTED_PROVIDERS|carriers)\)\s*==\s*47/.test(runner));
 for(const[name,p]of Object.entries(inputs.pins))ck("all current input pin "+name,Object.values(merged).some(body=>pin(body,p)));
 ck("disabled new authority",template.enabled===false&&template.task===null&&template.current_control_review_pin===null&&template.activation_id===null);
 ck("historical failed cost explicitly pending",template.current_count_repair.failed215_actual_charge===null&&template.current_count_repair.current_independent_review===null);
 ck("actual failure now recovered separately",load("root215_failed_receipt").current_runner_charge_seconds==="29.791244346"&&load("root215_failure_charge_counted_once")===true);
 store("root215_corrected_merged_files",merged);store("root215_corrected_activation_template",template);
 return{checks:checks.length,all_pass:true,executable_changes:1,source_changes:0,required_provider_count:44};
}
