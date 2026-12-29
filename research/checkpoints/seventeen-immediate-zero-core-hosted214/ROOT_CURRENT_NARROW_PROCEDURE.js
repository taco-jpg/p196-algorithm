function review214Correction(){
 const h=eval("(()=>{"+load("root198_hash_helpers_code")+";return {fingerprint};})()"),f=load("root214_corrected_carrier").files,old=load("root214_controller_files"),desc=load("root214_corrected_descriptor"),delta=load("root214_exact_pin_correction"),checks=[];
 const ck=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass){store("root214_corrected_root_checks",checks);throw Error(name);}};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const pin=(body,p)=>{const a=h.fingerprint(body);return ["bytes","sha256","git_blob_sha1"].every(k=>a[k]===p[k]);};
 const clone=x=>JSON.parse(JSON.stringify(x));
 function applyOps(input,ops,reverse){const obj=clone(input);for(const op0 of reverse?[...ops].reverse():ops){let op=op0.op,before=op0.before,after=op0.after;if(reverse){[before,after]=[after,before];op=op==="add"?"remove":op==="remove"?"add":op;}
  const path=op0.path.split("/").slice(1).map(p=>p.replace(/~1/g,"/").replace(/~0/g,"~"));let parent=obj;for(const p of path.slice(0,-1))parent=parent[p];const key=path.at(-1);
  if(op==="add"){if(Array.isArray(parent))parent.splice(Number(key),0,clone(after));else{ck("metadata add absent "+op0.path,!Object.prototype.hasOwnProperty.call(parent,key));parent[key]=clone(after);}}
  else{ck("metadata exact old "+op0.path,eq(parent[key],before));if(op==="remove"){if(Array.isArray(parent))parent.splice(Number(key),1);else delete parent[key];}else if(op==="replace")parent[key]=clone(after);else throw Error("Unknown JSON operation");}
 }return obj;}
 function reorder(value,model){if(Array.isArray(model)){if(!Array.isArray(value)||value.length!==model.length)throw Error("Array shape");return value.map((x,i)=>reorder(x,model[i]));}if(model&&typeof model==="object"){if(!eq(Object.keys(value).sort(),Object.keys(model).sort()))throw Error("Key shape");return Object.fromEntries(Object.keys(model).map(k=>[k,reorder(value[k],model[k])]));}return value;}

 for(const p of desc.manifest)ck("current whole body "+p.path,typeof f[p.path]==="string"&&pin(f[p.path],p));
 ck("complete43 body count",Object.keys(f).length===43&&desc.manifest.length===43);
 ck("whole corrected carrier",pin(load("root214_corrected_carrier_raw"),desc.carrier));ck("whole corrected readback",pin(load("root214_corrected_readback_raw"),desc.readback));
 const changed=Object.keys(old).filter(p=>f[p]!==old[p]).sort();ck("only declared metadata and README bodies changed",eq(changed,["AUTHOR_CONTROL_OBSERVATIONS.json","EXACT_CONTROLLER_DELTA.json","INPUT_BINDINGS.json","README.md"]));
 for(const[correction,path]of [[delta.input_correction,"INPUT_BINDINGS.json"],[delta.dependent_delta_correction,"EXACT_CONTROLLER_DELTA.json"]]){
  const b=JSON.parse(old[path]),c=JSON.parse(f[path]);ck("whole preserved before "+path,pin(old[path],correction.before));ck("whole corrected after "+path,pin(f[path],correction.after));
  ck("exact forward correction "+path,JSON.stringify(reorder(applyOps(b,correction.operations,false),c),null,2)+"\n"===f[path]);
  ck("exact inverse correction "+path,JSON.stringify(reorder(applyOps(c,correction.operations,true),b),null,2)+"\n"===old[path]);
 }
 const inp=JSON.parse(f["INPUT_BINDINGS.json"]),pins=desc.manifest;
 for(const[k,p]of Object.entries(inp.pins))ck("current exact input join "+k,pins.some(q=>p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob_sha1===q.git_blob_sha1));
 ck("template whole body and corrected pin",f["ACTIVATION.TEMPLATE.json"]===old["ACTIVATION.TEMPLATE.json"]&&pin(f["ACTIVATION.TEMPLATE.json"],inp.pins.activation_template));
 ck("unchanged runner workflow mathematical source",f["HOSTED_RUNNER.py"]===old["HOSTED_RUNNER.py"]&&f["HOSTED_WORKFLOW.yml.txt"]===old["HOSTED_WORKFLOW.yml.txt"]&&f["source/OneEightLow111SeventeenImmediateZero.lean.txt"]===load("root214_current_source_raw")&&f["source/OneEightLow111SeventeenImmediateZeroAudit.lean.txt"]===old["source/OneEightLow111SeventeenImmediateZeroAudit.lean.txt"]);
 ck("same all47 provider bodies and runtime",f["ACCEPTED_OBJECT_IDENTITIES_49.json"]===old["ACCEPTED_OBJECT_IDENTITIES_49.json"]&&f["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]===old["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]&&f["STANDARD_LIBRARY_PINS.json"]===old["STANDARD_LIBRARY_PINS.json"]);
 ck("same approved helper",f["PUBLIC_EVIDENCE_EXPORT.py"]===old["PUBLIC_EVIDENCE_EXPORT.py"]);
 store("root214_corrected_root_checks",checks);return {currentNarrowChecks:checks.length,allPass:true,unaffectedPriorComparisonsReused:303,oldSuiteReruns:0};
}
