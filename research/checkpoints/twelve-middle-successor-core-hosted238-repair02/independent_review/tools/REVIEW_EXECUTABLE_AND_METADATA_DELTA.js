
function check238r2Deltas(files,baseline,pins,fingerprint) {
 const checks=[],add=(id,pass,evidence)=>checks.push({id,pass:!!pass,evidence});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const samePin=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob_sha1"].every(k=>a[k]===b[k]);
 const D=JSON.parse(files["EXACT_CONTROLLER_DELTA.json"]),M=JSON.parse(files["EXACT_METADATA_DELTA.json"]);
 function applySpans(text,groups,inverse){
  let result=text;
  for(const g of inverse?[...groups].reverse():groups){
   const from=inverse?g.after:g.before,to=inverse?g.before:g.after;
   if(result.split(from).length-1!==g.count)throw Error("span count "+g.label);
   result=result.split(from).join(to);
  }return result;
 }
 for(const [role,path]of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]){
  const before=baseline[path],after=files[path],groups=D[role+"_groups"];
  add(role+".actual_before_pin",samePin(fingerprint(before),D.actual_baseline[role]),D.actual_baseline[role]);
  add(role+".current_pin",samePin(fingerprint(after),D.current[role]),D.current[role]);
  add(role+".whole_forward",applySpans(before,groups,false)===after,groups.length);
  add(role+".whole_inverse",applySpans(after,groups,true)===before,groups.length);
 }
 add("scope.exact6_8",D.runner_groups.length===6&&D.workflow_groups.length===8,{runner:6,workflow:8});
 add("scope.actual_consumed_activation",samePin(D.actual_baseline.consumed_activation,pins.activation),pins.activation);
 add("scope.actual_prior1125_peer",samePin(D.actual_baseline.genuine_control_peer,pins.peer),pins.peer);
 add("scope.actual_native_head",D.actual_baseline.head==="90501beeab0702a211afa0b629094c1ea2caf885"&&D.actual_baseline.run_id===52591169876,D.actual_baseline.head);
 function applyMetadata(text,g,inverse){
  let result=JSON.parse(text);
  for(const op of inverse?[...g.operations].reverse():g.operations){
   const kind=inverse?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op;
   const from=inverse?op.after:op.before,to=inverse?op.before:op.after;
   if(!op.path.length){if(kind!=="replace"||!eq(result,from))throw Error("root metadata");result=to;continue;}
   let p=result;for(const k of op.path.slice(0,-1))p=p[k];const key=op.path.at(-1);
   if(kind==="add"){if(Object.hasOwn(p,key))throw Error("add existing");if(Array.isArray(p)){if(key!==p.length)throw Error("array append");p.push(to);}else p[key]=to;}
   else {if(!Object.hasOwn(p,key)||!eq(p[key],from))throw Error("metadata preimage");
    if(kind==="remove"){if(Array.isArray(p))p.splice(key,1);else delete p[key];}else p[key]=to;
   }
  }
  for(const row of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){
   let value=result;for(const k of row.path)value=value[k];
   const keys=inverse?row.before:row.after;
   if(!eq(Object.keys(value).sort(),[...keys].sort()))throw Error("metadata order keys");
   const ordered=Object.fromEntries(keys.map(k=>[k,value[k]]));
   if(!row.path.length)result=ordered;else{let p=result;for(const k of row.path.slice(0,-1))p=p[k];p[row.path.at(-1)]=ordered;}
  }
  return JSON.stringify(result,null,g.indent_spaces)+(g.trailing_LF?"\n":"");
 }
 for(const g of M.groups){
  add("metadata."+g.path+".before_pin",samePin(fingerprint(baseline[g.path]),g.before),g.before.git_blob_sha1);
  add("metadata."+g.path+".after_pin",samePin(fingerprint(files[g.path]),g.after),g.after.git_blob_sha1);
  add("metadata."+g.path+".forward",applyMetadata(baseline[g.path],g,false)===files[g.path],g.operations.length);
  add("metadata."+g.path+".inverse",applyMetadata(files[g.path],g,true)===baseline[g.path],g.object_key_orders.length);
 }
 add("metadata.counts",M.group_count===11&&M.operation_count===531&&M.key_order_count===38&&M.groups.reduce((n,g)=>n+g.operations.length,0)===531&&M.groups.reduce((n,g)=>n+g.object_key_orders.length,0)===38,{documents:11,operations:531,orders:38});
 for(const n of M.new_metadata)add("metadata.new."+n.path,samePin(fingerprint(files[n.path]),n.pin),n.pin);
 add("metadata.no_raw_receipt_parse",M.raw_native_receipts_parsed===false,M.raw_native_receipts_parsed);
 return {schema:"p196-238repair02-independent-executable-metadata-delta-review-v1",checks,total:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),old1125_suite_rerun:false,native_execution:0,provider_execution:0};
}
