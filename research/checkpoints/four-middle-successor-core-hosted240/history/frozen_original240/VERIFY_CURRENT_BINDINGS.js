function verify240Bindings(B,F,rows,peerFiles,H){
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),clone=x=>JSON.parse(JSON.stringify(x)),fpCache=new Map(),fp=s=>{if(!fpCache.has(s))fpCache.set(s,H.fingerprint(s));return fpCache.get(s);};
 const check=(id,pass,details={})=>records.push({id,pass:!!pass,...details}),input=JSON.parse(F["INPUT_BINDINGS.json"]),delta=JSON.parse(F["EXACT_METADATA_DELTA.json"]),base=JSON.parse(B.base_index),rowMap=new Map(rows.map(x=>[x.path,x]));
 const read=(root,path)=>path.reduce((x,k)=>x[k],root);
 const set=(root,path,value,op)=>{
  if(!path.length)return value;
  const p=read(root,path.slice(0,-1)),k=path[path.length-1];
  if(op==="remove"){if(Array.isArray(p))p.splice(k,1);else delete p[k];}
  else if(op==="add"&&Array.isArray(p))p.splice(k,0,clone(value));
  else p[k]=clone(value);return root;
 };
 const apply=(raw,g,reverse)=>{
  let x=JSON.parse(raw);
  for(const o of (reverse?[...g.operations].reverse():g.operations)){
   const op=reverse?({add:"remove",remove:"add",replace:"replace"}[o.op]):o.op;
   const expected=reverse?o.after:o.before,value=reverse?o.before:o.after;
   if(op!=="add"&&!eq(read(x,o.path),expected))throw Error("Metadata precondition "+g.path+" "+JSON.stringify(o.path));
   x=set(x,o.path,value,op);
  }
  for(const order of [...g.object_key_orders].sort((a,b)=>b.path.length-a.path.length)){
   const keys=reverse?order.before:order.after,obj=read(x,order.path);
   if(!eq([...Object.keys(obj)].sort(),[...keys].sort()))throw Error("Metadata key-set "+g.path);
   x=set(x,order.path,Object.fromEntries(keys.map(k=>[k,obj[k]])),"replace");
  }
  return JSON.stringify(x,null,2)+"\n";
 };
 check("metadata/ten_documents",delta.groups.length===10&&delta.group_count===10);
 check("metadata/567_operations",delta.operation_count===567&&delta.groups.reduce((n,g)=>n+g.operations.length,0)===567);
 check("metadata/18_key_orders",delta.key_order_count===18&&delta.groups.reduce((n,g)=>n+g.object_key_orders.length,0)===18);
 const baselineByPath={"CURRENT_SOURCE_AUTHORITY.json":B.old_source_authority,"BASELINE_ACTUAL_CONTROL_BINDINGS.json":B.old_baseline,"CURRENT_PREPARATION_ACCOUNTING.json":B.old_accounting,"SOURCE_IMPORT_CLOSURE.json":B.graph,"CLOSED_ACCEPTED_OBJECT_MANIFEST.json":B.manifest,"QUERY_INVENTORY.json":B.query,"PREPARATION_SCOPE.json":B.old_scope,"CURRENT_CONTROL_REVIEW.REQUIRED.json":B.old_review_req,"ACTIVATION.TEMPLATE.json":B.template,"INPUT_BINDINGS.json":B.inputs};
 for(const g of delta.groups){
  const old=baselineByPath[g.path],current=F[g.path];
  check("metadata/"+g.path+"/before_pin",eq(fp(old),g.before));
  check("metadata/"+g.path+"/after_pin",eq(fp(current),g.after));
  check("metadata/"+g.path+"/whole_forward",apply(old,g,false)===current);
  check("metadata/"+g.path+"/whole_inverse",apply(current,g,true)===old);
  const history=rowMap.get(g.baseline_path);
  check("metadata/"+g.path+"/history_origin",!!history&&history.git_blob_sha1===g.before.git_blob_sha1&&history.bytes===g.before.bytes&&history.sha256===g.before.sha256);
 }
 for(const [key,pin]of Object.entries(input.pins)){
  const path=input.pin_paths[key],row=rowMap.get(path);
  check("input_pin/"+key,!!row&&row.bytes===pin.bytes&&row.sha256===pin.sha256&&row.git_blob_sha1===pin.git_blob_sha1,{path});
 }
 check("inputs/no_orphan_pin_paths",Object.keys(input.pin_paths).every(k=>Object.prototype.hasOwnProperty.call(input.pins,k)));
 check("index/no_duplicate_paths",rowMap.size===rows.length);
 check("index/all362_baseline_identities_retained",base.members.length===362&&base.members.every(old=>rows.some(row=>row.retained_original_path===old.path&&row.bytes===old.bytes&&row.sha256===old.sha256&&row.git_blob_sha1===old.git_blob_sha1)));
 check("index/baseline_source_only_in_history",rows.some(x=>x.path==="history/original238/source/OneEightLow111TwelveMiddleSuccessor.lean.txt")&&!rowMap.has("source/OneEightLow111TwelveMiddleSuccessor.lean.txt"));
 check("index/standalone_or_exact_carrier_origins",rows.every(r=>r.origin&&((r.origin.kind==="standalone_git_blob"&&r.origin.blob_sha===r.git_blob_sha1)||(r.origin.kind==="standalone_blob"&&r.origin.blob===r.git_blob_sha1)||(r.origin.kind==="carrier_member"&&/^[0-9a-f]{40}$/.test(r.origin.carrier??r.origin.carrier_blob??"")&&typeof(r.origin.member??r.origin.path)==="string"))));
 const carrier=JSON.parse(B.peer_carrier),index=JSON.parse(B.peer_index);
 check("source_peer/complete26_body_carrier",eq(carrier.files,peerFiles)&&Object.keys(peerFiles).length===26&&index.member_count===26);
 for(const row of index.members){
  const raw=peerFiles[row.path],p=typeof raw==="string"?fp(raw):null;
  check("source_peer/body/"+row.path,!!p&&eq(p,row.pin)&&rowMap.get("reference/source240_peer_packet/"+row.path)?.git_blob_sha1===p.git_blob_sha1);
 }
 const sourceIndex=JSON.parse(B.source_index);
 check("source_packet/all16_candidate_bodies",sourceIndex.member_count===16&&sourceIndex.members.every(r=>{const raw=peerFiles["candidate/"+r.path];if(typeof raw!=="string")return false;const p=fp(raw);return p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob_sha1===r.git_blob_sha1;}));
 check("source_authority/complete_root_peer_literal",peerFiles["INDEPENDENT_SOURCE_REVIEW.json"]===B.peer);
 check("source_source_report/exact_alias",peerFiles["candidate/AUTHOR_SOURCE_REPORT.json"]===B.source_report);
 const expected={"source":"340168fc9c8aadef9aaf96da9d0f8557f80c02dc","audit":"fc750bfe4e75a970124aa9688e42231a51908825","peer":"223b4ca84ff0630f10cc5031952c532fe0f76d2e","source_index":"f110b1f6856c687b0ebbca7f213be49b6712ca07","current_cp":"d64fe4113b5e912dcee78e4975d05d124fb578f5","accounting":"9433aeea37c951ca87328bde3a9ccd8c3aef82cf"};
 for(const[k,v]of Object.entries(expected))check("whole_authority/"+k,fp(B[k]).git_blob_sha1===v);
 const rawBuilderNames=["BUILD_EXECUTABLES.js","BUILD_CORE_METADATA.js","BUILD_BINDINGS.js","BUILD_METADATA_DELTA.js","BUILD_ORIGIN_INDEX.js"];
 for(const name of rawBuilderNames)check("builder/no_native_or_fetch_execution/"+name,!F[name].includes("tools.exec_command")&&!F[name].includes("subprocess.run(")&&!F[name].includes("os.execv("));
 return{schema:"p196-sole240-author-current-binding-comparisons-v1",records,total:records.length,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass),native:0,old_suites:0,raw_native_receipts_parsed:false};
}
