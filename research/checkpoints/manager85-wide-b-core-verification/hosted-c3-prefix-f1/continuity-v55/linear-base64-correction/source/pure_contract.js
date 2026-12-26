function hostedDataPure(H) {
 "use strict";
 const need=(v,m)=>{if(!v)throw Error(m);};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const canonical=x=>JSON.stringify(sort(x),null,2)+"\n";
 const equal=(a,b)=>canonical(a)===canonical(b);
 function exact(raw,p,max){
  need(typeof raw==="string"&&p&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=max,"Bounded exact UTF8 pin");
  need(H.utf8(raw).length===p.bytes&&H.sha256(raw)===p.sha256,"Complete byte length/SHA256");
  if(p.git_blob)need(/^[0-9a-f]{40}$/.test(p.git_blob)&&H.gitBlob(raw)===p.git_blob,"Git object identity");
  return raw;
 }
 function unique(list){
  const out=new Map();
  for(const x of list){
   need(x&&/^[0-9a-f]{40}$/.test(x.git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0,"Finite blob descriptor");
   const old=out.get(x.git_blob);
   if(old)need(old.bytes===x.bytes&&old.sha256===x.sha256,"Alias must have identical complete bytes");
   else out.set(x.git_blob,{git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  }
  return [...out.values()];
 }
 function framePlan(m,inv,c){
  need(equal(m.original,c.original)&&Array.isArray(inv.files)&&inv.files.length===148,"Exact original frame set");
  need(inv.status==="COMPLETE_SELECTED_ORIGINAL_EVIDENCE_NO_ACCEPTANCE"&&Array.isArray(m.published_originals_and_records),"Actual completed export inventory");
  const labels=new Set(),paths=new Set();
  const plan=inv.files.map(x=>{
   need(x.original_complete===true&&typeof x.label==="string"&&!labels.has(x.label)&&typeof x.path==="string"&&!paths.has(x.path),"Unique complete frame label/path");
   labels.add(x.label);paths.add(x.path);
   const hit=m.published_originals_and_records.filter(y=>y.label===x.label&&y.bytes===x.bytes&&y.sha256===x.sha256&&y.origin==="ORIGINAL_COMPLETE_NUMBERED_EXPORT_BYTES"&&y.immutable_blob_created_and_complete_readback_verified===true);
   need(hit.length===1,"Exactly one published original frame identity");
   return {label:x.label,path:x.path,bytes:x.bytes,sha256:x.sha256,git_blob:hit[0].git_blob};
  });
  need(equal(plan,c.frame_plan),"Pinned original frame order and complete plan");
  const exportHit=m.published_originals_and_records.filter(x=>x.label==="EXPORT/export-inventory.json");
  need(exportHit.length===1&&exportHit[0].bytes===c.inputs.export_inventory.bytes&&exportHit[0].sha256===c.inputs.export_inventory.sha256&&exportHit[0].git_blob===c.inputs.export_inventory.git_blob,"Exact appended original export inventory");
  unique(plan);
  return plan;
 }
 function inputPlan(c){
  need(c.status==="INACTIVE_SOURCE_ONLY_EXACT_ORIGINAL_AUDITOR_RECOVERY"&&c.preparation_member_count===90&&c.expected_frames.frame_count===149,"Fixed DATA scope");
  need(c.repository==="taco-jpg/p196-algorithm"&&c.branch==="research/manager85-isolated-data-recovery","Exact repository/branch");
  need(c.actual_binding.run_id===51908732385&&c.actual_binding.run_attempt===1&&c.actual_binding.job_id===160488810628&&c.actual_binding.source_commit==="14b9fab3f09af5e9e2123146ac68845891fe9a0b"&&c.actual_binding.start_event===9012&&c.actual_binding.terminal_release_event===9037,"Exact completed original run and service events");
  need(c.future_data_activation.commit===null&&c.future_data_activation.run_id===null&&c.future_data_activation.job_id===null&&c.future_data_activation.workflow_enabled===false,"No invented DATA activation");
  need(c.preparation_parts.length===4&&c.preparation_parts.every((p,i)=>p.index===i),"Ordered four-part preparation");
  need(c.expected_frames.bytes===36130877&&c.preparation_bound.bytes===9807369,"Exact full original input lengths");
  const out=unique([...Object.values(c.inputs),...c.preparation_parts,...c.frame_plan]);
  need(out.length<=c.limits.input_unique_blobs&&out.every(x=>x.bytes<=c.limits.source_blob_bytes),"Finite source count and per-blob bound");
  need(out.reduce((n,x)=>n+x.bytes,0)<=c.limits.input_decoded_bytes,"Finite complete input bytes");
  return out;
 }
 function preparation(parts,a,b,c){
  need(Array.isArray(parts)&&parts.length===4,"Exact preparation parts");
  let raw=parts.map((s,i)=>exact(s,c.preparation_parts[i],c.limits.source_blob_bytes)).join("");
  exact(raw,c.preparation_before,20*1024*1024);
  const p=JSON.parse(raw);
  need(Array.isArray(p.files)&&p.files.length===90&&new Set(p.files.map(x=>x.path)).size===90,"Exact preparation inventory");
  for(const f of p.files){need(f.encoding==="utf-8","Preparation encoding");exact(f.body,f,20*1024*1024);}
  const at=p.files.findIndex(x=>x.path===a.changed_path);
  need(at>=0&&a.changed_path==="audit/audit_recorded_evidence.js"&&a.groups.length===1&&a.groups[0].occurrences===1,"Only reviewed log-routing source member");
  const old=p.files[at];exact(old.body,a.before_source,65536);exact(a.after_source.body,a.after_source,65536);
  const g=a.groups[0];
  need(old.body.split(g.before).length===2&&old.body.replace(g.before,g.after)===a.after_source.body&&a.after_source.body.split(g.after).length===2&&a.after_source.body.replace(g.after,g.before)===old.body,"Whole exact one-block inverse");
  p.files[at]={...old,body:a.after_source.body,bytes:a.after_source.bytes,sha256:a.after_source.sha256};
  raw=canonical(p);exact(raw,c.preparation_corrected,20*1024*1024);
  const bm=b.single_changed_member;
  const bi=p.files.findIndex(x=>x.path==="fixed/expected-run-binding.json");
  need(bi>=0&&equal(p.files[bi],bm.before)&&bm.before.body==="null\n"&&bm.after.path==="fixed/expected-run-binding.json"&&bm.after.encoding==="utf-8","Exact original null binding member");
  exact(bm.after.body,bm.after,4096);
  need(equal(JSON.parse(bm.after.body),c.actual_binding)&&equal(b.actual_binding,c.actual_binding),"Only genuine fixed original run binding");
  p.files[bi]=bm.after;
  raw=canonical(p);exact(raw,c.preparation_bound,20*1024*1024);
  const entry=p.files.filter(x=>x.path===c.entry.path);
  need(entry.length===1&&entry[0].bytes===c.entry.bytes&&entry[0].sha256===c.entry.sha256,"Unchanged full auditor entry");
  p.files[bi]=bm.before;p.files[at]=old;
  need(canonical(p)===parts.join(""),"Whole two-member reconstruction inverse");
  return raw;
 }
 function frames(plan,bodies,inventoryRaw,c){
  need(Array.isArray(plan)&&equal(plan,c.frame_plan),"Exact frame plan");
  const result=plan.map(x=>{
   const raw=bodies.get(x.git_blob);
   exact(raw,x,c.limits.source_blob_bytes);
   return {label:x.label,utf8:raw,bytes:x.bytes,sha256:x.sha256};
  });
  exact(inventoryRaw,c.inputs.export_inventory,c.limits.source_blob_bytes);
  result.push({label:"EXPORT/export-inventory.json",utf8:inventoryRaw,bytes:c.inputs.export_inventory.bytes,sha256:c.inputs.export_inventory.sha256});
  const raw=canonical(result);
  need(result.length===149,"Exact 149 original frames");
  exact(raw,c.expected_frames,192*1024*1024);
  return raw;
 }
 function metadata(raw,c){
  exact(raw,c.inputs.actual_metadata,4*1024*1024);
  const a=JSON.parse(raw);
  need(equal(a.actual_binding,c.actual_binding)&&equal(a.frame_input,c.expected_frames)&&Array.isArray(a.frames)&&a.frames.length===0,"Exact separate actual metadata");
  return raw;
 }
 function gitEnvelope(obj,p,decode,encode){
  need(obj&&obj.sha===p.git_blob&&obj.size===p.bytes&&obj.encoding==="base64"&&typeof obj.content==="string","Exact Git blob JSON envelope");
  const encoded=obj.content.replace(/\n/g,"");
  need(encoded.length%4===0&&encoded.length===4*Math.ceil(p.bytes/3),"Strict complete base64");
  const dataEnd=encoded.endsWith("==")?encoded.length-2:encoded.endsWith("=")?encoded.length-1:encoded.length;
  for(let i=0;i<dataEnd;i++){
   const k=encoded.charCodeAt(i);
   need((k>=65&&k<=90)||(k>=97&&k<=122)||(k>=48&&k<=57)||k===43||k===47,"Strict complete base64");
  }
  const bytes=decode(encoded);
  need(bytes.length===p.bytes&&encode(bytes)===encoded&&H.sha256(bytes)===p.sha256,"Decoded original Git blob bytes");
  return bytes;
 }
 function childEnvironment(nodePath,homePath){
  need(typeof nodePath==="string"&&nodePath.startsWith("/")&&typeof homePath==="string"&&homePath.startsWith("/"),"Explicit child paths");
  return {PATH:nodePath.slice(0,nodePath.lastIndexOf("/"))+":/usr/bin:/bin",HOME:homePath,LANG:"C.UTF-8",LC_ALL:"C.UTF-8",TZ:"UTC"};
 }
 function assessExit(code,signal,reason,resultPresent){
  if(reason||signal||code!==0||!resultPresent)return {status:"DATA_EXECUTION_FAILED_OR_INTERRUPTED_NO_RESULT",semantic_result_available:false,acceptance_claimed_by_wrapper:false};
  return {status:"EXACT_DATA_AUDITOR_RETURNED_RESULT",semantic_result_available:true,acceptance_claimed_by_wrapper:false};
 }
 function validateRelative(path){
  need(typeof path==="string"&&/^[A-Za-z0-9][A-Za-z0-9._/-]*$/.test(path)&&!path.split("/").some(x=>x===".."||x==="."||x==="")&&!path.startsWith("/"),"Safe fixed local path");
  return path;
 }
 return {need,canonical,equal,exact,unique,framePlan,inputPlan,preparation,frames,metadata,gitEnvelope,childEnvironment,assessExit,validateRelative};
}
