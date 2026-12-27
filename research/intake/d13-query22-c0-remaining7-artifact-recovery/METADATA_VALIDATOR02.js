function checkRecoveryMetadata(x,H) {
 const canon=v=>Array.isArray(v)?v.map(canon):(v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v);
 const checks=[], eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const c=(id,pass)=>{checks.push({id,pass:!!pass});if(!pass)throw Error(id);};
 const candidate="95a729cae51aea5eccb069e8c06ce0a1172ce47d";
 const selected=x.inputs.selected_objects, names=selected.map(t=>t.module);
 const rows=new Map(x.tree_rows.map(r=>[r.path,r]));
 function read(path){c("not carrier metadata "+path,!/\.(b64|gz|zip|olean)$/.test(path));const raw=x.metadata[path];c("saved metadata "+path,typeof raw==="string");const p=H.pinText(raw),r=rows.get(path);c("tree/raw equality "+path,!!r&&r.blob===p.blob&&r.bytes===p.bytes);return raw;}
 const j=p=>JSON.parse(read(p));
 c("bound run",x.run.id===52071711612&&x.run.head_sha===candidate&&x.run.head_branch==="research/d13-query22-c0-remaining7-artifact-recovery-ci"&&x.run.event==="push"&&x.run.run_attempt===1);
 c("workflow",x.run.path===".github/workflows/research-d13-query22-c0-remaining7-artifact-recovery-ci.yml");
 c("terminal job",x.job.id===161007830178&&x.job.run_id===x.run.id&&x.run.status==="completed"&&x.job.status==="completed");
 c("receipt lineage",x.receipt.parents.length===1&&x.receipt.parents[0].sha===candidate);
 c("Root admission",x.admission.candidate===candidate&&x.admission.tree==="5961a4fdaf960d826d26a075c6dca5b871dcbdaa");
 c("native-only validation",x.native.status==="PASS_NATIVE_METADATA_ONLY_PUBLICATION_FAILED_BYTES_UNACQUIRED"&&x.native.accepted_context===null&&x.native.accepted_additions.length===0);
 c("five native successes",selected.length===5&&eq(x.master.completed_targets,names)&&x.master.status==="failed"&&x.master.source_commit===x.inputs.original_candidate);
 const s=j("RECOVERY_STATE.json"),intent=j("RECOVERY_INTENT.json"),a=j("ARCHIVE_VERIFIED.json"),d=j("DOWNLOAD_ENTERED.json"),m=j("recovered-objects/manifest.json"),z=j("ZIP_INDEX.json"),fl=j("REPORT_FILES.json");
 c("complete transport",s.status==="FIVE_ORIGINAL_OBJECTS_VERIFIED_TRANSPORT_ONLY"&&s.phase==="COMPLETE");
 for(const [name,v]of [["state",s],["intent",intent]]){
  c(name+" identity",v.recovery_source_commit===candidate&&v.recovery_run_id===x.run.id&&v.recovery_attempt===1&&v.original_run_id===52066065200&&v.original_job_id===160989835773&&v.original_receipt===x.inputs.original_receipt);
  c(name+" inputs",eq(v.original_master,x.inputs.master)&&eq(v.original_caller,x.inputs.caller)&&v.plan_sha256===x.plan_pin.sha256&&v.artifact_id===17958274560&&v.artifact_sha256===x.plan.artifact.sha256);
  for(const key of ["inherited_member_bodies_opened","compiler_calls","checker_calls","audit_calls","restoration_calls","carrier_roundtrip_decode_invocations"])c(name+" zero "+key,v[key]===0);
  c(name+" context null",v.accepted_context===null);
 }
 c("intent unconsumed",intent.archive_download_invocations===0&&Object.keys(intent.member_open_invocations).length===0&&Object.keys(intent.recovered).length===0);
 c("one archive",s.archive_download_invocations===1&&d.invocations===1&&d.artifact_id===17958274560&&d.sha256===x.plan.artifact.sha256&&d.bytes===142640526&&d.plan_sha256===x.plan_pin.sha256);
 c("archive digest",a.bytes===142640526&&a.sha256===x.plan.artifact.sha256&&eq(a,s.archive_verified));
 c("member prefix",eq(Object.keys(s.recovered).sort(),[...names].sort())&&eq(Object.keys(s.member_open_invocations).sort(),[...names].sort())&&names.every(n=>s.member_open_invocations[n]===1));
 c("manifest identity",m.schema==="p196.original-zip-byte-recovery.v1"&&m.status===s.status&&m.recovery_source_commit===candidate&&m.recovery_run_id===x.run.id&&eq(m.original_master,x.inputs.master)&&eq(m.original_caller,x.inputs.caller)&&eq(m.artifact,x.plan.artifact)&&eq(m.recovered,s.recovered));
 c("manifest qualification",m.compiler_or_replay_invoked===false&&m.new_mathematical_credit===false&&m.original_hosted_publication_synthesized===false&&m.carrier_roundtrip_decode_invocations===0&&m.accepted_context===null);
 const zm=new Map();
 c("directory size",z.status==="CENTRAL_DIRECTORY_ONLY"&&z.entry_count===z.entries.length&&z.entry_count<=20000&&z.inherited_member_bodies_opened===0&&eq(z.selected,selected.map(t=>t.archive_member)));
 for(const q of z.entries){c("canonical ZIP "+q.name,typeof q.name==="string"&&!q.name.startsWith("/")&&!q.name.includes("\\")&&!q.name.includes("\u0000")&&q.name.replace(/\/$/,"").split("/").every(p=>p&&p!=="."&&p!=="..")&&!zm.has(q.name));zm.set(q.name,q);}
 c("report count",Array.isArray(fl.files)&&fl.files.length===rows.size-1);
 const fm=new Map(fl.files.map(p=>[p.path,p]));c("unique report entries",fm.size===fl.files.length);
 function pin(p){const r=rows.get(p.path);c("safe report path "+p.path,!p.path.startsWith("/")&&!p.path.includes("\\")&&p.path.split("/").every(v=>v&&v!=="."&&v!==".."));c("report pin "+p.path,!!r&&r.blob===p.blob&&r.bytes===p.bytes&&/^[a-f0-9]{64}$/.test(p.sha256)&&eq(fm.get(p.path),p));}
 for(const p of fl.files){pin(p);if(!p.path.endsWith(".olean.gz.b64"))c("metadata SHA "+p.path,eq(H.pinText(read(p.path)),{blob:p.blob,sha256:p.sha256,bytes:p.bytes}));}
 c("complete report leaves",[...rows.keys()].every(p=>p==="REPORT_FILES.json"||fm.has(p)));
 c("ZIP separate from Git",fl.private_archive_published===false&&![...rows.keys()].some(p=>p.endsWith(".zip")));
 const preserved=x.artifacts.filter(a=>a.name==="d13-query22-c0-remaining7-original-archive-preserved-"+x.run.id+"-1");
 c("separate archive retained",preserved.length===1&&preserved[0].expired===false&&preserved[0].size_in_bytes>142640526&&preserved[0].workflow_run.id===x.run.id&&preserved[0].workflow_run.head_sha===candidate);
 const prefix="reports/research/d13-query22-c0-remaining7-artifact-recovery/"+x.run.id+"_1_transport/",carriers=[];let total=0;
 for(const t of selected){
  const side=j("recovered-objects/objects/"+t.module+".json"),entry=j("MEMBER_"+t.index+"_ENTERED.json"),q=zm.get(t.archive_member),old=x.master.targets[t.module];
  c("original target "+t.module,old.status==="passed"&&old.stage==="complete"&&old.object_sha256===t.object_sha256&&old.source_sha256===t.source.sha256);
  c("sidecar identity "+t.module,eq(side,s.recovered[t.module])&&side.module===t.module&&side.index===t.index&&side.original_run_id===52066065200&&side.original_job_id===160989835773&&side.original_attempt===1&&side.original_source_commit===x.inputs.original_candidate&&side.original_member===t.archive_member&&side.artifact_id===17958274560&&side.archive_sha256===x.plan.artifact.sha256);
  c("selected ZIP mode "+t.module,!!q&&q.file_size>0&&q.file_size<=33554432&&q.compress_size>0&&[0,8].includes(q.compress_type)&&!(q.flag_bits&1)&&[0,32768].includes((q.external_attr>>>16)&61440)&&q.header_offset>=0&&q.header_offset<142640526);
  c("object identity "+t.module,side.object_sha256===t.object_sha256&&side.object_bytes===q.file_size&&side.zip_crc32===q.CRC&&/^[a-f0-9]{40}$/.test(side.object_blob));
  c("source identity "+t.module,side.source_sha256===t.source.sha256&&side.source_blob===t.source.blob&&side.source_bytes===t.source.bytes&&side.source_file.blob===t.source.blob&&side.source_file.sha256===t.source.sha256&&side.source_file.bytes===t.source.bytes);
  c("member entered once "+t.module,entry.module===t.module&&entry.member===t.archive_member&&entry.invocations===1&&entry.original_object_sha256===t.object_sha256&&entry.central_directory_bytes===side.object_bytes&&side.member_open_invocations===1&&side.carrier_roundtrip_decode_invocations===0);
  c("sidecar qualifications "+t.module,side.original_hash_verified===true&&side.zip_crc_verified===true&&side.compiler_or_replay_invoked===false&&side.new_mathematical_credit===false&&side.encoding==="gzip-mtime0-base64-lines"&&side.compression_level===9);
  c("source path "+t.module,side.source_file.path==="recovered-objects/sources/"+t.module+".lean");
  c("carrier path "+t.module,side.encoded_object_file.path==="recovered-objects/objects/"+t.module+".olean.gz.b64");
  pin(side.source_file);pin(side.encoded_object_file);
  c("carrier bound "+t.module,side.encoded_object_file.bytes>0&&side.encoded_object_file.bytes<=67108864&&side.gzip_bytes>0&&/^[a-f0-9]{64}$/.test(side.gzip_sha256));
  total+=side.object_bytes;carriers.push({index:t.index,module:t.module,sidecar:side,source:{...side.source_file,path:prefix+side.source_file.path},carrier:{...side.encoded_object_file,path:prefix+side.encoded_object_file.path}});
 }
 c("total selected size",total<=167772160);
 return {schema:"p196.remaining7.recovery-metadata-validation.v1",status:"PASS",check_count:checks.length,checks,run_id:x.run.id,job_id:x.job.id,candidate,receipt:x.receipt.sha,report_prefix:prefix,carriers,selected_object_bytes:total,accepted_additions:[],accepted_context:null,original_carrier_fetches:0,original_decodes:0,proof_calls:0,qualification:"Metadata admission only; every recovered carrier still requires its independent once-only byte custody."};
}
