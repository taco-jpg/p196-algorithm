function dataCopyExportReader(log,control){
 const H=eval(load("RootRecoveryUtilitiesSource")),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function bytes64(s){
  if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");
  const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let k=0;
  for(let i=0;i<s.length;i+=4){const a=alpha.indexOf(s[i]),b=alpha.indexOf(s[i+1]),c=s[i+2]==="="?0:alpha.indexOf(s[i+2]),d=s[i+3]==="="?0:alpha.indexOf(s[i+3]);out[k++]=(a<<2)|(b>>4);if(k<out.length)out[k++]=((b&15)<<4)|(c>>2);if(k<out.length)out[k++]=((c&3)<<6)|d;}return out;
 }
 function utf8(b){let s="";for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.slice(i,i+8192));return decodeURIComponent(escape(s));}
 const pin=b=>({git_blob:H.objectHash("blob",b),bytes:b.length,sha256:H.sha256(b)});
 const fs=new Map(),receiptParts=[],exportLines=[];let complete=null,receiptPin=null,receiptCount=null;
 for(const raw of log.split("\n")){
  const line=raw.replace(/^\uFEFF?\d{4}-\d\d-\d\dT[^ ]+ /,"");
  if(!line.startsWith("{"))continue;
  let r;try{r=JSON.parse(line);}catch{continue;}
  if(r.record==="P196_ORIGINAL_FILE_BEGIN"){if(fs.has(r.name)||!same(r.pin,control.original_solver_evidence.files[r.name])||r.original_member!==control.original_solver_evidence.member_prefix+r.name||r.encoding!=="base64")throw Error("File begin mismatch");fs.set(r.name,{begin:r,parts:[],end:null});exportLines.push(line);}
  if(r.record==="P196_ORIGINAL_FILE_CHUNK"){const f=fs.get(r.name);if(!f||f.end||r.index!==f.parts.length||r.chunks!==f.begin.chunks)throw Error("Original chunk sequence");f.parts.push(r.data);exportLines.push(line);}
  if(r.record==="P196_ORIGINAL_FILE_END"){const f=fs.get(r.name);if(!f||f.end||r.chunks!==f.begin.chunks||f.parts.length!==r.chunks||!same(r.pin,f.begin.pin))throw Error("File end mismatch");f.end=r;exportLines.push(line);}
  if(r.record==="P196_DATA_COPY_RECEIPT_CHUNK"){if(r.index!==receiptParts.length)throw Error("Receipt chunk sequence");if(receiptPin&&!same(receiptPin,r.pin))throw Error("Receipt pin mismatch");if(receiptCount!==null&&receiptCount!==r.chunks)throw Error("Receipt count mismatch");receiptPin=r.pin;receiptCount=r.chunks;receiptParts.push(r.data);}
  if(r.record==="P196_ORIGINAL_COPY_COMPLETE"){if(complete)throw Error("Duplicate complete");complete=r;}
 }
 if(fs.size!==5||!complete||receiptParts.length!==receiptCount||!same(receiptPin,complete.receipt_pin)||complete.copied!==5||complete.new_solver_calls!==0)throw Error("Incomplete copy export");
 const files=[];for(const[name,f]of fs){if(!f.end)throw Error("Missing original end");const bytes=bytes64(f.parts.join(""));if(!same(pin(bytes),f.begin.pin))throw Error("Original full bytes mismatch "+name);if(name==="solver.stderr"&&control.original_solver_evidence.files[name].bytes===0&&(f.parts.length!==1||f.parts[0]!==""||bytes.length!==0))throw Error("Empty stderr record missing");files.push({name,path:f.begin.original_member,pin:f.begin.pin,text:utf8(bytes)});}
 const rb=bytes64(receiptParts.join(""));if(!same(pin(rb),receiptPin))throw Error("Receipt whole bytes mismatch");const receiptText=utf8(rb),receipt=JSON.parse(receiptText),exportText=exportLines.join("\n")+"\n",exportPin=H.textPin(exportText);
 if(!same(exportPin,complete.export_pin)||!same(exportPin,receipt.stream_export_pin)||receipt.status!==complete.status||receipt.new_solver_calls!==0||receipt.new_encoder_calls!==0||receipt.new_map_calls!==0||receipt.new_native_calls!==0||receipt.runtime_or_provider_downloads!==0||receipt.archive_download_attempts!==1)throw Error("Copy scope mismatch");
 if(!same(receipt.original_artifact,control.original_solver_evidence.artifact)||receipt.original_run_id!==52924128067||receipt.original_head!=="aae4ee6fac6add229bf14a12909d8dcfd1bfd9f3")throw Error("Original lifecycle mismatch");
 for(const f of files){const c=receipt.copied.filter(x=>x.original_member===f.path);if(c.length!==1||!same(c[0].pin,f.pin))throw Error("Copied member mismatch");}
 const result=JSON.parse(files.find(x=>x.name==="RESULT.json").text),terminal=JSON.parse(files.find(x=>x.name==="SOLVER_TERMINAL.json").text),manifest=JSON.parse(files.find(x=>x.name==="OUTPUT_MANIFEST.json").text);
 if(result.status!==control.original_solver_evidence.expected_original_status||result.solver_calls!==1||(result.solver_status??null)!==control.original_solver_evidence.expected_original_solver_status||(result.formal_exclusion??null)!==control.original_solver_evidence.expected_original_formal_exclusion||!same(result.terminal,terminal)||terminal.exit_code!==control.original_solver_evidence.expected_original_exit_code||terminal.status!==control.original_solver_evidence.expected_original_terminal_status||!same(result.output_manifest_pin,control.original_solver_evidence.files["OUTPUT_MANIFEST.json"]))throw Error("Original result changed");
 if(!same(["solver_status","formal_exclusion"].filter(k=>Object.hasOwn(result,k)).sort(),[...control.original_solver_evidence.expected_original_optional_keys].sort()))throw Error("Original optional field presence mismatch");
 for(const name of["SOLVER_TERMINAL.json","solver.stdout","solver.stderr"]){const m=manifest.outputs.filter(x=>x.relative_path===name);if(m.length!==1||!same(m[0].pin,control.original_solver_evidence.files[name]))throw Error("Original manifest mismatch");}
 return{files,receipt,receiptText,receiptPin,exportText,exportPin,complete,originalResult:result,originalTerminal:terminal};
}
