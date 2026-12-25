function makeEvidenceUtilities() {
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const rot=(v,n)=>(v>>>n)|(v<<(32-n));
  function sha256(input){
    const n=input.length, size=Math.ceil((n+9)/64)*64, b=new Uint8Array(size);b.set(input);b[n]=128;
    const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
    const h=new Uint32Array([0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]),w=new Uint32Array(64);
    for(let off=0;off<size;off+=64){
      for(let i=0;i<16;i++)w[i]=dv.getUint32(off+i*4,false);
      for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rot(x,7)^rot(x,18)^(x>>>3))+w[i-7]+(rot(y,17)^rot(y,19)^(y>>>10)))>>>0;}
      let [a,c,d,e,f,g,j,k]=h;
      for(let i=0;i<64;i++){const t1=(k+(rot(f,6)^rot(f,11)^rot(f,25))+((f&g)^(~f&j))+K[i]+w[i])>>>0,t2=((rot(a,2)^rot(a,13)^rot(a,22))+((a&c)^(a&d)^(c&d)))>>>0;k=j;j=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}
      const out=[a,c,d,e,f,g,j,k];for(let i=0;i<8;i++)h[i]=(h[i]+out[i])>>>0;
    }
    return Array.from(h,x=>x.toString(16).padStart(8,"0")).join("");
  }
  function utf8encode(s){const a=[];for(const ch of s){const n=ch.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return Uint8Array.from(a);}
  function utf8decode(b){const parts=[];let buf=[];for(let i=0;i<b.length;){let n=b[i++];if(n>=128){let more,min;if(n>=194&&n<=223){more=1;min=128;n&=31;}else if(n>=224&&n<=239){more=2;min=2048;n&=15;}else if(n>=240&&n<=244){more=3;min=65536;n&=7;}else throw Error("Invalid UTF8 lead");if(i+more>b.length)throw Error("Truncated UTF8");for(let j=0;j<more;j++){const v=b[i++];if((v&192)!==128)throw Error("Invalid UTF8 continuation");n=(n<<6)|(v&63);}if(n<min||n>0x10ffff||(n>=0xd800&&n<=0xdfff))throw Error("Invalid UTF8 scalar");}if(n<=65535)buf.push(n);else{n-=65536;buf.push(0xd800+(n>>>10),0xdc00+(n&1023));}if(buf.length>=4096){parts.push(String.fromCharCode(...buf));buf=[];}}if(buf.length)parts.push(String.fromCharCode(...buf));return parts.join("");}
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
  function b64decode(raw){const s=raw.replace(/\s/g,"");if(s.length%4)throw Error("Invalid base64 length");const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let p=0;for(let i=0;i<s.length;i+=4){const a=table[s.charCodeAt(i)],b=table[s.charCodeAt(i+1)],c=s[i+2]==="="?0:table[s.charCodeAt(i+2)],d=s[i+3]==="="?0:table[s.charCodeAt(i+3)];if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 character");const v=(a<<18)|(b<<12)|(c<<6)|d;if(p<out.length)out[p++]=(v>>>16)&255;if(p<out.length)out[p++]=(v>>>8)&255;if(p<out.length)out[p++]=v&255;}return out;}
  const crcTable=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);crcTable[n]=c>>>0;}
  function crc32(b){let c=0xffffffff;for(let i=0;i<b.length;i++)c=crcTable[(c^b[i])&255]^(c>>>8);return(c^0xffffffff)>>>0;}
  function indexZip(bytes){
    const dv=new DataView(bytes.buffer,bytes.byteOffset,bytes.byteLength),u16=o=>dv.getUint16(o,true),u32=o=>dv.getUint32(o,true);
    const safe=p=>p&&!p.startsWith("/")&&!p.includes("\\")&&!p.split("/").some(x=>x===".."||x===".")&&!/^[A-Za-z]:/.test(p);
    let end=-1;for(let i=bytes.length-22;i>=Math.max(0,bytes.length-65557);i--)if(u32(i)===0x06054b50&&i+22+u16(i+20)===bytes.length){end=i;break;}
    if(end<0||u16(end+4)||u16(end+6)||u16(end+8)!==u16(end+10))throw Error("ZIP end/disk");
    const count=u16(end+10),size=u32(end+12),central=u32(end+16);if(count===65535||size===0xffffffff||central===0xffffffff||central+size!==end)throw Error("ZIP64/directory extent");
    const entries=[],seen=new Set();let at=central,total=0;
    for(let i=0;i<count;i++){
      if(u32(at)!==0x02014b50)throw Error("ZIP central signature");
      const flags=u16(at+8),method=u16(at+10),crc=u32(at+16),compressed=u32(at+20),length=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),disk=u16(at+34),attrs=u32(at+38),local=u32(at+42);
      const path=utf8decode(bytes.subarray(at+46,at+46+nl)),type=(attrs>>>16)&0o170000;
      if(flags&1||disk||![0,8].includes(method)||!safe(path)||seen.has(path)||![0,0o100000].includes(type)||path.endsWith("/"))throw Error("Unsafe/nonregular ZIP entry "+path);
      if(u32(local)!==0x04034b50||u16(local+6)!==flags||u16(local+8)!==method)throw Error("ZIP local header");
      const lnl=u16(local+26),lel=u16(local+28),data=local+30+lnl+lel;if(utf8decode(bytes.subarray(local+30,local+30+lnl))!==path||data+compressed>central)throw Error("ZIP local path/extent");
      entries.push({path,method,flags,crc32:crc.toString(16).padStart(8,"0"),bytes:length,compressed_bytes:compressed,local_offset:local,data_offset:data});
      seen.add(path);total+=length;at+=46+nl+el+cl;
    }
    if(at!==end)throw Error("ZIP count mismatch");const sorted=entries.slice().sort((a,b)=>a.local_offset-b.local_offset);for(let i=1;i<sorted.length;i++)if(sorted[i].local_offset<sorted[i-1].data_offset+sorted[i-1].compressed_bytes)throw Error("ZIP overlap");
    return{format:"ORIGINAL_GITHUB_ZIP",bytes:bytes.length,count,uncompressed_bytes:total,central_offset:central,entries};
  }
  return{sha256,utf8encode,utf8decode,b64decode,crc32,indexZip};
}
function defsSha1(input) {
  const n=input.length,size=Math.ceil((n+9)/64)*64,b=new Uint8Array(size);b.set(input);b[n]=128;
  const dv=new DataView(b.buffer);dv.setUint32(size-8,Math.floor(n/0x20000000),false);dv.setUint32(size-4,(n*8)>>>0,false);
  const H=new Uint32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]),W=new Uint32Array(80),rol=(x,k)=>((x<<k)|(x>>>(32-k)))>>>0;
  for(let off=0;off<size;off+=64){
    for(let j=0;j<16;j++)W[j]=dv.getUint32(off+4*j,false);
    for(let j=16;j<80;j++)W[j]=rol(W[j-3]^W[j-8]^W[j-14]^W[j-16],1);
    let [a,c,d,e,f]=H;
    for(let j=0;j<80;j++){
      let fn,k;if(j<20){fn=(c&d)|((~c)&e);k=0x5a827999;}else if(j<40){fn=c^d^e;k=0x6ed9eba1;}else if(j<60){fn=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{fn=c^d^e;k=0xca62c1d6;}
      const t=(rol(a,5)+fn+f+k+W[j])>>>0;f=e;e=d;d=rol(c,30);c=a;a=t;
    }
    H[0]=(H[0]+a)>>>0;H[1]=(H[1]+c)>>>0;H[2]=(H[2]+d)>>>0;H[3]=(H[3]+e)>>>0;H[4]=(H[4]+f)>>>0;
  }
  return [...H].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function defsGitBlob(bytes,U) {
  const header=U.utf8encode("blob "+bytes.length+"\0"),whole=new Uint8Array(header.length+bytes.length);
  whole.set(header);whole.set(bytes,header.length);return defsSha1(whole);
}


function reviewClassifierDiagnosticStatic(I,U,gitBlob){
 const checks=[];const ck=(id,pass,detail)=>checks.push({id,status:pass?"PASS":"FAIL",...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), bytes=s=>U.utf8encode(s);const pin=s=>{const b=typeof s==="string"?bytes(s):s;return{bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)}};const eb=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const R=JSON.parse(I.request.content),M=JSON.parse(I.map.content),C=I.controller.content,W=I.workflow.content,O=I.original.content,D=I.instrumented.content,A=I.audit.content,S=I.calibration.content,OB=bytes(O),DB=bytes(D),B=JSON.parse(I.original_scope.content),F=JSON.parse(I.failure.content),P=JSON.parse(I.api.content),RC=JSON.parse(I.restoration.content);
 for(const[path,p]of Object.entries(R.files)){const f=I.files[path];ck("file."+path,!!f&&eq(pin(f.content),p)&&f.sha===p.git_blob_sha1,{expected:p,actual:f?pin(f.content):null})}
 ck("request.inactive",R.status==="UNFROZEN"&&R.activation_base===null&&R.root_control_review===null);
 ck("request.diagnostic-only",R.mode==="DIAGNOSTIC_ONLY_NOT_ACCEPTANCE"&&R.full_type_or_proof_acceptance===false&&eq(R.accepted_modules,[]));
 ck("request.zero-old-and-audits",["old_native_calls","new_replays","new_audits","new_tool_builds","canonical_ledger_writes","new_trace_certificates"].every(k=>R[k]===0));
 ck("request.single-new-process",R.maximum_classifier_invocations===1&&R.maximum_calibration_invocations===1&&R.classifier_seconds===300&&R.calibration_seconds===15&&R.outer_native_wrapper_seconds===360);
 ck("request.resources",R.cpu_count===1&&R.address_space_bytes===8589934592&&R.old_module_count===7&&R.old_source_object_files===14);
 ck("request.pending",R.native_calibration===null&&R.measured_hotspot===null);
 ck("original.source-pin",eq(pin(O),R.original_source)&&eq(pin(O),M.original_source)&&eq(pin(O),F.original_source));
 ck("original.audit-pin",eq(pin(A),R.original_audit)&&pin(A).bytes===639);
 const T=B.targets[0];ck("original.scope-target",T.module===R.diagnostic_module&&T.source_origin_commit===R.original_source_origin&&T.source_bytes===OB.length&&T.source_sha256===U.sha256(OB)&&T.source_git_blob===I.original.sha);
 ck("original.scope-audit",T.audit_bytes===pin(A).bytes&&T.audit_sha256===pin(A).sha256&&T.audit_git_blob===I.audit.sha);
 ck("original.controller",eq(pin(I.original_controller.content),{bytes:76284,sha256:RC.original_controller.sha256,git_blob_sha1:RC.original_controller.git_blob_sha1}));
 ck("original.scope",eq(pin(I.original_scope.content),{bytes:15038,sha256:RC.original_scope.sha256,git_blob_sha1:RC.original_scope.git_blob_sha1}));
 ck("original.context",eq(B.selected_old_modules,RC.old_modules)&&RC.old_modules.length===7&&RC.old_source_object_files===14);
 ck("original.failure-partition",F.actual_api_metadata.id===51781628547&&F.actual_api_metadata.head_sha===R.original_head&&F.actual_api_metadata.conclusion==="failure"&&F.root_reported_native_details.job_id===160082207489&&eq(F.root_reported_native_details.target_objects_before,[null,null,null,null])&&eq(F.root_reported_native_details.target_objects_after,[null,null,null,null])&&F.root_reported_native_details.replays===0&&F.root_reported_native_details.audits===0&&F.measured_declaration===null&&F.cause_claim===null);

 ck("map.counts",M.original_declaration_count===334&&M.axiom_query_count===1&&M.boundary_count===337&&M.decls.length===335&&M.insertions.length===337);
 ck("map.instrumented-pin",eq(pin(D),M.instrumented_source));
 const decls=[...O.matchAll(/^(?:private )?(theorem|def|inductive|structure)\s+([A-Za-z0-9_]+)/gm)];
 ck("map.full-inventory",decls.length===334&&eq(decls.map(m=>[m[1],m[2]]),M.decls.slice(0,-1).map(d=>[d.kind,d.name])));
 ck("map.python-offset-compatibility",[...O].every(c=>c.codePointAt(0)<=65535));
 for(let i=0;i<M.decls.length;i++){const d=M.decls[i],x=i<334?decls[i]:{index:O.indexOf("#print axioms candidate_support")};ck("declaration."+d.id,d.id===String(i).padStart(3,"0")&&d.declaration_char_offset===x.index&&O.slice(0,d.declaration_char_offset).split("\n").length===d.line&&bytes(O.slice(0,d.char_offset)).length===d.byte_offset&&d.char_offset<=d.declaration_char_offset&&(i<334||(d.kind==="axiom_query"&&d.name==="#print axioms candidate_support")),{kind:d.kind,name:d.name,line:d.line})}
 let cursor=0,built="",addedBytes=0;const inv=[];
 for(let i=0;i<M.insertions.length;i++){const x=M.insertions[i],p=pin(x.text);const marker=i===0?"-|-|IMPORTS_COMPLETE":i===336?"334|-|FILE_COMPLETE":(i===1?"-":String(i-2).padStart(3,"0"))+"|"+String(i-1).padStart(3,"0")+"|DECLARATION_BOUNDARY";const expected=i===0?null:(i===336?"\n":"")+'#eval r95DagDiagnosticMarker "'+marker+'"\n'+(i===336?"":"\n");built+=O.slice(cursor,x.char_offset);ck("insertion."+String(i).padStart(3,"0"),Number.isInteger(x.char_offset)&&x.char_offset>=cursor&&x.char_offset<=O.length&&x.original_byte_offset===bytes(O.slice(0,x.char_offset)).length&&eq(p,x.text_pin)&&x.instrumented_char_offset===built.length&&(expected===null?x.text.includes('#eval r95DagDiagnosticMarker "'+marker+'"'):x.text===expected),{original_byte_offset:x.original_byte_offset,text_pin:p,marker});inv.push({offset:bytes(built).length,text:bytes(x.text)});built+=x.text;cursor=x.char_offset;addedBytes+=p.bytes}
 built+=O.slice(cursor);ck("source.forward-entire",built===D&&OB.length+addedBytes===DB.length,{original_bytes:OB.length,inserted_bytes:addedBytes,instrumented_bytes:DB.length});
 let inverse=DB;for(let i=inv.length-1;i>=0;i--){const x=inv[i];if(!eb(inverse.slice(x.offset,x.offset+x.text.length),x.text)){ck("source.inverse-offset",false,{index:i});break}const y=new Uint8Array(inverse.length-x.text.length);y.set(inverse.slice(0,x.offset));y.set(inverse.slice(x.offset+x.text.length),x.offset);inverse=y}
 ck("source.inverse-entire",eb(inverse,OB));
 const helper=D.slice(D.indexOf("/- Diagnostic-only"),D.indexOf("\n#eval r95DagDiagnosticMarker")).trimEnd(),smoke=S.slice(S.indexOf("/- Diagnostic-only"),S.indexOf("\n#eval r95DagDiagnosticMarker")).trimEnd();
 ck("marker.same-calibration-helper",helper===smoke);
 ck("marker.explicit-file-flush",helper.includes('IO.FS.Handle.mk "r95-fourth-classifier-progress.jsonl" IO.FS.Mode.append')&&helper.includes("progress.putStrLn message\n  progress.flush")&&helper.includes('IO.FS.Handle.mk "/dev/stderr" IO.FS.Mode.append')&&helper.includes("physicalStderr.putStrLn message\n  physicalStderr.flush")&&!helper.includes("IO.getStderr"));
 ck("marker.monotonic-clock",helper.includes("IO.monoNanosNow")&&helper.includes('"R95_DAG_BOUNDARY|" ++ toString now ++ "|" ++ label'));
 ck("marker.io-only",/^private def r95DagDiagnosticMarker \(label : String\) : IO Unit := do$/m.test(helper)&&!/\b(?:axiom|theorem|sorry|unsafe|native_decide)\b/.test(helper));
 ck("marker.count",(D.match(/^#eval r95DagDiagnosticMarker /gm)||[]).length===337&&(D.match(/^private def r95DagDiagnosticMarker /gm)||[]).length===1);
 ck("marker.calibration-only",(S.match(/^#eval /gm)||[]).length===2&&S.includes('"-|-|SMOKE_BEGIN"')&&S.includes('"-|-|SMOKE_COMPLETE"')&&S.startsWith("import Std\n")&&!S.includes("import P196."));
 for(const op of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 16000000"])ck("source.option."+op,O.split(op).length===2&&D.split(op).length===2);
 ck("source.imports",eq([...O.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[...D.matchAll(/^import (.+)$/gm)].map(x=>x[1]))&&eq([...O.matchAll(/^import (.+)$/gm)].map(x=>x[1]),T.source_imports));
 const oh=O.slice(O.indexOf("theorem candidate_support\n"),O.indexOf(" := by",O.indexOf("theorem candidate_support\n"))),dh=D.slice(D.indexOf("theorem candidate_support\n"),D.indexOf(" := by",D.indexOf("theorem candidate_support\n")));
 ck("source.public-header",oh===dh&&oh===T.public_source_type);
 const params=oh.slice("theorem candidate_support".length).trim(),ah=A.slice(A.indexOf("example ")+"example ".length,A.indexOf(" :=",A.indexOf("example "))).trim();
 ck("source.full-audit-type",params===ah,{public_parameter_type_bytes:bytes(params).length});
 ck("source.query-retained",eq(O.match(/^#print axioms .+$/gm),D.match(/^#print axioms .+$/gm)));
 const failurePin=F.root_original_failure_checkpoint;ck("failure.actual-original-record",eq(pin(I.authentic_failure.content),{bytes:failurePin.bytes,sha256:failurePin.sha256,git_blob_sha1:failurePin.git_blob_sha1})&&I.authentic_failure.sha===failurePin.git_blob_sha1&&failurePin.commit==="8bfe608b354f8bab5e1006ff24ce0d8c242933d3");
 ck("request.export-limit",R.olean_serialization_export_measured===false&&R.completed_all_markers_does_not_establish_original_failure_resolved===true);

 const predicates={
 "single-process-path":(C.match(/subprocess\.Popen\(/g)||[]).length===1&&(C.match(/run_one\(/g)||[]).length===3&&C.includes('first = run_one("marker-calibration"')&&C.includes('second = run_one("classifier-diagnostic"'),
 "no-output-object-option":!/\["-o"|, "-o"|'-o'/.test(C)&&C.includes('assert not list(overlay.rglob("*.olean"))')&&C.includes('assert not list(calibration.rglob("*.olean"))'),
 "strict-profiler-flags":C.includes('FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true",\n         "-DstderrAsMessages=false", "-Dprofiler=true", "-Dprofiler.threshold=10"]'),
 "real-event":C.includes('os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH')&&!C.includes('os.environ["GITHUB_REF"] =')&&!C.includes('os.environ["GITHUB_SHA"] ='),
 "no-old-gate-call":!/\b(?:baseline|b)\.(?:preflight|prepare|execute|collect|NativeGate)\s*\(/.test(C),
 "original-controller-pinned":C.includes('checked(controller, ORIGINAL_CONTROLLER_SHA, 76284)')&&C.includes('checked(ORIGINAL / ORIGINAL_PREFIX / "scope.json", ORIGINAL_SCOPE_SHA, 15038)')&&C.includes('git(ORIGINAL, "rev-parse", "HEAD").decode().strip() == ORIGINAL_HEAD'),
 "original-tracked-inputs":C.includes('git(ORIGINAL, "status", "--porcelain", "--untracked-files=no") == b""')&&C.includes('for p in baseline.CONTROL_FILES:')&&C.includes('for p in baseline.CONTROL_PATHS:'),
 "provider-stdlib-pinned":C.includes('baseline.check(baseline.CLOSURE, baseline.CLOSURE_SHA, 4268)')&&C.includes('baseline.check(baseline.HERE / "original_provider.py", baseline.PROVIDER_SHA, 21943)')&&C.includes('for role, item in closure["toolchain"].items():')&&C.includes('for item in closure["standard_imports"]:'),
 "restore-only-order":C.indexOf('b.restore_original_imports(closure, intake)')<C.indexOf('b.restore_accepted_alignment(scope, closure, old)')&&C.indexOf('b.restore_accepted_alignment(scope, closure, old)')<C.indexOf('b.restore_additional_module(spec, closure, old)'),
 "runtime-only-provider":C.includes('assert set(config["archives"]) == {"runtime"}')&&C.includes('runtime = provider.restore_runtime(inputs, b.WORK)'),
 "seven-old-fourteen-files":C.includes('assert list(old) == b.EXPECTED_OLD_MODULES')&&C.includes('assert len(dependencies) == 7')&&C.includes('assert actual == expected and len(actual) == 14')&&C.includes('len(bound["dependencies"]) == 7 and bound["old_source_object_files"] == 14'),
 "no-fabricated-cache":C.includes('assert not list(b.CONTEXT.rglob("*.trace"))')&&C.includes('assert not list(b.CONTEXT.rglob("kernel-replay-ok.json"))')&&C.includes('assert not list(context.rglob("*.trace"))')&&C.includes('assert not list(context.rglob("kernel-replay-ok.json"))'),
 "before-after-integrity":(C.match(/^\s+restored\(\)$/gm)||[]).length===2&&C.includes('bound = restored()')&&C.includes('checked(pin["path"], pin["sha256"], pin["bytes"])'),

 "native-environment":C.includes('env = {"LEAN_PATH": bound["context"]')&&C.includes('"LEAN_NUM_THREADS": "1"')&&!C.includes("env = os.environ.copy")&&C.includes('assert token, "original read-only runtime provider token required"'),
 "affinity-address-space":C.includes('assert len(os.sched_getaffinity(0)) == 1')&&C.includes('assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= CAP')&&C.includes('resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))'),
 "time-limits":C.includes('CALIBRATION_SECONDS = 15')&&C.includes('DIAGNOSTIC_SECONDS = 300')&&C.includes('time.monotonic() - started >= seconds')&&C.includes('resource.setrlimit(resource.RLIMIT_CPU, (seconds + 1, seconds + 1))'),
 "process-group-kill":C.includes('start_new_session=True')&&C.includes('os.killpg(proc.pid, signal.SIGKILL)')&&C.includes('(signal.SIGTERM, signal.SIGINT)')&&C.includes('finally:\n        kill()'),
 "output-caps":C.includes('LOG_CAP = 32 * 1024**2')&&C.includes('progress.stat().st_size > 1024**2'),
 "started-before-spawn":C.indexOf('record(label + ".started.json"')<C.indexOf('proc = subprocess.Popen('),
 "capture-after-interruption":C.includes('except BaseException as error:\n        reason = reason or')&&C.includes('put(EVIDENCE / (label + ".progress.jsonl"), progress.read_bytes())')&&C.includes('record(label + ".result.json", receipt)'),
 "calibration-gate":C.includes('assert first["returncode"] == 0 and first["termination_reason"] is None')&&C.includes('assert len(raw_markers) == 2')&&C.includes('raw_markers[0].endswith("|-|-|SMOKE_BEGIN")')&&C.includes('raw_markers[1].endswith("|-|-|SMOKE_COMPLETE")')&&C.indexOf('assert len(raw_markers) == 2')<C.indexOf('second = run_one('),
 "separate-observations":C.includes('"last_started_declaration": None')&&C.includes('"last_completed_declaration_boundary": None')&&C.includes('"open_declaration_at_termination": None')&&C.includes('"measured_cause": None')&&C.includes('boundary-to-boundary interval including instrumentation overhead'),
 "parser-sequence":C.includes('now >= previous_time')&&C.includes('completed == active and completed in by_id')&&C.includes('started == str(next_id).zfill(3)')&&C.includes('started == "-" and next_id == 335'),
 "no-acceptance":C.includes('"native_object_acceptance": False')&&C.includes('"BOUNDED_DIAGNOSTIC_RECORDED_NOT_ACCEPTANCE"')&&C.includes('"official_replays": 0, "imported_type_audits": 0')&&C.includes('"accepted_modules": []'),
 "raw-profiler-log":!C.includes('profiler.log')&&!/re\.(?:findall|finditer|search).*profiler/.test(C)&&C.includes('stderr=subprocess.STDOUT'),
 "exception-redaction":C.includes('"exception_values_omitted": True')&&C.includes('traceback.extract_tb(error.__traceback__)')&&!C.includes('print(str(error)'),
 "exact-two-paths":C.includes('assert changed == {str(REQUEST.relative_to(ROOT)), WORKFLOW}')&&C.includes('git(ROOT, "diff", "--exit-code", r["activation_base"], "--", "lean", "tools") == b""'),
 "genuine-review-snapshot":C.includes('review_data["status"] == "PASS"')&&C.includes('review_data["checks_failed"] == 0 and review_data["blockers"] == []')&&C.includes('origin = r["source_snapshot"] + ":"')&&C.includes('git(ROOT, "show", origin) == data'),
 "unfrozen-refusal":C.includes('r["status"] == "FROZEN"')&&C.includes('re.fullmatch("[0-9a-f]{40}", r[name] or "")')&&C.includes('isinstance(r["root_control_review"], dict)'),
 "durable-evidence-only":C.includes('path.read_bytes() == data')&&C.includes('path.open("xb")')&&C.includes('out.flush()')&&C.includes('os.fsync(out.fileno())')&&C.includes('"original_artifacts_repacked": False')
 };for(const[id,pass]of Object.entries(predicates))ck("controller."+id,pass);

 const wp={
 "exact-branch":W.includes('branches: [research/serotine95-fourth-classifier-diagnostic-20261224]')&&!W.includes("workflow_dispatch:")&&!W.includes("pull_request:"),
 "read-only":W.includes("permissions:\n  contents: read\n  actions: read")&&!W.includes("contents: write")&&!W.includes("actions: write"),
 "no-old-build-commands":!/\b(?:lake|lean4checker)\s/.test(W)&&!W.includes("tools/verify.py")&&!/\bgit (?:push|reset|update-ref)\b/.test(W),
 "pinned-original-checkout":W.includes('ref: 1e22eaca642e3922b4e740a4547b5f1cb73355d1')&&W.includes('path: .diagnostic-original')&&(W.match(/fetch-depth: 0/g)||[]).length===2,
 "syntax-before-provider":W.indexOf('-m py_compile')<W.indexOf('run_diagnostic.py prepare')&&W.indexOf('verify_instrumentation.py\n')<W.indexOf('run_diagnostic.py prepare'),
 "token-restoration-only":(W.match(/GITHUB_TOKEN:/g)||[]).length===1&&W.includes('GITHUB_TOKEN: \u0024{{ github.token }}'),
 "caps":W.includes("ulimit -v 8388608")&&W.includes("ulimit -s 65536")&&W.includes("ulimit -t 360")&&W.includes('timeout --signal=TERM --kill-after=5s 360')&&W.includes('taskset -c "\u0024R95_DIAGNOSTIC_CPU"')&&W.includes("timeout-minutes: 30"),
 "always-upload":W.includes('if: always()\n        run: python3 -I -u')&&W.includes('uses: actions/upload-artifact@v4\n        if: always()')&&W.includes('if-no-files-found: error')&&W.includes('retention-days: 90'),
 "one-execute":(W.match(/run_diagnostic\.py execute/g)||[]).length===1
 };for(const[id,pass]of Object.entries(wp))ck("workflow."+id,pass);
 ck("packet.no-active-diagnostic",!I.workflows.some(x=>x.name==="research-serotine95-fourth-classifier-diagnostic.yml"));
 for(const p of P.primary_sources){const f=I.official[p.path];ck("official.git."+p.path,!!f&&f.sha===p.git_blob,{expected:p.git_blob,actual:f?.sha,url:p.url})}
 const io=I.official["src/Init/System/IO.lean"].content,ev=I.official["src/Lean/Elab/BuiltinEvalCommand.lean"].content,cmd=I.official["src/Lean/Elab/Command.lean"].content,pr=I.official["src/Lean/Util/Profile.lean"].content;
 ck("official.explicit-handle",io.includes('opaque mk (fn : @& FilePath) (mode : FS.Mode) : IO Handle')&&io.includes('opaque flush (h : @& Handle) : IO Unit')&&io.includes('def Handle.putStrLn (h : Handle) (s : String) : IO Unit')&&io.includes('opaque monoNanosNow : BaseIO Nat'));
 ck("official.eval-isolation",ev.includes('let (output, exOrRes) ← IO.FS.withIsolatedStreams do')&&io.includes('withStdout (Stream.ofBuffer bOut)')&&io.includes('withStderr (Stream.ofBuffer bOut)'));
 ck("official.sync-linter",cmd.includes('if !Elab.async.get (← getOptions) then\n    withoutModifyingEnv do\n      runLinters stx\n    return'));
 ck("official.profiler",cmd.includes('elabCommandTopLevel (stx : Syntax)')&&cmd.includes('profileitM Exception "elaboration"')&&pr.includes('register_builtin_option profiler : Bool')&&pr.includes('register_builtin_option profiler.threshold : Nat')&&pr.includes('toFloat / 1000'));
 return{schema:"p196-independent-diagnostic-static-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"BLOCKED",reviewed_commit:I.reviewed_commit,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,original_declarations:334,original_axiom_queries:1,insertion_count:337,source_preservation:{original:pin(O),instrumented:pin(D),audit:pin(A),whole_forward_exact:built===D,whole_inverse_exact:eb(inverse,OB)},execution_boundary:{lean_invocations:0,checker_invocations:0,original_validator_invocations:0,payload_downloads:0,python_syntax_execution:0}};
}
function reviewClassifierDiagnosticMetadata(I,U,gitBlob){const checks=[],ck=(id,p,detail)=>checks.push({id,status:p?"PASS":"FAIL",...(detail===undefined?{}:{detail})}),bytes=U.utf8encode,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eb=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);const pin=b=>({bytes:b.length,sha256:U.sha256(b),git_blob_sha1:gitBlob(b,U)}),cat=(...xs)=>{const b=new Uint8Array(xs.reduce((n,x)=>n+x.length,0));let i=0;for(const x of xs){b.set(x,i);i+=x.length}return b};const D=JSON.parse(I.delta.content),R=JSON.parse(I.request.content),F=JSON.parse(I.failure.content);ck("metadata.final-commit-tree",I.commit.sha===I.reviewed_commit&&I.commit.tree.sha===I.reviewed_tree);ck("metadata.only-five-paths",eq(I.compare.files.map(x=>[x.filename.slice(I.prefix.length+1),x.status]).sort(),[["AUTHENTIC_FAILURE_BINDING_DELTA.json","added"],["AUTHENTIC_FAILURE_READBACK.json","added"],["ORIGINAL_FAILURE_BINDING.json","modified"],["README.md","modified"],["REQUEST.json","modified"]].sort()));ck("metadata.delta-inactive",D.metadata_only===true&&D.patches.length===3&&D.new_native_calls===0&&D.payload_downloads===0);for(const x of D.patches){const a=bytes(I.before[x.path].content),b=bytes(I.after[x.path].content),old=bytes(x.old_text),neu=bytes(x.new_text),off=x.byte_offset;ck("metadata.patch-pin."+x.path,eq(pin(a),x.before)&&eq(pin(b),x.after));ck("metadata.patch-forward."+x.path,eb(a.slice(off,off+old.length),old)&&eb(cat(a.slice(0,off),neu,a.slice(off+old.length)),b));ck("metadata.patch-inverse."+x.path,eb(b.slice(off,off+neu.length),neu)&&eb(cat(b.slice(0,off),old,b.slice(off+neu.length)),a));}const fm=Object.fromEntries(I.final_listing.map(x=>[x.name,x])),bm=Object.fromEntries(I.before_listing.map(x=>[x.name,x])),sm=Object.fromEntries(I.snapshot_listing.map(x=>[x.name,x]));for(const name of Object.keys(bm).filter(x=>!["ORIGINAL_FAILURE_BINDING.json","README.md","REQUEST.json"].includes(x)))ck("metadata.protected."+name,fm[name]?.sha===bm[name].sha);for(const path of Object.keys(R.files)){const top=path.split("/")[0];ck("metadata.snapshot."+path,!!sm[top]&&sm[top].sha===fm[top].sha)}ck("metadata.concrete-snapshot",R.source_snapshot==="55842d1b69fb22bea0f453b3881bc2dddadf1afe"&&R.activation_base===null&&R.root_control_review===null&&R.status==="UNFROZEN");const actual=JSON.parse(I.authentic_failure.content),st=actual.original_receipts.find(x=>x.marker==="R95_FOURTH_PRODUCERS4_STAGE")?.value;ck("failure.original-run",actual.run.id===51781628547&&actual.run.head_sha===R.original_head&&actual.run.conclusion==="failure"&&actual.source_commit===R.original_source_origin);ck("failure.single-compile",st?.kind==="compile"&&st.status==="FAILED"&&st.returncode===-9&&st.timed_out===false&&st.interrupted===true&&st.elapsed_seconds===F.root_reported_native_details.first_compile_seconds);ck("failure.no-objects",Object.keys(st.object_hashes_before).length===4&&Object.values(st.object_hashes_before).every(x=>x===null)&&Object.values(st.object_hashes_after).every(x=>x===null)&&actual.interpretation.accepted_new_modules===0&&actual.interpretation.downstream_stages_started===0);ck("failure.empty-log-unmeasured",st.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"&&actual.interpretation.compiler_bottleneck==="UNMEASURED"&&F.measured_declaration===null&&F.cause_claim===null);ck("failure.original-export-vs-diagnostic",st.command.includes("-o")&&!I.controller.content.includes(', "-o"')&&R.olean_serialization_export_measured===false&&R.completed_all_markers_does_not_establish_original_failure_resolved===true);return{schema:"p196-independent-diagnostic-metadata-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"BLOCKED",reviewed_commit:I.reviewed_commit,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,checks,scope:"Authentic original failure binding and measurement-limit metadata only; no new executable/source delta."};}
