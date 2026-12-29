async function root99AcquireExactFile(entry) {
  const U=eval(load("RecoveryHashUtilitiesSource"));
  const plan=load("Root99AcquisitionPlan01");
  const pin=plan.files.find(p=>p.git_blob===entry.pin.git_blob);
  if(!pin || pin.bytes!==entry.pin.bytes || pin.sha256!==entry.pin.sha256) throw Error("Not one of the exact eight authorized missing objects");
  if(!/^[0-9a-f]{40}$/.test(entry.commit) || typeof entry.path!=="string" || !entry.path.startsWith("research/checkpoints/e8-prefix-certificate-recovery/continuation190/") || entry.path.includes("..")) throw Error("Invalid Root immutable path");
  const key="Root99FileGET:"+pin.git_blob;
  const previous=load(key);
  if(previous) {
    if(previous.status==="LOCAL_BYTES_VERIFIED" && JSON.stringify(previous.entry)===JSON.stringify(entry)) return previous;
    throw Error("Existing file acquisition state requires inspection; no automatic repeat");
  }
  store(key,{status:"REQUESTED",entry});
  const raw=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:entry.path,ref:entry.commit,encoding:"base64"});
  store("Root99FileResponse:"+pin.git_blob,raw);
  const r=U.unwrap(raw);
  if(r.sha!==pin.git_blob || r.encoding!=="base64" || r.git_lfs_pointer===true || typeof r.content!=="string") throw Error("Unexpected base64 file response");
  const encoded=r.content.replace(/\s+/g,"");
  if(encoded.length%4 || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(encoded)) throw Error("Invalid base64");
  const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const n=encoded.length/4*3-(encoded.endsWith("==")?2:encoded.endsWith("=")?1:0);
  if(n!==pin.bytes) throw Error("Decoded byte length");
  const b=new Uint8Array(n);let at=0;
  for(let k=0;k<encoded.length;k+=4) {
    const a=chars.indexOf(encoded[k]),c=chars.indexOf(encoded[k+1]);
    const d=encoded[k+2]==="="?0:chars.indexOf(encoded[k+2]),e=encoded[k+3]==="="?0:chars.indexOf(encoded[k+3]);
    const word=(a<<18)|(c<<12)|(d<<6)|e;
    if(at<n)b[at++]=word>>>16;
    if(at<n)b[at++]=word>>>8;
    if(at<n)b[at++]=word;
  }
  const actual={git_blob:U.objectHash("blob",b),bytes:b.length,sha256:U.sha256(b)};
  if(actual.git_blob!==pin.git_blob || actual.bytes!==pin.bytes || actual.sha256!==pin.sha256) throw Error("Original byte hash mismatch");
  store("Root99FileBase64:"+pin.git_blob,encoded);
  const verified={status:"RESPONSE_BYTES_VERIFIED_LOCAL_WRITE_PENDING",entry,actual,encoded_chars:encoded.length};
  store(key,verified);
  const base="/workspace/scratch/e8e69f9d0f3e/frontier-root99-cache01";
  const path=base+"/providers_base64/"+pin.git_blob+".base64";
  await tools.apply_patch("*** Begin Patch\n*** Add File: "+path+"\n+"+encoded+"\n*** End Patch");
  const cmd="python - <<'PY'\nfrom pathlib import Path\nimport base64,hashlib,json\nr=Path('"+base+"')\nsha='"+pin.git_blob+"'\nb=base64.b64decode((r/'providers_base64'/(sha+'.base64')).read_text().strip(),validate=True)\np={'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\\0'+b).hexdigest(),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}\nwant="+JSON.stringify(actual)+"\nassert p==want\nt=r/'acquired_objects'/sha;t.parent.mkdir(exist_ok=True)\nif t.exists():assert t.read_bytes()==b\nelse:t.write_bytes(b)\nprint(json.dumps({'pin':p,'path':str(t)}))\nPY";
  const exec=await tools.exec_command({cmd,workdir:base,shell:"bash",max_output_tokens:1000});
  store("Root99FileWriteExec:"+pin.git_blob,exec);
  if(exec.exit_code!==0) throw Error("Local object write failed");
  const local=JSON.parse(exec.output.trim());
  if(JSON.stringify(U.canon(local.pin))!==JSON.stringify(U.canon(actual))) throw Error("Local readback mismatch");
  const done={status:"LOCAL_BYTES_VERIFIED",entry,actual,encoded_chars:encoded.length,local_path:local.path};
  store(key,done);return done;
}
