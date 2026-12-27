
function decodeB64(s){
 if(typeof s!=="string"||s.length%4!==0||/[^A-Za-z0-9+/=]/.test(s))throw Error("Invalid base64"); const eq=s.indexOf("=");if(eq>=0&&(!["=","=="].includes(s.slice(eq))||eq<s.length-2))throw Error("Invalid base64 padding");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),a=new Uint8Array(n);let j=0;
 for(let i=0;i<s.length;i+=4){const v=(alphabet.indexOf(s[i])<<18)|(alphabet.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:alphabet.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:alphabet.indexOf(s[i+3]));if(j<n)a[j++]=(v>>>16)&255;if(j<n)a[j++]=(v>>>8)&255;if(j<n)a[j++]=v&255;}return a;
}
function crc32(a){let c=0xffffffff;for(const b of a){c^=b;for(let k=0;k<8;k++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function decodeUtf8(a){return decodeURIComponent(Array.from(a,b=>"%"+b.toString(16).padStart(2,"0")).join(""));}
function validateOriginal56Projection(log,H){
 const records=[];for(const line of log.split("\n")){const m="P196_EVIDENCE_JSON ",j=line.indexOf(m);if(j<0)continue;const s=line.slice(j+m.length).trim();if(s.startsWith("{"))records.push(JSON.parse(s));}
 const completes=records.filter(r=>r.kind==="complete");if(completes.length!==1)throw Error("Completion multiplicity");
 const done=completes[0];if(!done.transport_complete||done.scope!=="POST_PRESERVATION_BYTE_PROJECTION"||done.native_acceptance_claimed!==false||done.native_proof_processes!==0||done.extractor_network_requests!==0||done.hosted_same_artifact_downloads!==0)throw Error("Completion scope");
 if(records.some(r=>!["file","chunk","complete"].includes(r.kind)))throw Error("Unexpected record kind");
 const files=records.filter(r=>r.kind==="file"),chunks=records.filter(r=>r.kind==="chunk"),bundle={},seen=new Set();let used=0,total=0;
 if(files.length!==done.files.length)throw Error("File count");
 for(const f of files){if(seen.has(f.path)||f.bytes>16*1024*1024||f.bytes<0||!Number.isSafeInteger(f.bytes))throw Error("Duplicate or invalid file");seen.add(f.path);
  const index=done.files.filter(r=>r.path===f.path);if(index.length!==1||H.canon(index[0])!==H.canon(Object.fromEntries(Object.entries(f).filter(([k])=>k!=="kind"))))throw Error("Completion index mismatch "+f.path);
  const cs=chunks.filter(r=>r.path===f.path).sort((a,b)=>a.index-b.index);if(cs.length!==f.chunks)throw Error("Chunk count "+f.path);
  const body=new Uint8Array(f.bytes);let at=0;
  for(let i=0;i<cs.length;i++){const c=cs[i],a=decodeB64(c.base64);if(c.index!==i||c.offset!==at||c.bytes!==a.length||H.sha256bytes(a)!==c.sha256)throw Error("Chunk integrity "+f.path);body.set(a,at);at+=a.length;used++;}
  if(at!==f.bytes||H.sha256bytes(body)!==f.sha256||crc32(body)!==f.crc32)throw Error("Whole body integrity "+f.path);
  if(f.path.endsWith(".olean")){
    for(let j=0;j<cs.length-1;j++)if(cs[j].bytes%3!==0)throw Error("Nonfinal binary chunk is not aligned");
    const base64=cs.map(c=>c.base64).join("");
    if(H.sha256bytes(decodeB64(base64))!==f.sha256)throw Error("Binary reassembly round trip");
    const header=H.utf8("blob "+f.bytes+String.fromCharCode(0)),git=new Uint8Array(header.length+body.length);git.set(header);git.set(body,header.length);
    bundle[f.path]={bytes:f.bytes,sha256:f.sha256,git_blob_sha1:H.sha1bytes(git),mode:"100644",encoding:"base64",base64,crc32:f.crc32,original_zip_mode:f.original_zip_mode,chunks:f.chunks};
  } else {
    const text=decodeUtf8(body),fp=H.fingerprint(text);if(fp.bytes!==f.bytes||fp.sha256!==f.sha256)throw Error("UTF8 round trip "+f.path);
    bundle[f.path]={...fp,characters:text.length,text,crc32:f.crc32,original_zip_mode:f.original_zip_mode,chunks:f.chunks};
  }total+=f.bytes;
 }
 if(used!==chunks.length||total>16*1024*1024)throw Error("Unmatched chunks or aggregate bound");
 const manifestPath="r64-fourteen-three-fifteenth-seventeenth-native-export-manifest.json",manifest=JSON.parse(bundle[manifestPath].text);
 for(const [path,f] of Object.entries(bundle)){if(path===manifestPath)continue;const m=manifest.members[path];if(!m||m.bytes!==f.bytes||m.sha256!==f.sha256)throw Error("Sealed export manifest mismatch "+path);}
 const missing=done.expected_paths.filter(p=>!seen.has(p)).sort();if(H.canon(missing)!==H.canon(done.missing_files.map(x=>x.path).sort()))throw Error("Missing path accounting");
 return {bundle,completion:done,records:records.length,chunks:chunks.length,total_bytes:total,complete_job_log:H.fingerprint(log),scope:"Complete projected bytes authenticated from the original LOG1; full artifact ZIP not acquired.",native_acceptance:false,artifact_requests:0};
}
