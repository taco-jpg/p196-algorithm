/* Decode the bounded exact log transport. No network, filesystem, or proof execution. */
function decodeExactJobLog(text, scope, pin, expectedRun) {
 const assert=(v,m)=>{if(!v)throw Error(m);};
 const norm=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob});
 const exact=(b,p,m)=>assert(JSON.stringify(norm(pin(b)))===JSON.stringify(norm(p)),m);
 function b64(s){
  assert(typeof s==="string"&&s.length%4===0,"Base64 length");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const out=[];
  for(let i=0;i<s.length;i+=4){
   const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]);
   assert(a>=0&&b>=0,"Base64 alphabet");
   if(s[i+2]==="="){assert(i+4===s.length&&s[i+3]==="="&&(b&15)===0,"Base64 final padding");out.push((a<<2)|(b>>4));continue;}
   const c=alphabet.indexOf(s[i+2]);assert(c>=0,"Base64 alphabet");
   out.push((a<<2)|(b>>4),((b&15)<<4)|(c>>2));
   if(s[i+3]==="="){assert(i+4===s.length&&(c&3)===0,"Base64 final padding");continue;}
   const d=alphabet.indexOf(s[i+3]);assert(d>=0,"Base64 alphabet");out.push(((c&3)<<6)|d);
  }
  return out;
 }
 assert(scope==="maintenance"||scope==="native-new-targets","Fixed transport scope");
 const frames=[];
 for(let line of text.split("\n")){
  line=line.replace(/^\uFEFF/,"").replace(/\r$/,"").replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+/,"");
  if(line.startsWith("P196_EXACT_V2 "))frames.push(JSON.parse(line.slice("P196_EXACT_V2 ".length)));
 }
 assert(frames.length>=2&&frames[0].tag==="BEGIN"&&frames.at(-1).tag==="END","Complete begin/end markers required");
 assert(frames.filter(x=>x.tag==="BEGIN").length===1&&frames.filter(x=>x.tag==="END").length===1,"Unique transport");
 const begin=frames[0],end=frames.at(-1),ib=b64(begin.index_base64);
 exact(ib,begin.index,"Exact raw index");
 assert(ib.every(x=>x<128),"Index must use the producer's ASCII JSON encoding");
 const index=JSON.parse(ib.map(x=>String.fromCharCode(x)).join(""));
 exact(ib,end.index,"Matching terminal index");
 assert(index.schema==="p196.exact-job-log-transport.v2"&&index.scope===scope&&index.encoding==="RAW_BYTES_BASE64_CONCATENATE_IN_NUMBERED_ORDER","Exact format and scope");
 assert(expectedRun&&String(index.qualification.run_id)===String(expectedRun.run_id)&&String(index.qualification.run_attempt)===String(expectedRun.run_attempt)&&index.qualification.commit===expectedRun.commit,"Caller-supplied actual run identity");
 assert(index.chunk_characters===12000&&index.max_raw_bytes===18*1024*1024&&index.max_encoded_bytes===24*1024*1024,"Exact transport bounds");
 assert(index.entries.length<=128&&index.raw_bytes<=index.max_raw_bytes&&index.encoded_bytes<=index.max_encoded_bytes,"Bounded inventory");
 const names=new Set,files=[],expected=[];
 for(let i=0;i<index.entries.length;i++){
  const e=index.entries[i];
  assert(e.id===i&&typeof e.path==="string"&&e.path&&!e.path.startsWith("/")&&!e.path.includes("\\")&&!e.path.includes("\0")&&!e.path.split("/").includes("..")&&!names.has(e.path),"Unique relative path and id");
  if(scope==="maintenance")assert(e.path.startsWith("maintenance/"),"Maintenance-only path");
  else assert(/^new_raw_objects\/P196\/Direct196Overflow\/(BTwoEightNineFourthBound|BOneFiveTenFourthLowerBound)\.olean$/.test(e.path)||/^new_gate_evidence\/(accepted\.json|completion\.json)$/.test(e.path)||/^new_gate_evidence\/(BTwoEightNineFourthBound|BOneFiveTenFourthLowerBound)\/(outcome\.json|(strict-build|official-same-object-replay|imported-axiom-audit|full-type-audit)\.(json|log))$/.test(e.path),"Only the two new targets and their actual gate evidence");
  names.add(e.path);assert(Number.isSafeInteger(e.chunks)&&e.chunks>=0&&Number.isSafeInteger(e.encoded_bytes)&&e.encoded_bytes>=0,"Integer frame counts");
  assert(e.chunks===Math.ceil(e.encoded_bytes/12000),"Exact chunk count");
  for(let j=0;j<e.chunks;j++)expected.push({entry:e,part:j});
 }
 const chunks=frames.slice(1,-1);
 assert(chunks.length===expected.length&&end.chunk_frames===expected.length,"No omitted or extra chunks");
 const byFile=index.entries.map(()=>[]);
 for(let i=0;i<chunks.length;i++){
  const f=chunks[i],q=expected[i],e=q.entry;
  assert(f.tag==="CHUNK"&&f.index_git===begin.index.git_blob&&f.file===e.id&&f.part===q.part&&f.parts===e.chunks,"Exact ordered chunk sequence");
  assert(typeof f.data==="string"&&f.data.length===Math.min(12000,e.encoded_bytes-q.part*12000),"Exact chunk length");
  assert(pin(f.data).sha256===f.ascii_sha256,"Exact chunk SHA256");
  byFile[e.id].push(f.data);
 }
 let raw=0,encoded=0;
 for(const e of index.entries){
  const data=byFile[e.id].join("");assert(data.length===e.encoded_bytes,"Encoded member length");
  const bytes=b64(data);exact(bytes,e.raw,"Complete raw member "+e.path);
  files.push({path:e.path,pin:norm(e.raw),bytes});raw+=bytes.length;encoded+=data.length;
 }
 assert(raw===index.raw_bytes&&encoded===index.encoded_bytes&&raw===end.raw_bytes&&encoded===end.encoded_bytes&&files.length===end.files,"Exact complete transport totals");
 return {status:"DECODED_EXACT_LOG_CARRIER_NOT_A_PROOF_VERDICT",index,index_pin:norm(begin.index),files,native_actions:0};
}
if(typeof module!=="undefined")module.exports=decodeExactJobLog;
