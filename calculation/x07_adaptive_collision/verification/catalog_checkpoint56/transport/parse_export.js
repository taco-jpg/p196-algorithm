function parseCatalogExport(log, expectedNames, sha256Bytes, decodeBase64) {
  const records={}, order=[];
  let current=null;
  const fail=m=>{throw new Error(m);};
  for(const line of log.split(/\r?\n/)){
    const at=line.indexOf("P196_RECOVERY_EXPORT_");
    if(at<0)continue;
    const m=line.slice(at).match(/^P196_RECOVERY_EXPORT_(HEADER|CHUNK|END) (\{.*\})$/);
    if(!m)fail("Malformed recovery export record");
    const kind=m[1], x=JSON.parse(m[2]);
    if(!expectedNames.includes(x.name))fail("Unexpected exported file: "+x.name);
    if(kind==="HEADER"){
      if(current!==null||records[x.name])fail("Repeated or overlapping export header");
      if(!/^[a-f0-9]{64}$/.test(x.sha256)||!Number.isSafeInteger(x.bytes)||x.bytes<0||
          x.chunks!==Math.ceil(x.bytes/12288))fail("Invalid header pin");
      records[x.name]={header:x,chunks:[],ended:false};order.push(x.name);current=x.name;
    }else if(kind==="CHUNK"){
      const r=records[x.name];
      if(current!==x.name||!r||r.ended||x.index!==r.chunks.length)fail("Nonconsecutive chunk");
      const b=decodeBase64(x.base64);
      const wanted=Math.min(12288,r.header.bytes-x.index*12288);
      if(wanted<=0||b.length!==wanted)fail("Chunk byte count");
      r.chunks.push(x.base64);
    }else{
      const r=records[x.name];
      if(current!==x.name||!r||r.ended||r.chunks.length!==r.header.chunks||
          x.sha256!==r.header.sha256||x.bytes!==r.header.bytes||x.chunks!==r.header.chunks)fail("End pin differs");
      const encoded=r.chunks.join(""),b=decodeBase64(encoded);
      if(b.length!==x.bytes||sha256Bytes(b)!==x.sha256)fail("Whole-file digest differs: "+x.name);
      r.base64=encoded;delete r.chunks;r.ended=true;current=null;
    }
  }
  if(current!==null||order.length!==expectedNames.length||
      order.some((name,i)=>name!==expectedNames[i]))fail("Incomplete or misordered export");
  function jsonFile(name){
    const b=decodeBase64(records[name].base64);
    if(Array.from(b).some(v=>v>127))fail("Expected canonical ASCII JSON");
    let s="";for(let i=0;i<b.length;i+=16384)s+=String.fromCharCode(...b.subarray(i,i+16384));
    return {text:s,value:JSON.parse(s)};
  }
  return {files:records,order,manifest:jsonFile("export_manifest.json"),receipt:jsonFile("receipt.json"),
          artifact_metadata:jsonFile("artifact_metadata.json"),workflow_run:jsonFile("workflow_run.json")};
}
