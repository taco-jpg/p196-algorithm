function decodeOriginal302(log,U) {
  const expectedLog={bytes:271701,computed_git_blob:"1b1bb4eb170481abb19ecce8f82fcbb8d0e3d2e4",sha256:"172a2c8f04fb8e1312fc71657fe3df5584356d1957792e4addca2331505f392a"};
  U.assertIdentity(U.rawIdentity(U.utf8Encode(log)),expectedLog,"whole original console");
  const groups=new Map();const tag="ORIGINAL18_RAW_CHUNK ";
  for(const line of log.split("\n")){const at=line.indexOf(tag);if(at<0)continue;const c=JSON.parse(line.slice(at+tag.length));if(!groups.has(c.member))groups.set(c.member,[]);groups.get(c.member).push(c);}
  if(groups.size!==5)throw Error("Original exported file count changed");
  const files=[];
  for(const [path,cs]of groups){cs.sort((a,b)=>a.part-b.part);const rec=cs[0].whole_record,raw=new Uint8Array(rec.bytes);let offset=0;
    for(let i=0;i<cs.length;i++){const c=cs[i];if(c.part!==i+1||c.parts!==cs.length||c.offset!==offset||JSON.stringify(c.whole_record)!==JSON.stringify(rec))throw Error("Chunk order/record changed");
      const b=U.decodeCanonicalBase64(c.base64);if(b.length!==c.bytes)throw Error("Chunk size");raw.set(b,offset);offset+=b.length;}
    if(offset!==raw.length)throw Error("Incomplete original");U.assertIdentity(U.rawIdentity(raw),rec,path);const body=U.utf8Decode(raw);const json=U.parseLosslessJSON(body);
    files.push({path,identity:rec,body,lossless_statistics:json.statistics});
  }
  return{schema:"p196-original302-console-decoder-result-v1",status:"EXACT_RAW_BYTES_LOSSLESS_JSON_ONLY",original_log:expectedLog,files,native_acceptance:false,provider_requests:0};
}
