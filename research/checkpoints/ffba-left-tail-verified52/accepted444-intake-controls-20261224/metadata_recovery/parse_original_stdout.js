function utf8(s){const out=[];for(const ch of s){let cp=ch.codePointAt(0);if(cp>=0xd800&&cp<=0xdfff)cp=0xfffd;if(cp<0x80)out.push(cp);else if(cp<0x800)out.push(0xc0|(cp>>>6),0x80|(cp&63));else if(cp<0x10000)out.push(0xe0|(cp>>>12),0x80|((cp>>>6)&63),0x80|(cp&63));else out.push(0xf0|(cp>>>18),0x80|((cp>>>12)&63),0x80|((cp>>>6)&63),0x80|(cp&63));}return new Uint8Array(out);}
function sha256(value){const bytes=typeof value==="string"?utf8(value):value;const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const n=Math.ceil((bytes.length+9)/64)*64,data=new Uint8Array(n);data.set(bytes);data[bytes.length]=128;let bits=bytes.length*8;for(let i=0;i<8;i++){data[n-1-i]=bits%256;bits=Math.floor(bits/256);}const w=new Uint32Array(64),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<n;off+=64){for(let i=0;i<16;i++){let p=off+4*i;w[i]=((data[p]<<24)|(data[p+1]<<16)|(data[p+2]<<8)|data[p+3])>>>0;}for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}let[a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const s1=R(e,6)^R(e,11)^R(e,25),ch=(e&f)^(~e&g),t1=(h+s1+ch+K[i]+w[i])>>>0,s0=R(a,2)^R(a,13)^R(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;}const v=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+v[i])>>>0;}return H.map(x=>x.toString(16).padStart(8,"0")).join("");}
function parseOriginalMetadataLog(log,hash) {
  const clean = log.split(/\r?\n/).map(line => line.replace(/^\uFEFF?(?:\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}\.\d+Z) /,""));
  const declarations={},records={},checks=[];
  for(let i=0;i<clean.length;i++){
    const declaration=clean[i].match(/^RECEIPT_SHA256 ([a-f0-9]{64}) (report\.json|member_inventory\.json|prior_history_pins\.json|current_metadata_pins\.json)$/);
    if(declaration) {
      const name=declaration[2];
      if(declarations[name]) throw Error("Duplicate receipt declaration: "+name);
      declarations[name]={sha256:declaration[1]};
      const size=clean[i+1]?.match(/^RECEIPT_UTF8_BYTES (\d+) (.+)$/);
      if(!size || size[2]!==name || clean[i+2]!=="BEGIN_FULL_RECEIPT "+name) throw Error("Receipt framing mismatch: "+name);
      let end=i+3;
      while(end<clean.length&&clean[end]!=="END_FULL_RECEIPT "+name)end++;
      if(end===clean.length) throw Error("Missing receipt terminator: "+name);
      const raw=clean.slice(i+3,end).join("\n")+"\n";
      const actual={sha256:hash.sha256(raw),bytes:hash.utf8(raw).length};
      if(actual.sha256!==declaration[1]||actual.bytes!==Number(size[1])) throw Error("Exact receipt length/hash mismatch: "+name+" "+JSON.stringify(actual));
      records[name]={raw,data:JSON.parse(raw),...actual};
      checks.push({name,advertised_sha256:declaration[1],advertised_bytes:Number(size[1]),...actual,exact:true});
      i=end;
    }
  }
  if(Object.keys(records).length!==4) throw Error("Expected exactly four original framed records");
  return {records,checks,timestamp_prefixes_removed:true,receipt_body_normalizations:0};
}
