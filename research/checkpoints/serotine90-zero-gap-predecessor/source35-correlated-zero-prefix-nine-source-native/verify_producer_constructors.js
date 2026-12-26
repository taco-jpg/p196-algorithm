function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


/* P196 recovered-DATA byte integrity utilities.
 * Ordinary known-byte verification only; no provider access or proof acceptance.
 * Standard formats: RFC4648 base64, RFC3629 UTF-8, FIPS180-4 SHA-1/SHA-256.
 * Export: P196RawDataBytes. No atob/btoa/TextEncoder/TextDecoder/crypto.
 */

function dictKeys(s){let depth=0,i=0,keys=[];while(i<s.length){let ch=s[i];if(ch==="'"||ch==='"'){const quote=ch,start=i++;while(i<s.length){if(s[i]==="\\"){i+=2;continue;}if(s[i++]===quote)break;}let j=i;while(/\s/.test(s[j]||"")&&j<s.length)j++;if(depth===1&&s[j]===":")keys.push(s.slice(start+1,i-1));}else{if(ch==="{")depth++;if(ch==="}")depth--;i++;}}return keys;}
function verifyNextNineProducerConstructors(E) {
  const results=[];
  function check(ok,label){if(!ok)throw Error(label);results.push({label,pass:true});}
  function record(s){return {git_blob:gitBlob(s),bytes:utf8(s).length,sha256:sha256Text(s)};}
  check(gitBlob(E.producer_core)==="13c72a90d46f987b8653aa9e043eca76b231b31b","exact complete producer CORE");
  check(gitBlob(E.producer_constants)==="c870d40938435d18cebd60da59de5ccb1a3f77a4","exact data-only producer constants");
  check(gitBlob(E.primitives)==="8c6d600ce30f54608c1a2b3af48bc13d39bec432","exact next9 source-only primitives");
  check(gitBlob(E.handoff)==="19498f86ae12c584545149e3699b7ba6e76d1886","complete producer schema handoff");
  const H=JSON.parse(E.handoff),C=E.correspondence,body=E.source;
  for(const p of C.pieces){
    check(E.producer_core.includes(p.before),"literal source block "+p.name);
    let s=p.dedent?p.before.split("\n").map(l=>l.startsWith("    ")?l.slice(4):l).join("\n"):p.before;
    const at=p.context_offset_utf16,[old,now]=p.context_substitution;
    check(s.split(old).length===2 && s.slice(at,at+old.length)===old,"one positioned original context "+p.name);
    s=s.slice(0,at)+now+s.slice(at+old.length);
    check(s===p.after && body.includes(p.after),"complete constructor correspondence "+p.name);
    const expected=p.name==="expected_preparation"?H.receipts.preparation:p.name==="expected_after"?H.receipts.after:H.receipts.acceptance;
    check(JSON.stringify(dictKeys(p.after))===JSON.stringify(expected.keys),"whole dictionary field order "+p.name);
    let restored=p.after.slice(0,at)+old+p.after.slice(at+now.length);
    if(p.dedent)restored=restored.split("\n").map(l=>"    "+l).join("\n");
    check(restored===p.before,"exact original block inverse "+p.name);
  }
  check(body.includes("intake, canonical, full_raw, compiler_captures, after_pin):"),"acceptance receives its original intake context");
  check(!/subprocess|urllib|ZipFile|write_bytes|write_receipt\(/.test(body),"no provider/native/archive/write invocation");
  check(!body.includes('spec_from_file_location("source35_corridor22')&&!body.includes("restore_inputs.py"),"no historical semantic-controller import");
  check(body.includes("PRODUCER = c.parse_json"),"constants parsed as JSON data");
  const m=E.producer_constants.match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/);
  check(!!m,"exact historical static data delimiter");const P=JSON.parse(m[1]);
  const names=body.slice(body.indexOf("for _name in ("),body.indexOf("AFTER_SCHEMA ="));
  for(const name of Array.from(names.matchAll(/"(APPLICATION_[A-Z_]+|NATIVE2_RETAINED_KEYS)"/g),m=>m[1]))
    check(Object.prototype.hasOwnProperty.call(P,name),"complete historical data field "+name);
  check(body.includes('raise RuntimeError("Receipt comparison library only; no parent authority is supplied")'),"non-admitting standalone entry");
  check(E.parent_success_observed===false && E.python_executed===false && E.provider_acquisitions===0 && E.ref_mutations===0,"source-only operations");
  return {schema:"p196-next9-producer-constructors-author-checks-v1",status:"PASS_SOURCE_ONLY_CONSTRUCTORS",checks:results.length,failures:0,source:record(body),parent_acceptance_claimed:false,results};
}
