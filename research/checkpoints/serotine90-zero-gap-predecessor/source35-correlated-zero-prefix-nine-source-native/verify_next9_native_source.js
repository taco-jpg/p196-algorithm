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
const P196RawDataBytes = (() => {
  "use strict";
  const LIMITS = Object.freeze({raw_bytes:8388608, ascii_code_units:16777216,
    logical_record_bytes:33554432, logical_parts:4096,
    json_code_units:33554432, json_depth:128, json_nodes:250000,
    number_tokens:125000, comparison_nodes:750000, comparison_depth:130,
    number_token_code_units:10000});
  const fail = s => { throw new Error("P196RawDataBytes: " + s); };
  const need = (p,s) => { if (!p) fail(s); };
  const own = (o,k) => Object.prototype.hasOwnProperty.call(o,k);
  function byteInput(a,max=LIMITS.logical_record_bytes) {
    need(a instanceof Uint8Array,"Uint8Array required");
    need(a.length<=max,"byte limit exceeded"); return a;
  }
  function equalBytes(a,b) {
    byteInput(a); byteInput(b); if(a.length!==b.length)return false;
    for(let i=0;i<a.length;i++)if(a[i]!==b[i])return false; return true;
  }
  function asciiBytes(s) {
    need(typeof s==="string"&&s.length<=LIMITS.ascii_code_units,"ASCII text limit/type");
    const a=new Uint8Array(s.length);
    for(let i=0;i<s.length;i++){const c=s.charCodeAt(i);need(c<=127,"non-ASCII transport text");a[i]=c;}return a;
  }
  function utf8Encode(s,maxBytes=LIMITS.raw_bytes) {
    need(typeof s==="string"&&s.length<=LIMITS.json_code_units,"UTF-8 text limit/type");
    need(Number.isSafeInteger(maxBytes)&&maxBytes>=0&&maxBytes<=LIMITS.logical_record_bytes,"UTF-8 bound");
    let binary;try{binary=unescape(encodeURIComponent(s));}catch(_){fail("unpaired Unicode surrogate");}
    need(binary.length<=maxBytes,"UTF-8 byte limit");
    const a=new Uint8Array(binary.length);for(let i=0;i<a.length;i++)a[i]=binary.charCodeAt(i);return a;
  }
  function utf8Decode(a) {
    byteInput(a);const parts=[];
    for(let i=0;i<a.length;i+=4096)parts.push(String.fromCharCode.apply(null,Array.from(a.subarray(i,i+4096))));
    let s;try{s=decodeURIComponent(escape(parts.join("")));}catch(_){fail("invalid, overlong, truncated or non-scalar UTF-8");}
    need(equalBytes(utf8Encode(s,LIMITS.logical_record_bytes),a),"UTF-8 roundtrip differs");return s;
  }
  const B64="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  function encodeCanonicalBase64(a) {
    byteInput(a,LIMITS.raw_bytes);const parts=[];let s="";
    for(let i=0;i<a.length;i+=3){const x=a[i],y=i+1<a.length?a[i+1]:0,z=i+2<a.length?a[i+2]:0;
      s+=B64[x>>>2]+B64[((x&3)<<4)|(y>>>4)]+(i+1<a.length?B64[((y&15)<<2)|(z>>>6)]:"=")+(i+2<a.length?B64[z&63]:"=");
      if(s.length>=16384){parts.push(s);s="";}}
    if(s)parts.push(s);return parts.join("");
  }
  function decodeCanonicalBase64(s) {
    need(typeof s==="string","base64 string required");
    need(s.length<=4*Math.ceil(LIMITS.raw_bytes/3),"base64 size limit");
    need(s.length%4===0,"base64 length must be multiple of four");
    if(!s.length)return new Uint8Array(0);
    const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,size=s.length/4*3-pad;
    need(size<=LIMITS.raw_bytes,"decoded byte limit");const out=new Uint8Array(size);
    const val=c=>{const v=B64.indexOf(c);need(c.length===1&&v>=0,"invalid base64 character/interior padding");return v;};
    let j=0;
    for(let i=0;i<s.length;i+=4){const a=val(s[i]),b=val(s[i+1]),last=i+4===s.length;
      out[j++]=(a<<2)|(b>>>4);
      if(last&&pad===2)need(s[i+2]==="="&&s[i+3]==="="&&(b&15)===0,"noncanonical double padding/pad bits");
      else {const c=val(s[i+2]);out[j++]=((b&15)<<4)|(c>>>2);
        if(last&&pad===1)need(s[i+3]==="="&&(c&3)===0,"noncanonical single padding/pad bits");
        else out[j++]=((c&3)<<6)|val(s[i+3]);}}
    need(j===size,"base64 size mismatch");return out;
  }

  function padded(chunks) {
    let n=0;for(const a of chunks){byteInput(a);n+=a.length;}
    need(Number.isSafeInteger(n)&&n<=LIMITS.logical_record_bytes+64,"internal hash length bound");
    const size=Math.ceil((n+9)/64)*64,out=new Uint8Array(size);let p=0;
    for(const a of chunks){out.set(a,p);p+=a.length;}out[n]=0x80;
    const high=Math.floor(n/0x20000000),low=(n*8)>>>0;
    for(let i=0;i<4;i++){out[size-8+i]=(high>>>(24-8*i))&255;out[size-4+i]=(low>>>(24-8*i))&255;}return out;
  }
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  const ror=(x,n)=>(x>>>n)|(x<<(32-n));
  const hex=words=>words.map(w=>(w>>>0).toString(16).padStart(8,"0")).join("");
  function sha1Internal(chunks) {
    const data=padded(chunks),H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],w=new Array(80);
    for(let p=0;p<data.length;p+=64){
      for(let i=0;i<16;i++)w[i]=((data[p+4*i]<<24)|(data[p+4*i+1]<<16)|(data[p+4*i+2]<<8)|data[p+4*i+3])>>>0;
      for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
      let [a,b,c,d,e]=H;
      for(let i=0;i<80;i++){
        const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
        const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
        const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
      }
      const state=[a,b,c,d,e];for(let i=0;i<5;i++)H[i]=(H[i]+state[i])>>>0;
    }return hex(H);
  }
  const K=[
    0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
    0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
    0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
    0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
    0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
    0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
    0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
    0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  function sha256Internal(chunks) {
    const data=padded(chunks),H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],w=new Array(64);
    for(let p=0;p<data.length;p+=64){
      for(let i=0;i<16;i++)w[i]=((data[p+4*i]<<24)|(data[p+4*i+1]<<16)|(data[p+4*i+2]<<8)|data[p+4*i+3])>>>0;
      for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=ror(x,7)^ror(x,18)^(x>>>3),s1=ror(y,17)^ror(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;}
      let [a,b,c,d,e,f,g,h]=H;
      for(let i=0;i<64;i++){
        const S1=ror(e,6)^ror(e,11)^ror(e,25),ch=(e&f)^(~e&g),t1=(h+S1+ch+K[i]+w[i])>>>0;
        const S0=ror(a,2)^ror(a,13)^ror(a,22),maj=(a&b)^(a&c)^(b&c),t2=(S0+maj)>>>0;
        h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
      }
      const state=[a,b,c,d,e,f,g,h];for(let i=0;i<8;i++)H[i]=(H[i]+state[i])>>>0;
    }return hex(H);
  }
  function sha1Bytes(a){return sha1Internal([byteInput(a)]);}
  function sha256Bytes(a){return sha256Internal([byteInput(a)]);}
  function gitBlobSha1(a){byteInput(a);return sha1Internal([asciiBytes("blob "+a.length+"\0"),a]);}
  function rawIdentity(a){byteInput(a);return {bytes:a.length,computed_git_blob:gitBlobSha1(a),sha256:sha256Bytes(a)};}
  function asciiIdentity(s){return rawIdentity(asciiBytes(s));}
  function assertIdentity(actual,expected,label="identity"){
    need(expected&&typeof expected==="object"&&!Array.isArray(expected),label+" expected record");
    need(own(expected,"bytes")&&Number.isSafeInteger(expected.bytes)&&expected.bytes>=0,label+" exact byte length");
    need(own(expected,"computed_git_blob")&&typeof expected.computed_git_blob==="string"&&/^[0-9a-f]{40}$/.test(expected.computed_git_blob),label+" Git SHA1 shape");
    need(own(expected,"sha256")&&typeof expected.sha256==="string"&&/^[0-9a-f]{64}$/.test(expected.sha256),label+" SHA256 shape");
    need(actual.bytes===expected.bytes&&actual.computed_git_blob===expected.computed_git_blob&&actual.sha256===expected.sha256,label+" bytes/hash mismatch");
    return true;
  }

  const NUMBER_TAG="$p196_json_number";
  function scanJSON(text) {
    need(typeof text==="string"&&text.length<=LIMITS.json_code_units,"JSON text limit/type");
    let p=0,nodes=0,maxDepth=0;const numbers=[];
    const ws=()=>{while(p<text.length&&/[ \t\r\n]/.test(text[p]))p++;};
    const str=()=>{
      need(text[p]==='"',"JSON string expected");const start=p++;
      while(p<text.length){
        const c=text.charCodeAt(p++);
        if(c===34)return JSON.parse(text.slice(start,p));
        need(c>=32,"unescaped JSON control character");
        if(c===92){need(p<text.length,"truncated JSON escape");const e=text[p++];
          if(e==="u"){need(/^[0-9a-fA-F]{4}$/.test(text.slice(p,p+4)),"invalid JSON Unicode escape");p+=4;}
          else need('"\\/bfnrt'.includes(e),"invalid JSON escape");}
      }fail("unterminated JSON string");
    };
    function value(path,depth){
      need(depth<=LIMITS.json_depth,"JSON nesting limit");maxDepth=Math.max(maxDepth,depth);
      need(++nodes<=LIMITS.json_nodes,"JSON node limit");ws();const c=text[p];
      if(c==="{"){
        p++;ws();const keys=new Set();if(text[p]==="}"){p++;return;}
        for(;;){ws();const key=str();need(key!==NUMBER_TAG,"reserved lossless number tag in source JSON");need(!keys.has(key),"duplicate JSON object key");keys.add(key);
          ws();need(text[p++]===":","JSON colon expected");value(path.concat(key),depth+1);ws();
          if(text[p]==="}"){p++;return;}need(text[p++]===",","JSON object comma expected");}
      } else if(c==="["){
        p++;ws();if(text[p]==="]"){p++;return;}let i=0;
        for(;;){value(path.concat(i++),depth+1);ws();if(text[p]==="]"){p++;return;}need(text[p++]===",","JSON array comma expected");}
      } else if(c==='"')str();
      else if(text.startsWith("true",p))p+=4;
      else if(text.startsWith("false",p))p+=5;
      else if(text.startsWith("null",p))p+=4;
      else {
        const m=/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/.exec(text.slice(p));
        need(!!m,"JSON value expected");const token=m[0];p+=token.length;
        need(token.length<=LIMITS.number_token_code_units,"JSON number token limit");
        need(numbers.length<LIMITS.number_tokens,"JSON number-token count limit");
        numbers.push({path:path.slice(),source:token});
      }
    }
    value([],0);ws();need(p===text.length,"trailing or invalid JSON syntax");
    return {numbers,nodes,max_depth:maxDepth};
  }
  function numberKind(source) {
    if(source==="-0")return "negative-zero";
    if(!/^-?(?:0|[1-9][0-9]*)$/.test(source))return "decimal-or-exponent";
    const magnitude=source[0]==="-"?source.slice(1):source;
    return magnitude.length>16||(magnitude.length===16&&magnitude>"9007199254740991")?"unsafe-integer":"safe-integer";
  }
  function parseLosslessJSON(text) {
    utf8Encode(text,LIMITS.logical_record_bytes);
    const scanned=scanJSON(text);let probe;
    JSON.parse("9007199254740993",(k,v,context)=>{if(k==="")probe=context&&context.source;return v;});
    need(probe==="9007199254740993","JSON reviver context.source is required");
    const issued=new Map();
    const value=JSON.parse(text,(key,v,context)=>{
      if(typeof v!=="number")return v;
      need(context&&typeof context.source==="string","missing numeric source token");
      const source=context.source,kind=numberKind(source);
      if(kind==="safe-integer"){need(Number.isSafeInteger(v),"safe integer conversion mismatch");return v;}
      const tagged=Object.freeze({[NUMBER_TAG]:kind,source});issued.set(tagged,{kind,source});return tagged;
    });
    const tokenRecords=[];
    for(const token of scanned.numbers){
      let leaf=value;for(const part of token.path){need(leaf!==null&&typeof leaf==="object"&&own(leaf,part),"numeric path mismatch");leaf=leaf[part];}
      const kind=numberKind(token.source);
      if(kind==="safe-integer")need(typeof leaf==="number"&&Number.isSafeInteger(leaf)&&leaf===Number(token.source),"safe integer token mismatch");
      else {const tag=issued.get(leaf);need(tag&&tag.source===token.source&&tag.kind===kind,"lossless numeric tag mismatch");}
      tokenRecords.push({path:token.path,source:token.source,kind,tagged:kind!=="safe-integer"});
    }
    need(issued.size===tokenRecords.filter(t=>t.tagged).length,"lossless numeric tag count mismatch");
    return {schema:"p196-lossless-json-analysis-v1",source_text:text,value,number_tokens:tokenRecords,
      statistics:{nodes:scanned.nodes,max_depth:scanned.max_depth,number_tokens:tokenRecords.length,
        tagged_numbers:issued.size},number_tag:NUMBER_TAG};
  }
  function equalLosslessValues(a,b) {
    const stack=[[a,b,0]];let nodes=0;
    while(stack.length){
      const [x,y,depth]=stack.pop();need(depth<=LIMITS.comparison_depth&&++nodes<=LIMITS.comparison_nodes,"comparison limit");
      if(typeof x!==typeof y)return false;
      if(x===null||y===null){if(x!==y)return false;continue;}
      if(typeof x!=="object"){need(["string","boolean","number"].includes(typeof x),"non-JSON comparison value");
        if(typeof x==="number")need(Number.isSafeInteger(x)&&Number.isSafeInteger(y)&&!Object.is(x,-0)&&!Object.is(y,-0),"untagged non-safe numeric comparison");
        if(!Object.is(x,y))return false;continue;}
      need([Object.prototype,null].includes(Object.getPrototypeOf(x))||Array.isArray(x),"non-JSON object comparison");
      need([Object.prototype,null].includes(Object.getPrototypeOf(y))||Array.isArray(y),"non-JSON object comparison");
      if(Array.isArray(x)!==Array.isArray(y))return false;
      if(Array.isArray(x)){if(x.length!==y.length)return false;for(let i=0;i<x.length;i++)stack.push([x[i],y[i],depth+1]);}
      else {const kx=Object.keys(x).sort(),ky=Object.keys(y).sort();if(kx.length!==ky.length||kx.some((k,i)=>k!==ky[i]))return false;
        for(const k of kx)stack.push([x[k],y[k],depth+1]);}
    }return true;
  }

  function verifyASCIIRecord(text,expected) {
    const actual=asciiIdentity(text);assertIdentity(actual,expected,"ASCII record");
    return {ascii_identity:actual,text};
  }
  function verifyBase64Transport(text,expectedASCII,expectedRaw) {
    const ascii=asciiIdentity(text);assertIdentity(ascii,expectedASCII,"base64 ASCII transport");
    const raw=decodeCanonicalBase64(text),identity=rawIdentity(raw);
    assertIdentity(identity,expectedRaw,"decoded raw payload");
    need(encodeCanonicalBase64(raw)===text,"base64 canonical roundtrip differs");
    return {ascii_identity:ascii,raw_identity:identity,raw_bytes:raw};
  }
  function verifyChunk(text,chunk) {
    need(chunk&&typeof chunk==="object"&&!Array.isArray(chunk),"chunk record required");
    need(chunk.transport_encoding==="base64_text","chunk transport encoding");
    need(Number.isSafeInteger(chunk.raw_offset)&&chunk.raw_offset>=0,"chunk offset");
    const result=verifyBase64Transport(text,
      {bytes:chunk.transport_bytes,computed_git_blob:chunk.transport_git_blob,sha256:chunk.transport_sha256},
      {bytes:chunk.bytes,computed_git_blob:chunk.computed_git_blob,sha256:chunk.sha256});
    return {raw_offset:chunk.raw_offset,...result};
  }
  function assembleVerifiedFile(file,transports) {
    need(file&&typeof file==="object"&&!Array.isArray(file),"file record required");
    need(typeof file.path==="string","file path label required");
    need(Number.isSafeInteger(file.bytes)&&file.bytes>=0&&file.bytes<=LIMITS.raw_bytes,"file byte bound");
    need(Array.isArray(file.chunks)&&Array.isArray(transports)&&file.chunks.length===transports.length,"chunk list/count");
    need(file.bytes>0?file.chunks.length>0:file.chunks.length===0,"canonical empty-file chunk list");
    const raw=new Uint8Array(file.bytes),checked=[];let offset=0;
    for(let i=0;i<file.chunks.length;i++){
      const chunk=file.chunks[i];need(Number.isSafeInteger(chunk.bytes)&&chunk.bytes>0,"nonpositive chunk");
      need(chunk.raw_offset===offset&&offset+chunk.bytes<=file.bytes,"chunk gap/overlap/order/size");
      const result=verifyChunk(transports[i],chunk);raw.set(result.raw_bytes,offset);
      checked.push({raw_offset:offset,ascii_identity:result.ascii_identity,raw_identity:result.raw_identity});
      offset+=result.raw_bytes.length;
    }
    need(offset===file.bytes,"incomplete assembled file");
    const identity=rawIdentity(raw);assertIdentity(identity,file,"complete assembled file");
    return {path:file.path,raw_bytes:raw,raw_identity:identity,chunks:checked};
  }
  function verifyUtf8RoundTrip(raw) {
    byteInput(raw,LIMITS.raw_bytes);const text=utf8Decode(raw);
    need(equalBytes(utf8Encode(text),raw),"UTF-8 roundtrip differs");
    return {text,raw_identity:rawIdentity(raw),utf8_roundtrip:true};
  }
  function assembleVerifiedRecord(member,physicalFiles) {
    need(member&&typeof member==="object"&&!Array.isArray(member),"logical member record required");
    need(typeof member.original_member==="string"&&member.original_member.length>0,"original member label required");
    need(Number.isSafeInteger(member.bytes)&&member.bytes>=0&&member.bytes<=LIMITS.logical_record_bytes,"logical record byte bound");
    need(Array.isArray(member.parts)&&Array.isArray(physicalFiles)&&member.parts.length===physicalFiles.length&&member.parts.length<=LIMITS.logical_parts,"logical part list/count/bound");
    need(member.bytes>0?member.parts.length>0:member.parts.length===0,"canonical empty logical record");
    const raw=new Uint8Array(member.bytes),checked=[],seen=new Set();let offset=0;
    for(let i=0;i<member.parts.length;i++){
      const part=member.parts[i],physical=physicalFiles[i];
      need(part&&typeof part==="object"&&!Array.isArray(part),"logical part metadata");
      need(typeof part.path==="string"&&part.path.length>0&&!seen.has(part.path),"logical part path/uniqueness");
      seen.add(part.path);
      need(Number.isSafeInteger(part.offset)&&part.offset===offset,"logical part gap/overlap/order");
      need(Number.isSafeInteger(part.bytes)&&part.bytes>0&&part.bytes<=LIMITS.raw_bytes&&offset+part.bytes<=member.bytes,"logical part byte bound");
      need(physical&&typeof physical==="object"&&!Array.isArray(physical)&&physical.path===part.path,"physical part path/order");
      const bytes=byteInput(physical.raw_bytes,LIMITS.raw_bytes),identity=rawIdentity(bytes);
      assertIdentity(identity,part,"physical part of original record");
      raw.set(bytes,offset);checked.push({path:part.path,offset,raw_identity:identity});
      offset+=bytes.length;
    }
    need(offset===raw.length,"incomplete original logical record");
    const identity=rawIdentity(raw);assertIdentity(identity,member,"complete original logical record");
    return {original_member:member.original_member,raw_bytes:raw,raw_identity:identity,physical_parts:checked};
  }
  function analyzeVerifiedJSONRecord(member,physicalFiles) {
    const assembled=assembleVerifiedRecord(member,physicalFiles),text=utf8Decode(assembled.raw_bytes);
    return {schema:"p196-verified-lossless-json-record-v1",original_member:assembled.original_member,
      raw_identity:assembled.raw_identity,physical_part_identities:assembled.physical_parts,
      utf8_roundtrip:true,json:parseLosslessJSON(text),
      scope:"Externally pinned complete-record identity and lossless JSON only; no original proof or mathematical acceptance."};
  }
  function analyzeVerifiedJSONFile(file,transports) {
    const assembled=assembleVerifiedFile(file,transports);
    const decoded=verifyUtf8RoundTrip(assembled.raw_bytes);
    return {schema:"p196-verified-lossless-json-file-v1",path:file.path,
      raw_identity:assembled.raw_identity,chunk_identities:assembled.chunks,
      utf8_roundtrip:true,json:parseLosslessJSON(decoded.text),
      scope:"Byte identity and lossless JSON analysis only; no mathematical acceptance."};
  }
  return Object.freeze({LIMITS,NUMBER_TAG,equalBytes,asciiBytes,utf8Encode,utf8Decode,
    encodeCanonicalBase64,decodeCanonicalBase64,sha1Bytes,sha256Bytes,gitBlobSha1,
    rawIdentity,asciiIdentity,assertIdentity,parseLosslessJSON,equalLosslessValues,
    verifyASCIIRecord,verifyBase64Transport,verifyChunk,assembleVerifiedFile,
    verifyUtf8RoundTrip,analyzeVerifiedJSONFile,assembleVerifiedRecord,analyzeVerifiedJSONRecord});
})();



function next9Canonical(v) {
  if (v === null || typeof v !== "object") return JSON.stringify(v);
  if (Array.isArray(v)) return "[" + v.map(next9Canonical).join(",") + "]";
  return "{" + Object.keys(v).sort().map(k => JSON.stringify(k) + ":" + next9Canonical(v[k])).join(",") + "}";
}
function next9Equal(a,b) { return next9Canonical(a) === next9Canonical(b); }
function next9Record(s) {
  if (typeof s === "object" && s && s.__observed_byte_record) return s.__observed_byte_record;
  if (typeof s !== "string") throw Error("Exact raw text or explicitly labelled observed-byte record required");
  return {bytes:utf8(s).length,sha256:sha256Text(s),computed_git_blob:gitBlob(s)};
}
function next9PythonMask(source) {
  let mask="",i=0; const stack=[]; let strings=0,comments=0;
  while(i<source.length) {
    const ch=source[i];
    if(ch==="#"){comments++;while(i<source.length&&source[i]!=="\n"){mask+=" ";i++;}continue;}
    if(ch==="'"||ch==='"') {
      const quote=ch, triple=source.slice(i,i+3)===quote.repeat(3), n=triple?3:1;
      mask+=" ".repeat(n);i+=n;strings++;let closed=false;
      while(i<source.length) {
        if(source[i]==="\\"){mask+=" ";i++;if(i<source.length){mask+=source[i]==="\n"?"\n":" ";i++;}continue;}
        if(source.slice(i,i+n)===quote.repeat(n)){mask+=" ".repeat(n);i+=n;closed=true;break;}
        if(!triple&&source[i]==="\n")throw Error("Unterminated single-line Python string");
        mask+=source[i]==="\n"?"\n":" ";i++;
      }
      if(!closed)throw Error("Unterminated Python string");continue;
    }
    if("([{".includes(ch))stack.push(ch);
    if(")]}".includes(ch)){const old=stack.pop();if(old!=="([{"[")]}".indexOf(ch)])throw Error("Unbalanced Python delimiter");}
    mask+=ch;i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  return {mask,strings,comments};
}
function next9Function(source,name) {
  const marker="def "+name+"(";let at=source.indexOf(marker);
  if(at<0||(at>0&&source[at-1]!=="\n"))throw Error("Missing ordinary function "+name);
  let end=source.length;
  const rest=source.slice(at+marker.length),m=/\n(?:def |if __name__)/.exec(rest);
  if(m)end=at+marker.length+m.index;
  return source.slice(at,end).trimEnd();
}
function next9SplitTop(source,separator=",") {
  const mask=next9PythonMask(source).mask;let level=0,start=0;const rows=[];
  for(let i=0;i<mask.length;i++){const ch=mask[i];if("([{".includes(ch))level++;else if(")]}".includes(ch))level--;else if(ch===separator&&level===0){rows.push(source.slice(start,i).trim());start=i+1;}}
  rows.push(source.slice(start).trim());return rows.filter(Boolean);
}
function next9Dictionary(source,marker) {
  const at=source.indexOf(marker);if(at<0)throw Error("Missing dictionary marker "+marker);
  const start=source.indexOf("{",at+marker.length-1),mask=next9PythonMask(source).mask;
  let level=0,end=-1;for(let i=start;i<mask.length;i++){if(mask[i]==="{")level++;if(mask[i]==="}"&&--level===0){end=i;break;}}
  if(start<0||end<0)throw Error("Unclosed dictionary "+marker);
  const entries=next9SplitTop(source.slice(start+1,end)),fields={};
  for(const part of entries){const row=/^"([^"]+)"\s*:\s*([\s\S]+)$/.exec(part);if(!row||Object.prototype.hasOwnProperty.call(fields,row[1]))throw Error("Nonliteral or duplicate dictionary key");fields[row[1]]=row[2];}
  return {fields,raw:source.slice(start,end+1),start,end};
}
function next9DataExpression(expr,env) {
  if(expr==="{name: record(data) for name, data in install.items()}")
    return Object.fromEntries(Object.entries(env.install).map(([name,data])=>[name,next9Record(data)]));
  if(/^\{name: record\(regular_bytes\(root, name, canonical\["final_fingerprints"\]\[name\]\["bytes"\]\)\)\s+for name in APPLICATION_FRESH_PRODUCT_PATHS\}$/.test(expr))
    return Object.fromEntries(env.APPLICATION_FRESH_PRODUCT_PATHS.map(name=>[name,next9Record(env.regular_bytes(env.root,name,env.canonical.final_fingerprints[name].bytes))]));
  let js=expr.replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null");
  js=js.replace(/"\s*\n\s*"/g,'" + "');
  const scope={...env,copy:{deepcopy:x=>x},list:x=>Array.from(x),record:next9Record};
  return new Function(...Object.keys(scope),"return ("+js+");")(...Object.values(scope));
}
function next9Resolve(value,path) {
  let v=value;for(const key of path){if(v===null||typeof v!=="object"||!Object.prototype.hasOwnProperty.call(v,key))return {present:false};v=v[key];}return {present:true,value:v};
}
function next9PythonJson(value) {
  if(value===null||typeof value!=="object")return JSON.stringify(value);
  if(Array.isArray(value))return "["+value.map(next9PythonJson).join(", ")+"]";
  return "{"+Object.keys(value).sort().map(k=>JSON.stringify(k)+": "+next9PythonJson(value[k])).join(", ")+"}";
}
function next9ApplyStage(body,s,pool,reverse) {
  const old=s.before_ref!==undefined?pool[s.before_ref]:s.old,newText=s.after_ref!==undefined?pool[s.after_ref]:s.new;
  if(typeof old!=="string"||typeof newText!=="string")throw Error("Incomplete literal inverse");
  const positions=s.positions||[s.offset_utf16],from=reverse?newText:old,to=reverse?old:newText;
  const offsets=reverse?positions.map((p,i)=>p+i*(newText.length-old.length)):positions;
  let result=body;
  for(let i=offsets.length-1;i>=0;i--){const p=offsets[i];if(!Number.isInteger(p)||result.slice(p,p+from.length)!==from)throw Error("Exact positioned span mismatch");result=result.slice(0,p)+to+result.slice(p+from.length);}
  return result;
}

function verifyNextNineNativeSource(input) {
  const checks=[];
  function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(id);}
  function eq(id,a,b){check(id,next9Equal(a,b));}
  function has(id,source,literal){check(id,source.includes(literal));}
  try {
    check("input.schema",input.schema==="p196-next9-complete-source-author-input-v1");
    check("input.operations.zero",Object.values(input.operations).every(x=>x===0));
    check("input.current.unbound",input.current.base_commit===null&&input.current.run_id===null&&input.current.acceptance===null&&input.current.ready===false);
    const inverse=JSON.parse(input.inverse_raw),pool={...inverse.source_pool,...input.extra_source_pool};
    eq("inverse.identity",gitBlob(input.inverse_raw),"5b0bb2977b2e676fafec78b1e625be5c7277f5f4");
    for(const[pin,raw]of Object.entries(pool))check("source_pool."+pin,typeof raw==="string"&&gitBlob(raw)===pin);
    const files=Object.fromEntries(Object.entries(input.current_files).map(([name,row])=>[name,pool[row.body_ref]]));
    check("runtime.complete20",Object.keys(files).length===20&&inverse.pairs.length===20);
    let stageCount=0,positionCount=0;
    for(const pair of inverse.pairs){
      const row=input.current_files[pair.filename];
      check("runtime.identity."+pair.filename,row.git_blob===pair.after_ref&&gitBlob(files[pair.filename])===row.git_blob&&utf8(files[pair.filename]).length===row.bytes&&sha256Text(files[pair.filename])===row.sha256);
      let text=pool[pair.before_ref];
      for(const s of pair.stages){check("inverse.before."+pair.filename+"."+stageCount,gitBlob(text)===s.before_file);text=next9ApplyStage(text,s,pool,false);check("inverse.after."+pair.filename+"."+stageCount,gitBlob(text)===s.after_file);stageCount++;positionCount+=(s.positions||[s.offset_utf16]).length;}
      eq("inverse.forward."+pair.filename,text,files[pair.filename]);
      for(const s of [...pair.stages].reverse())text=next9ApplyStage(text,s,pool,true);
      eq("inverse.backward."+pair.filename,text,pool[pair.before_ref]);
    }
    eq("inverse.counts",[stageCount,positionCount],[89,104]);
    let cp=0,cs=0;
    for(const row of inverse.historical_component_derivations){
      let text=pool[row.before_ref];
      for(const s of row.stages){check("component.before."+row.kind+"."+row.name+"."+cs,gitBlob(text)===s.before_file);text=next9ApplyStage(text,s,pool,false);check("component.after."+row.kind+"."+row.name+"."+cs,gitBlob(text)===s.after_file);cp+=s.positions.length;cs++;}
      eq("component.forward."+row.kind+"."+row.name,text,pool[row.after_ref]);
      for(const s of [...row.stages].reverse())text=next9ApplyStage(text,s,pool,true);
      eq("component.backward."+row.kind+"."+row.name,text,pool[row.before_ref]);
    }
    eq("component.counts",[inverse.historical_component_derivations.length,cs,cp],[35,63,72]);
    const masks={};
    for(const[name,source]of Object.entries(files))if(name.endsWith(".py")){masks[name]=next9PythonMask(source).mask;check("python.lexical."+name,masks[name].length===source.length);}
    eq("python.lexical.count",Object.keys(masks).length,14);
    const parseData=source=>{const marker="_DATA = json.loads(r'''",start=source.indexOf(marker);check("data.literal.delimiter."+gitBlob(source),start>=0&&source.indexOf(marker,start+1)<0);return JSON.parse(source.slice(start+marker.length,source.indexOf("''')",start+marker.length)));};
    const T=parseData(files["target_constants.py"]),P=parseData(files["producer_target_constants.py"]);
    const F=JSON.parse(files["future-parent.json"]),M=JSON.parse(files["candidate-inputs.json"]),closure=JSON.parse(input.read_closure_raw);
    const core=files["restore_inputs.py"],semantic=files["original_parent_authority.py"],archive=files["parent_archive.py"],guard=files["future_parent_guard.py"],fetch=files["fetch_parent.py"],collector=files["collect_evidence.py"],workflow=files["workflow.yml"];
    const hm=core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/);check("core.helper.literal",!!hm);
    const helpers=JSON.parse(hm[1]);check("core.helpers17",Object.keys(helpers).length===17);
    for(const[name,pin]of Object.entries(helpers))eq("core.helper."+name,pin,input.current_files[name].git_blob);
    const wpm=workflow.match(/          pins = (\{[\s\S]*?\n          \})\n          for name/);check("workflow.pin.literal",!!wpm);
    const wp=JSON.parse(wpm[1]);eq("workflow.exact18pins",wp,{...helpers,"restore_inputs.py":input.current_files["restore_inputs.py"].git_blob});
    check("core.obsolete.loaders.removed",!core.includes('_load_local("original285_authority.py"')&&!core.includes('_load_local("fetch_original285.py"'));
    for(const match of core.matchAll(/_load_local\("([^"]+)"/g))check("core.current.loader."+match[1],Object.prototype.hasOwnProperty.call(helpers,match[1]));
    check("core.current.loader.order",core.indexOf('def _load_local(')<core.indexOf('a = _load_local("original_parent_authority.py"'));
    const chain=[
      ["future_parent_guard.py",'SPEC_BLOB = "',"future-parent.json"],
      ["parent_archive.py",'GUARD_BLOB = "',"future_parent_guard.py"],
      ["fetch_parent.py",'AUTHORITY_BLOB = "',"original_parent_authority.py"],
      ["collect_evidence.py",'ARCHIVE_READER_BLOB = "',"parent_archive.py"],
      ["producer_receipt_shapes.py",'INPUTS_BLOB = "',"input_primitives.py"],
      ["producer_receipt_shapes.py",'PRODUCER_CONSTANTS_BLOB = "',"producer_target_constants.py"]
    ];
    for(const[file,start,dependency]of chain)has("pin_chain."+file+"."+dependency,files[file],start+input.current_files[dependency].git_blob+'"');
    const semanticPins=JSON.parse(semantic.match(/PINS = (\{[\s\S]*?\n\})/)[1].replace(/,\s*\}/, "}"));
    for(const[name,pin]of Object.entries(semanticPins))eq("semantic.dependency."+name,pin,input.current_files[name].git_blob);
    eq("semantic.dependencies3",Object.keys(semanticPins).length,3);
    const manifestFields=[...files["manifest_contract.py"].matchAll(/^        "([^"]+)": copy\.deepcopy\((.*)\),$/gm)].map(m=>[m[1],m[2]]);
    eq("manifest.full70",manifestFields.length,70);
    const reconstructed={};
    for(const[key,expr]of manifestFields)reconstructed[key]=next9DataExpression(expr,{t:T,parent_spec:F,base_commit:null,restorer_blob:input.current_files["restore_inputs.py"].git_blob,helper_blobs:helpers});
    eq("manifest.complete.constructor",M,reconstructed);
    check("manifest.current.null",M.base_commit===null&&M.current_runtime_authority.ready===false&&M.current_runtime_authority.receipt===null);
    eq("manifest.scope",[M.expected_new_modules,M.expected_new_builds,M.expected_first_replays,M.expected_full_endpoints,M.expected_explicit_arguments,M.expected_retained_modules,M.expected_retained_products,M.expected_final_products],[9,9,9,10,143,37,259,322]);
    eq("manifest.module.closures",[M.expected_imported_modules,M.expected_mathematical_source_closure,M.expected_custody_source_graph],[30,39,46]);
    check("manifest.no.cache.or.old.reexecution",M.compiled_cache_admission_allowed===false&&M.original_proof_reexecution_allowed===false&&M.historical_semantic_controller_calls===0);
    const fresh=T.APPLICATION_MODULES,parents=T.EXPECTED_PARENT_MODULES;
    check("scope.distinct9and37",fresh.length===9&&new Set(fresh).size===9&&parents.length===37&&new Set(parents).size===37&&fresh.every(m=>!parents.includes(m)));
    eq("scope.full10and143",[T.APPLICATION_AUDITS.length,Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)],[10,143]);
    eq("scope.explicit.arities",T.APPLICATION_AUDITS.map(e=>T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[10,9,13,24,13,24,13,11,13,13]);
    check("scope.no.current.authority.in.constants",T.CURRENT_BASE_COMMIT===null&&T.CURRENT_SOURCE_COMMIT===null&&T.PARENT_ACCEPTED_KEYS===null&&T.PARENT_GENUINE_LEDGER===null&&T.PARENT_PRODUCT_RECORDS===null);
    eq("scope.original.review",[T.SOURCE_ASSEMBLY_INDEX,T.SOURCE_ASSEMBLY_PEER],[input.source_scope.author_index,input.source_scope.independent_index]);
    check("scope.original.index.bytes",gitBlob(pool[input.source_scope.author_index_ref])===input.source_scope.author_index&&gitBlob(pool[input.source_scope.independent_index_ref])===input.source_scope.independent_index);
    const sourceByModule=Object.fromEntries(input.mathematical_sources.map(r=>[r.module,r]));
    eq("scope.custody46",input.mathematical_sources.length,46);
    for(const row of input.mathematical_sources){
      const raw=pool[row.body_ref];check("math.source."+row.module,gitBlob(raw)===row.git_blob&&utf8(raw).length===row.bytes);
      const imports=[...raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);eq("math.imports."+row.module,imports,row.imports);
    }
    eq("scope.source.graph",input.mathematical_sources.map(({body_ref,...r})=>r),T.APPLICATION_SOURCE_GRAPH);
    const closureWalk=new Set();function visit(module){if(closureWalk.has(module))return;const row=sourceByModule[module];check("math.closure.node."+module,!!row);closureWalk.add(module);for(const dep of row.imports)if(dep.startsWith("P196."))visit(dep);}
    fresh.forEach(visit);
    eq("scope.reachable39",closureWalk.size,39);eq("scope.reachable.imports30",[...closureWalk].filter(m=>!fresh.includes(m)).length,30);
    for(const endpoint of T.APPLICATION_AUDITS){
      const module=endpoint.slice(0,endpoint.lastIndexOf(".")),raw=pool[sourceByModule[module].body_ref];
      const literal=T.APPLICATION_PUBLIC_TYPES[endpoint]+T.APPLICATION_SOURCE_DELIMITERS[endpoint];
      eq("math.complete.header."+endpoint,raw.split(literal).length-1,1);
      check("math.complete.result."+endpoint,T.APPLICATION_PUBLIC_TYPES[endpoint].includes(T.APPLICATION_RESULT_TYPES[endpoint]));
    }
    eq("math.audit.files",input.imported_audits.length,9);
    for(const row of input.imported_audits){
      const raw=pool[row.body_ref];check("math.audit.identity."+row.module,gitBlob(raw)===row.git_blob&&utf8(raw).length===row.bytes);
      eq("math.audit.examples."+row.module,[...raw.matchAll(/^example\b/gm)].length,row.endpoints.length);
      for(let j=0;j<row.endpoints.length;j++){const ep=row.endpoints[j],header=T.APPLICATION_PUBLIC_TYPES[ep].replace(/^theorem\s+[A-Za-z0-9_]+/,"example");eq("math.audit.full.header."+ep,row.full_example_headers[j],header);eq("math.audit.unique."+ep,raw.split(header+row.proof_delimiters[j]).length-1,1);eq("math.audit.arity."+ep,row.explicit_arguments[j],T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[ep]);}
    }
    const registry=JSON.parse(files["Registry.json"]);eq("registry.only.current.project",Object.keys(registry),[T.APPLICATION_PROJECT]);const entry=registry[T.APPLICATION_PROJECT];
    eq("registry.ordered.modules",entry.modules,fresh);eq("registry.ordered.roots",entry.roots,fresh);eq("registry.complete.endpoints",entry.endpoints,T.APPLICATION_AUDITS);
    for(const endpoint of T.APPLICATION_AUDITS)eq("registry.endpoint.owner."+endpoint,entry.endpoint_modules[endpoint],endpoint.slice(0,endpoint.lastIndexOf(".")));

    const raw={};for(const[name,row]of Object.entries(input.saved_actual291)){raw[name]=pool[row.body_ref];check("actual.saved.identity."+name,gitBlob(raw[name])===row.body_ref);if(row.record)eq("actual.saved.record."+name,next9Record(raw[name]),row.record);}
    const C=P196RawDataBytes.parseLosslessJSON(raw.canonical).value,A=P196RawDataBytes.parseLosslessJSON(raw.acceptance).value,I=P196RawDataBytes.parseLosslessJSON(raw.intake).value,Q=P196RawDataBytes.parseLosslessJSON(raw.imported).value;
    const rootAcceptance=JSON.parse(raw.root_acceptance),peerAcceptance=JSON.parse(raw.independent_acceptance),provider=JSON.parse(raw.metadata),sourceBinding=JSON.parse(raw.actual_source_binding),producerManifest=JSON.parse(raw.actual_bound_manifest);
    eq("parent.acceptance.pins",[F.parent.root_acceptance,F.parent.independent_acceptance],[input.saved_actual291.root_acceptance.body_ref,input.saved_actual291.independent_acceptance.body_ref]);
    check("parent.actual.success",F.status==="BOUND_SUCCESSFUL_RECOVERY_PARENT"&&F.parent.conclusion==="success"&&rootAcceptance.status==="LEAN_VERIFIED_WITH_COMPLETE_PUBLIC_STATEMENTS"&&peerAcceptance.verdict==="PASS"&&peerAcceptance.checks===1217);
    for(const key of ["source_commit","base_commit","run_id","job_id","attempt"]){eq("parent.root."+key,F.parent[key],rootAcceptance[key]);eq("parent.peer."+key,F.parent[key],peerAcceptance[key]);eq("parent.source_binding."+key,F.parent[key],sourceBinding[key]);}
    eq("parent.source.tree",F.parent.tree,sourceBinding.tree);
    eq("parent.actual.bound.manifest",F.raw_members.bound_manifest.record,next9Record(raw.actual_bound_manifest));
    const nullManifest=JSON.parse(files["producer_manifest.template.json"]);check("parent.original.template.NULL",nullManifest.base_commit===null&&Object.keys(nullManifest).length===78);
    eq("parent.only.base.binding",producerManifest,{...nullManifest,base_commit:F.parent.base_commit});
    const artifact=provider.artifacts[0];
    check("parent.provider.one",provider.artifacts.length===1&&artifact.expired===false&&provider.run_id===F.parent.run_id&&artifact.workflow_run.head_sha===F.parent.source_commit);
    eq("parent.provider.artifact",F.parent.artifact,{id:artifact.id,name:artifact.name,bytes:artifact.size_in_bytes,sha256:artifact.digest.slice(7),api_url:artifact.url,archive_download_url:artifact.archive_download_url});
    const observedBinding={...peerAcceptance.current_artifact.binding};delete observedBinding.raw_body_available_to_reviewer;
    eq("parent.binding.record",F.parent.binding,observedBinding);eq("parent.exact.member.counts",[F.parent.payload_files,F.parent.zip_files],[459,460]);
    check("parent.binding.body.unobserved",peerAcceptance.current_artifact.binding.raw_body_available_to_reviewer===false&&F.current.base_commit===null&&F.current.ready===false);
    const primary={canonical_report:"canonical",acceptance:"acceptance",intake:"intake",full_imported:"imported",canonical_log:"canonical_log"};
    for(const[role,name]of Object.entries(primary))eq("parent.raw.role."+role,F.raw_members[role].record,next9Record(raw[name]));
    eq("parent.after.reference",F.raw_members.after.record,A.after);
    eq("parent.full_imported.reference",F.raw_members.full_imported.record,A.full_imported_audits);
    eq("parent.intake.reference",F.raw_members.intake.record,A.intake);
    eq("parent.current.entire.ledger.identity",F.raw_members.ledger.record,A.current_ledger);
    check("parent.raw.ledger.visibility",F.measured_parent_authority.ledger_keys===null&&F.measured_parent_authority.all259_product_fingerprints===null&&F.raw_members.preparation.record===null);
    eq("parent.compiler.references",F.measured_parent_authority.compiler_records,A.compiler_observations);
    for(const[phase,rows]of Object.entries(A.compiler_observations))for(const part of ["receipt","stdout","stderr"])eq("parent.compiler."+phase+"."+part,F.raw_members["compiler_"+phase+"_"+part].record,rows[part]);
    eq("parent.download.reference",F.raw_members.download.record,I.acquisition.download_receipt);eq("parent.selection.reference",F.raw_members.selection.record,I.acquisition.selection_receipt);
    eq("parent.retained285.identity",F.retained_inner.record,I.acquisition.archive);
    const unionKeys={...A.retained_accepted_keys,...A.accepted_module_keys};
    eq("parent.37.keys",F.measured_parent_authority.accepted_module_keys,unionKeys);
    eq("parent.15.retained.keys",A.retained_accepted_keys,T.HISTORICAL_ACCEPTED15_KEYS);
    eq("parent.22.FIRST.keys",C.phases.kernel_replay.accepted_module_keys,A.accepted_module_keys);
    eq("parent.21.cache.same.objects",I.compiled_only_module_keys,A.prior_compiled_only_module_keys);
    for(const[module,key]of Object.entries(I.compiled_only_module_keys))eq("parent.cache.to.FIRST."+module,key,A.accepted_module_keys[module]);
    const products={...I.installed_original_product_records};let overlaps=0;
    for(const[name,row]of Object.entries(A.fresh_product_records)){if(products[name]){eq("parent.overlap."+name,products[name],row);overlaps++;}products[name]=row;}
    eq("parent.product.counts",[Object.keys(I.installed_original_product_records).length,Object.keys(A.fresh_product_records).length,overlaps,Object.keys(products).length],[252,154,147,259]);
    eq("parent.259.observed.records",products,F.measured_parent_authority.accepted_product_records);
    eq("parent.259.expected.paths",Object.keys(products).sort(),T.EXPECTED_PARENT_PRODUCTS.slice().sort());
    for(const[name,row]of Object.entries(products)){const fp=A.all259_product_fingerprints[name];check("parent.fingerprint.bytes."+name,fp.bytes===row.bytes&&fp.size===row.bytes&&fp.sha256===row.sha256);check("parent.fingerprint.lossless."+name,fp.mtime_ns&&fp.mtime_ns.$p196_json_number==="unsafe-integer"&&fp.ctime_ns&&fp.ctime_ns.$p196_json_number==="unsafe-integer");}
    for(const[name,row]of Object.entries(I.installed_dependency_fingerprints))eq("parent.preserved252."+name,row,A.all259_product_fingerprints[name]);
    eq("parent.imported.before.final259",Q.all259_product_fingerprints_before,A.all259_product_fingerprints);
    eq("parent.imported.after.final259",Q.all259_product_fingerprints_after,A.all259_product_fingerprints);
    eq("parent.imported.genuine.ledger.before",Q.ledger_before,A.current_ledger);eq("parent.imported.genuine.ledger.after",Q.ledger_after,A.current_ledger);
    check("parent.ledger.Foundation.absent",A.foundation_key_present_in_current_ledger===false&&I.foundation_key_present_in_genuine_ledger===false&&!!unionKeys[T.FOUNDATION]);
    eq("parent.historical.11937",I.genuine_original279_ledger,F.expected_producer.original279_pre_first_ledger);
    eq("parent.current.15176",A.current_ledger.bytes,15176);eq("parent.historical.11937.bytes",I.genuine_original279_ledger.bytes,11937);
    eq("parent.canonical.source",[C.source_commit,C.base,C.status,C.mode,C.toolchain,C.compiler_version],[F.parent.source_commit,F.parent.base_commit,"passed","changed",T.TOOLCHAIN,T.COMPILER_VERSION]);
    eq("parent.canonical.requested22",C.requested_build_modules,P.APPLICATION_MODULES.slice().sort());
    eq("parent.canonical.FIRST22",[C.phases.kernel_replay.module_count,C.phases.kernel_replay.requested_replay_count,C.phases.kernel_replay.accepted_unchanged_count,C.phases.kernel_replay.incomplete_count],[22,22,0,0]);
    for(const phase of ["rules","build","kernel_replay","axioms"])eq("parent.canonical.phase."+phase,C.phases[phase].status,"passed");
    eq("parent.canonical.full24",C.phases.axioms.endpoint_entries_checked,24);
    const project=F.expected_producer.project;
    eq("parent.canonical.projects",C.requested_audit_projects,[project]);eq("parent.canonical.endpoints",C.endpoint_audits[project].requested,P.APPLICATION_AUDITS);
    for(const endpoint of P.APPLICATION_AUDITS)check("parent.canonical.axioms."+endpoint,C.endpoint_audits[project].observed_axioms[endpoint].every(a=>T.AXIOMS.includes(a)));
    const tree=sha256Text(next9PythonJson({modules:C.source_modules_sha256,registry:C.registry_sha256,toolchain:C.toolchain}));
    eq("parent.canonical.tree.digest",tree,C.source_tree_sha256);
    for(const[module,row]of Object.entries(T.EXPECTED_PARENT_SOURCE_PINS)){const body=pool[sourceByModule[module].body_ref];eq("parent.canonical.source.hash."+module,sha256Text(body),C.source_modules_sha256[module]);eq("parent.canonical.source.pin."+module,gitBlob(body),row.git_blob);}
    eq("parent.full.imported.counts",[Q.results.length,Q.full_example_count],[22,24]);
    eq("parent.full.imported.inputs",Q.inputs,P.APPLICATION_IMPORTED_AUDIT_INPUTS);
    const observedCompiles=P.APPLICATION_MODULES.filter(m=>raw.canonical_log.split("\n").some(line=>(line.includes("Built ")||line.includes("Building "))&&line.includes(m)));
    eq("parent.actual.one.build",observedCompiles,P.APPLICATION_NEW_BUILD_MODULES);
    const virtual=record=>({__observed_byte_record:record}),authority={summary:I.original_authority,keys:A.retained_accepted_keys,cache_keys:I.compiled_only_module_keys,cache_trace_records:I.compiled_only_trace_records,ledger_raw:virtual(I.genuine_original279_ledger)};
    const canonical={keys:A.accepted_module_keys,audit:C.endpoint_audits[project],ledger_raw:virtual(A.current_ledger),final_fingerprints:A.all259_product_fingerprints,report_raw:raw.canonical,log_raw:raw.canonical_log,unexpected_original_compilations:[],observed_new_compilation_modules:observedCompiles,build_authority:"ONLY7_REPAIRED_PRODUCTS_ABSENT_BEFORE_BUILD;252_ACCEPTED_AND_CACHE_PRODUCTS_PRESERVED"};
    const install={...Object.fromEntries(Object.entries(I.installed_original_product_records).map(([name,pin])=>[name,virtual(pin)])),[T.LEDGER]:virtual(I.genuine_original279_ledger)};
    let exactProductReads=0;
    const env={...P,source_commit:F.parent.source_commit,root:"AUTHENTICATED_PARENT_VIEW",manifest_raw:raw.actual_bound_manifest,manifest:producerManifest,authority,intake_raw:raw.intake,intake:I,raw:raw.intake,install,canonical,full_raw:raw.imported,compiler_captures:A.compiler_observations,old_after:I.installed_dependency_fingerprints,after_pin:A.after,AFTER_SCHEMA:"p196-corridor22-final259-preservation-v1",ACCEPTANCE_SCHEMA:"p196-corridor22-22-first-24-full-acceptance-v1",regular_bytes:(root,name,cap)=>{check("constructor.exact_product_bound."+name,root==="AUTHENTICATED_PARENT_VIEW"&&cap===products[name].bytes);exactProductReads++;return virtual(products[name]);}};
    const shapes=files["producer_receipt_shapes.py"],constructorResults={};
    for(const[name,variable,expectedCount]of [["expected_preparation","expected_preparation = ",18],["expected_after","after = ",49],["expected_acceptance","result = ",50]]){
      const dictionary=next9Dictionary(next9Function(shapes,name),variable),value={};
      eq("constructor.field.count."+name,Object.keys(dictionary.fields).length,expectedCount);
      for(const[key,expr]of Object.entries(dictionary.fields))value[key]=next9DataExpression(expr,env);
      constructorResults[name]=value;
    }
    eq("constructor.full50.actual.acceptance",constructorResults.expected_acceptance,A);
    eq("constructor.product_read.count",exactProductReads,154);
    check("constructor.large.olean.bound",products["lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapActualSource35NextGrowingOutput.olean"].bytes===4926056&&shapes.includes('canonical["final_fingerprints"][name]["bytes"]'));
    has("constructor.text.cap.unchanged",files["input_primitives.py"],"MAX_TEXT_BYTES = 4 * 1024 * 1024");

    const historicalSpec=JSON.parse(pool[input.producer_file_refs["original285-spec.json"]]);
    let staticPaths=0;
    for(const[file,source]of Object.entries(files)){
      if(!file.endsWith(".py")&&file!=="workflow.yml")continue;
      for(const[name,value]of [["SPEC",F],["P",P],["historical_spec",historicalSpec],["manifest",file==="original_parent_authority.py"||file==="producer_receipt_shapes.py"?producerManifest:M]]){
        const rx=new RegExp("\\b"+name+"((?:\\[(?:\"[^\"\\n]+\"|'[^'\\n]+')\\])+)", "g");
        const unique=new Set();
        for(const match of source.matchAll(rx)){
          const path=[...match[1].matchAll(/\["([^"]+)"\]|\['([^']+)'\]/g)].map(m=>m[1]||m[2]);
          const key=path.join(".");if(unique.has(key))continue;unique.add(key);
          check("dictionary.path."+file+"."+name+"."+key,next9Resolve(value,path).present);staticPaths++;
        }
      }
    }
    check("dictionary.path.nonempty",staticPaths>100,staticPaths);
    const currentAliases={...T,APPLICATION_ACCEPTED_MODULES:T.EXPECTED_PARENT_MODULES,APPLICATION_ACCEPTED_SOURCES:T.EXPECTED_PARENT_SOURCE_PINS,APPLICATION_OWNER_PINS:T.EXPECTED_PARENT_OWNER_PINS,APPLICATION_PROTECTED_MODULES:T.EXPECTED_PARENT_MODULES,APPLICATION_PROTECTED_PRODUCT_PATHS:T.EXPECTED_PARENT_PRODUCTS,APPLICATION_ACCEPTED_KEYS:F.measured_parent_authority.accepted_module_keys,HELPER_BLOBS:helpers,SPEC:F};
    for(const[file,source]of Object.entries(files)){
      if(!file.endsWith(".py")&&file!=="workflow.yml")continue;
      for(const name of new Set([...source.matchAll(/\bt\.([A-Z][A-Z0-9_]*)\b/g)].map(m=>m[1])))check("target.alias."+file+"."+name,Object.prototype.hasOwnProperty.call(currentAliases,name));
    }
    const req=new Set(),add=x=>req.add(x);
    for(const name of Object.keys(files))add(T.APPLICATION_PACKET+"/"+name);
    for(const r of T.APPLICATION_SOURCE_INPUTS)add(r.path);
    for(const r of T.APPLICATION_IMPORTED_AUDIT_INPUTS)add(r.path);
    for(const r of T.APPLICATION_SOURCE_GRAPH)add(r.path);
    add("lean/registry.d/"+T.APPLICATION_PROJECT+".json");
    for(const row of input.complete_owner_sources){
      const text=pool[row.body_ref];eq("owner.whole.identity."+row.project,gitBlob(text),row.git_blob);
      const v=JSON.parse(text),entry=row.central?v.projects[row.project]:v[row.project];
      check("owner.membership."+row.project,row.modules.every(m=>entry.modules.includes(m)));
      add(row.path);for(const module of entry.modules){const path="lean/"+module.replaceAll(".","/")+".lean";add(path);check("owner.historical.source.present."+module,!!I.protected_sources.files[path]);}
    }
    for(const path of T.CONTROLS)add(path);for(const path of Object.keys(T.CONTROL_PINS))add(path);
    add(T.APPLICATION_WORKFLOW);add(".github/workflows/verify.yml");add("AGENTS.md");
    eq("closure.required.paths",closure.required.map(x=>x.path).slice().sort(),[...req].sort());
    const opt=new Set();for(const name of req){const p=name.split("/");p.pop();while(p.length){const path=p.join("/")+"/AGENTS.md";if(!req.has(path))opt.add(path);p.pop();}}
    eq("closure.optional.paths",closure.optional_ancestor_instruction_paths.map(x=>x.path).slice().sort(),[...opt].sort());
    eq("closure.counts",[req.size,opt.size,closure.sparse_patterns.length],[123,15,8]);
    const covers=path=>closure.sparse_patterns.some(p=>p==="**/AGENTS.md"?path.endsWith("/AGENTS.md"):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));
    for(const path of [...req,...opt])check("closure.sparse."+path,covers(path));
    check("closure.whole.source.roots",closure.sparse_patterns.includes("/lean/")&&closure.sparse_patterns.includes("/tools/"));
    eq("activation.count",input.activation_paths.length,12);
    eq("activation.source9",input.activation_paths.slice(0,9).map(r=>({path:r.path,git_blob:r.git_blob})),T.APPLICATION_SOURCE_INPUTS.map(r=>({path:r.canonical_path,git_blob:r.git_blob})));
    check("activation.no.current.binding",input.activation_paths[10].unbound_template_git_blob===input.current_files["candidate-inputs.json"].git_blob&&M.base_commit===null);
    eq("activation.workflow",input.activation_paths[11].git_blob,input.current_files["workflow.yml"].git_blob);
    const exactGuards=[
      ["whole.binding",archive,'set(members) == set(binding["files"]) | {"artifact-bindings.json"}'],
      ["whole.member.records",archive,'raw = read_small_member(z, members[name], binding["files"][name], remaining)'],
      ["whole.inner.stream",archive,"inner = stream_inner_member("],
      ["whole.inner.temporary",archive,"with tempfile.TemporaryFile("],
      ["whole.only.baseline",archive,"baseline_raw, baseline_record = baseline_from_inner"],
      ["whole.archive.stability",archive,"c._stable(archive.lstat()) == c._stable(before)"],
      ["whole.view.exact",archive,'actual == wanted and len(actual) == p["payload_files"] + 1'],
      ["parent.raw.keys",guard,'ledger == {**baseline, **current_keys}'],
      ["parent.Foundation.absence",guard,"t.FOUNDATION not in baseline and t.FOUNDATION not in ledger"],
      ["parent.unrelated.ledger",guard,'ledger == measured["ledger_keys"]'],
      ["parent.protected252",guard,'after["all252_product_fingerprints_before"]'],
      ["parent.final259",guard,'full["all259_product_fingerprints_after"] == final'],
      ["parent.complete.preparation",semantic,"preparation == h.expected_preparation("],
      ["parent.complete.after",semantic,"after == h.expected_after("],
      ["parent.complete.acceptance",semantic,"acceptance == h.expected_acceptance("],
      ["parent.live.token",semantic,'value.get("_token") is _LIVE_AUTHORITY'],
      ["parent.live.root",semantic,'value.get("_reader_root") == str(_ROOT)'],
      ["parent.live.source",semantic,'value.get("_current_source") == os.environ["GITHUB_SHA"]'],
      ["install.live.authority",core,"a.require_live_authority(authority)"],
      ["install.only259",core,"name in set(APPLICATION_PROTECTED_PRODUCT_PATHS) | {LEDGER}"],
      ["install.genuine.ledger",core,'regular_bytes(root, LEDGER) == authority["ledger_raw"]'],
      ["install.current.stat.epoch",core,'intake["installed_dependency_fingerprints"]\n                == fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)'],
      ["finish.fresh.authentication",next9Function(core,"finish_after_and_check"),"authority = a.authenticate_inputs(remaining)"],
      ["finish.parent.stat.preservation",core,'old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 259'],
      ["finish.full.types",core,'"complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES)'],
      ["finish.full.result.types",core,'"public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES)'],
      ["finish.only9.FIRST",core,'"new_builds": 9, "first_same_object_replays": 9'],
      ["finish.full10",core,'"full_source_audits": 10, "full_imported_examples": 10, "explicit_arguments": 143'],
      ["finish.final322",core,'"all322_product_fingerprints": canonical["final_fingerprints"]'],
      ["collector.whole291",collector,'"original/original291.zip"'],
      ["collector.raw.export",collector,"base64.b64encode"],
      ["collector.bound.raw.export",collector,"8 * 1024 * 1024"],
      ["workflow.attempt1",workflow,'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"'],
      ["workflow.source.AST",workflow,'ast.parse(raw.decode("utf-8"), filename=name)'],
      ["workflow.full.manifest",workflow,'assert manifest == t.expected_manifest(pins["restore_inputs.py"], manifest["base_commit"])'],
      ["workflow.full.10",workflow,"Check10 full imported statements across9 files"],
      ["workflow.one.fetch",workflow,"/fetch_parent.py"],
      ["workflow.one.prepare",workflow,"/restore_inputs.py prepare_restore_admit"],
      ["workflow.canonical.unchanged",workflow,'tools/verify.py --changed "$BASE_COMMIT"'],
      ["workflow.canonical.wall1800",workflow,"timeout 1800 python3 -B tools/verify.py"],
      ["workflow.imported.wall900",workflow,"timeout 900 python3 -B"],
      ["workflow.memory8GiB",workflow,"ulimit -v 8388608"],
      ["workflow.thread1",workflow,'LEAN_NUM_THREADS: "1"'],
      ["workflow.batch1",workflow,'KERNEL_REPLAY_BATCH_SIZE: "1"'],
      ["workflow.safe.collection",workflow,"if: always()"],
      ["workflow.upload.compression0",workflow,"compression-level: 0"],
      ["preflight.active.copy",files["preflight.py"],"workflow.yml"],
      ["compiler.separate.streams",core,"stderr_raw"],
      ["compiler.exact.stdout",core,"stdout_raw.decode"],
      ["compiler.phase.before",fetch,"require_preacquisition_compiler"],
      ["checker.single.finish",files["check.py"],"finish_after_and_check"]
    ];
    for(const[id,source,literal]of exactGuards)has("guard."+id,source,literal);
    const order=[
      "Check the exact current source contract before any parent intake",
      "Require the exact12-path activation and10 full public statements",
      "Record the exact compiler version and both raw streams before any parent intake",
      "Acquire original291 once",
      "Authenticate37 accepted modules",
      "Run unchanged canonical verification",
      "Check10 full imported statements",
      "Freshly reauthenticate original291",
      "Retain complete original291",
      "Upload complete original custody"
    ].map(s=>workflow.indexOf(s));
    check("workflow.ordered.pipeline",order.every((n,i)=>n>=0&&(i===0||n>order[i-1])));
    check("workflow.no.old.download",!workflow.includes("/fetch_original285.py")&&!workflow.includes("/fetch_original279.py"));
    check("readers.no.historical.semantic.import",!semantic.includes('spec_from_file_location("original285')&&!archive.includes('spec_from_file_location("original285'));
    eq("resources.unchanged",M.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1});
    return {schema:"p196-next9-complete-source-author-result-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,scope:{runtime_files:20,main_stages:89,main_positions:104,component_pairs:35,component_stages:63,component_positions:72,new_modules:9,new_builds:9,new_FIRST:9,full_endpoints:10,explicit_arguments:143,retained_modules:37,retained_products:259,final_products:322,current_paths:123,optional_instruction_paths:15,manifest_fields:70,current_base:null},qualification:{python_or_AST_execution:false,controller_execution:false,native_execution:false,archive_or_provider_acquisition:false,raw_parent_ledger_or_products_observed:false,producer_receipt_dictionary_comparison:true,whole_native_acceptance_claim:false},operations:input.operations};
  } catch(error) {
    return {schema:"p196-next9-complete-source-author-result-v1",status:"FAIL_SOURCE_CHECK",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,error:String(error),checks};
  }
}
