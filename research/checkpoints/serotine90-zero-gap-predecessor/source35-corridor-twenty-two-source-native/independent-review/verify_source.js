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

function pyFunctionBlocks(source){const lines=source.split("\n"),out={};for(let i=0;i<lines.length;i++){const m=/^def ([A-Za-z_]\w*)\(/.exec(lines[i]);if(!m)continue;let j=i+1;while(j<lines.length&&(lines[j].trim()===""||/^\s/.test(lines[j])))j++;out[m[1]]=lines.slice(i,j).join("\n").trimEnd();}return out;}
function dictKeys(source, marker) {
 const at=source.indexOf(marker);if(at<0)throw Error(marker+" missing");
 let pos=source.indexOf("{",at),depth=0,keys=[];
 for(let i=pos;i<source.length;i++){
  let ch=source[i];
  if(ch==="#" ){i=source.indexOf("\n",i);if(i<0)break;continue;}
  if(ch==="'"||ch==='"'){
   const q=ch,start=i;let text="";for(i++;i<source.length;i++){if(source[i]==="\\"){text+=source[i]+(source[++i]||"");continue;}if(source[i]===q)break;text+=source[i];}
   if(depth===1){let j=i+1;while(/\s/.test(source[j]||""))j++;if(source[j]===":")keys.push(text);}
   continue;
  }
  if(ch==="{")depth++;
  if(ch==="}"&&--depth===0)break;
 }
 return keys;
}

function verifyFixed22NativeHost(x) {
  "use strict";
  const checks=[];
  const canonical=v=>JSON.stringify(v,(_,z)=>z&&typeof z==="object"&&!Array.isArray(z)?Object.fromEntries(Object.entries(z).sort(([a],[b])=>a.localeCompare(b))):z);
  const equal=(a,b)=>canonical(a)===canonical(b);
  const check=(id,ok,evidence=null)=>{if(!ok)throw Error(id+" failed");checks.push({id,pass:true,evidence});};
  const U=P196RawDataBytes;
  const identity=s=>({bytes:utf8(s).length,computed_git_blob:gitBlob(s),sha256:sha256Text(s)});
  const literal=(s,w)=>s.includes(w);
  const functions=pyFunctionBlocks;
  const J=x.journal;
  check("source_only_review_boundary",x.schema==="P196.Root179.Fixed22Native.IndependentInput.v1"&&x.original_acquisitions===0&&x.python_execution===false&&x.native_execution===false);
  check("inverse_scope",J.file_count===14&&J.stage_count===16&&J.position_count===16&&J.current_base===null);
  for(const [pin,o] of Object.entries(J.source_pool))check("inverse_pool/"+pin,equal(identity(o.text),o.record)&&pin===o.record.computed_git_blob);
  let stageCount=0,positionCount=0;
  const bodies={};
  for(const file of J.files){
    let s=J.source_pool[file.before_file].text;
    for(const stage of file.stages){
      const before=stage.before_ref?J.source_pool[stage.before_ref].text:stage.before;
      const after=stage.after_ref?J.source_pool[stage.after_ref].text:stage.after;
      check("inverse_forward/"+file.name+"/"+stageCount,gitBlob(s)===stage.before_file&&s.slice(stage.offset_utf16,stage.offset_utf16+before.length)===before);
      s=s.slice(0,stage.offset_utf16)+after+s.slice(stage.offset_utf16+before.length);
      check("inverse_forward_identity/"+file.name+"/"+stageCount,gitBlob(s)===stage.after_file);
      stageCount++;positionCount++;
    }
    check("inverse_final/"+file.name,s===J.source_pool[file.after_file].text);
    bodies[file.name]=s;
    for(const stage of file.stages.slice().reverse()){
      const before=stage.before_ref?J.source_pool[stage.before_ref].text:stage.before;
      const after=stage.after_ref?J.source_pool[stage.after_ref].text:stage.after;
      if(gitBlob(s)!==stage.after_file||s.slice(stage.offset_utf16,stage.offset_utf16+after.length)!==after)throw Error("reverse span "+file.name);
      s=s.slice(0,stage.offset_utf16)+before+s.slice(stage.offset_utf16+after.length);
      if(gitBlob(s)!==stage.before_file)throw Error("reverse pin "+file.name);
    }
    check("inverse_reverse/"+file.name,s===J.source_pool[file.before_file].text);
  }
  check("complete_14_16_16_derivation",Object.keys(bodies).length===14&&stageCount===16&&positionCount===16);
  for(const row of x.selected)check("selected_exact_readback/"+row.name,gitBlob(bodies[row.name])===row.git_blob&&utf8(bodies[row.name]).length===row.bytes);
  const constantsText=bodies["target_constants.py"];
  const d=JSON.parse(constantsText.match(/_DATA = json\.loads\(r'''([\s\S]*?)'''\)/)[1]);
  const spec=JSON.parse(bodies["original279-spec.json"]);
  const manifest=JSON.parse(bodies["candidate-inputs.json"]);
  const core=bodies["restore_inputs.py"],authority=bodies["original279_authority.py"],fetch=bodies["fetch_original279.py"],collector=bodies["collect_evidence.py"];
  const preflight=bodies["preflight.py"],imported=bodies["run_imported_audits.py"],workflow=bodies["workflow.yml"],inputs=bodies["corridor_inputs.py"];
  const cf=functions(core),af=functions(authority),ff=functions(fetch),oldcore=functions(J.source_pool["379c64ee5537f83cc912d78bec9cf37ca290a6c7"].text);
  const helpers=JSON.parse(core.match(/HELPER_BLOBS = (\{[\s\S]*?\n\})/)[1]);
  check("helper_scope11",Object.keys(helpers).length===11);
  for(const [name,pin] of Object.entries(helpers))check("helper_pin/"+name,gitBlob(bodies[name])===pin);
  const originalManifest=JSON.parse(x.history.manifest_body);
  check("actual279_bound_manifest_identity",gitBlob(x.history.manifest_body)==="fca9216cfddc4add6f4b7003b85669dbf41d1ab3");
  const inertOld=JSON.parse(J.source_pool[J.files.find(f=>f.name==="candidate-inputs.json").before_file].text);
  check("historical_NULL_manifest_baseline_qualified",inertOld.base_commit===null&&equal({...inertOld,base_commit:originalManifest.base_commit},originalManifest),{inert_baseline:"728ba335d9a975e5e31c23b232c7348683927f62",bound_manifest:"fca9216cfddc4add6f4b7003b85669dbf41d1ab3"});
  const baselineMap={"target_constants.py":"target_constants.py","corridor_inputs.py":"exact_nine_inputs.py","fetch_original279.py":"fetch_original273.py","collect_evidence.py":"collect_evidence.py","preflight.py":"preflight.py","run_imported_audits.py":"run_imported_audits.py","check.py":"check.py"};
  for(const [current,prior] of Object.entries(baselineMap))check("actual279_baseline/"+current,J.files.find(f=>f.name===current).before_file===originalManifest.helper_blobs[prior]);
  check("actual279_CORE_baseline",J.files.find(f=>f.name==="restore_inputs.py").before_file===originalManifest.restorer_source_git_blob);
  const unchanged=Object.keys(cf).filter(k=>oldcore[k]===cf[k]);
  check("ten_inherited_ordinary_functions_exact",unchanged.length===10,{functions:unchanged});
  check("complete_python_interfaces",Object.keys(cf).length===25&&Object.keys(af).length===18&&Object.keys(ff).length===4);


  const target=x.cohort.targets;
  const exactFields=["APPLICATION_PROJECT","APPLICATION_MODULES","APPLICATION_AUDITS","APPLICATION_SOURCE_INPUTS","APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_AUDIT_DELIMITERS","APPLICATION_COMPILE_CLOSURE"];
  for(const key of exactFields)check("frozen_cohort/"+key,equal(d[key],target[key]));
  check("scope_22_24_382",d.APPLICATION_MODULES.length===22&&new Set(d.APPLICATION_MODULES).size===22&&d.APPLICATION_AUDITS.length===24&&Object.values(d.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===382);
  check("scope_15_105_154_259",d.APPLICATION_ACCEPTED_MODULES.length===15&&d.APPLICATION_RETAINED_PRODUCT_PATHS.length===105&&new Set(d.APPLICATION_RETAINED_PRODUCT_PATHS).size===105&&d.APPLICATION_FRESH_PRODUCT_PATHS.length===154&&new Set([...d.APPLICATION_RETAINED_PRODUCT_PATHS,...d.APPLICATION_FRESH_PRODUCT_PATHS]).size===259);
  check("accepted_fresh_disjoint",!d.APPLICATION_MODULES.some(m=>d.APPLICATION_ACCEPTED_MODULES.includes(m)));
  const graph=Object.fromEntries(d.APPLICATION_SOURCE_GRAPH.map(r=>[r.module,r]));
  check("graph37_unique",d.APPLICATION_SOURCE_GRAPH.length===37&&Object.keys(graph).length===37);
  for(const row of x.cohort.source_rows){
    check("source_identity/"+row.module,gitBlob(row.body)===row.git_blob&&utf8(row.body).length===row.bytes);
    check("source_graph/"+row.module,graph[row.module].git_blob===row.git_blob&&graph[row.module].bytes===row.bytes&&graph[row.module].path===row.canonical_path&&equal(graph[row.module].imports,row.imports));
  }
  const texts=Object.fromEntries(x.cohort.source_rows.map(r=>[r.module,r.body]));
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const i of graph[m].imports)if(graph[i])visit(i);}
  d.APPLICATION_MODULES.forEach(visit);
  check("actual35_mathematical_closure_13_accepted",reached.size===35&&[...reached].filter(m=>d.APPLICATION_ACCEPTED_MODULES.includes(m)).length===13);
  check("two_unrelated_native2_custody_inputs",equal(d.APPLICATION_ACCEPTED_MODULES.filter(m=>!reached.has(m)).sort(),d.NATIVE2_RETAINED_MODULES.slice().sort()));
  const sourceOrder=new Map(d.APPLICATION_MODULES.map((m,i)=>[m,i]));
  for(const m of d.APPLICATION_MODULES){
    check("fresh_import_edges/"+m,equal(d.APPLICATION_FRESH_DEPENDENCIES[m],target.APPLICATION_FRESH_DEPENDENCIES[m].filter(i=>sourceOrder.has(i)))&&d.APPLICATION_FRESH_DEPENDENCIES[m].every(i=>sourceOrder.get(i)<sourceOrder.get(m)));
    for(const e of d.APPLICATION_ENDPOINTS[m]){
      const whole=d.APPLICATION_PUBLIC_TYPES[e]+d.APPLICATION_SOURCE_DELIMITERS[e];
      check("complete_source_header/"+e,texts[m].split(whole).length===2);
    }
  }
  for(let i=0;i<d.APPLICATION_IMPORTED_AUDIT_INPUTS.length;i++){
    const row=d.APPLICATION_IMPORTED_AUDIT_INPUTS[i],original=target.APPLICATION_IMPORTED_AUDIT_INPUTS[i],raw=x.cohort.audit_rows[i];
    const {proof_delimiter,...rest}=original;
    check("complete_audit_source/"+row.module,gitBlob(raw.body)===row.git_blob&&utf8(raw.body).length===row.bytes&&equal(row,{...rest,proof_delimiters:row.endpoints.map(e=>d.APPLICATION_AUDIT_DELIMITERS[e])})&&row.proof_delimiters.every(v=>v===proof_delimiter));
    check("complete_audit_headers/"+row.module,(raw.body.match(/^example\b/gm)||[]).length===row.endpoints.length&&row.endpoints.every((e,j)=>row.full_example_headers[j]===d.APPLICATION_PUBLIC_TYPES[e].replace(/^theorem\s+[A-Za-z0-9_]+/,"example")&&raw.body.split(row.full_example_headers[j]+row.proof_delimiters[j]).length===2));
  }
  check("registry_exact_frozen",equal(JSON.parse(bodies["Registry.json"]),x.cohort.registry));
  check("corrected_d4e_c76_selected",d.APPLICATION_BLOBS["P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"]==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769"&&d.APPLICATION_BLOBS["P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"]==="c76a1c50ce7429a4db18aac48aa4a74e439d9063");
  check("cohort_peer_and_source_authorship_qualification",d.SOURCE_ASSEMBLY_REVIEW_INDEX==="2c77ae12397cd69a39efc6b57b2e2142f2d0507f"&&x.authorship_qualification.own_mathematical_sources.length===2);
  const raw={},rawStats={};
  for(const row of x.history.raw_records){
    check("raw_original279_record/"+row.role,equal(identity(row.body),{bytes:row.bytes,sha256:row.sha256,computed_git_blob:row.computed_git_blob}));
    const parsed=U.parseLosslessJSON(row.body);raw[row.role]=parsed.value;rawStats[row.role]=parsed.statistics;
  }
  const report=raw.canonical_report,acceptance=raw.full_acceptance,full=raw.full_imported_audits,intake=raw.current_intake;
  check("source279_identity",spec.parent.source_commit==="69a40c3935e0ca556c1e7d6407e83fa19c9e0f45"&&spec.parent.base_commit==="8363215c1c713783884b378517fa77323b162d59"&&spec.parent.run_id===51988282296&&spec.parent.job_id===160740341947&&spec.parent.run_attempt===1);
  check("actual279_raw_source_context",report.source_commit===spec.parent.source_commit&&report.base===spec.parent.base_commit&&acceptance.source_commit===spec.parent.source_commit&&intake.source_commit===spec.parent.source_commit&&full.source_commit===spec.parent.source_commit);
  check("actual279_exact5_first_and_full53",report.status==="passed"&&report.phases.kernel_replay.module_count===5&&report.phases.kernel_replay.requested_replay_count===5&&report.phases.kernel_replay.accepted_unchanged_count===0&&full.full_example_count===5&&full.results.flatMap(r=>r.explicit_arguments).reduce((a,b)=>a+b,0)===53);
  check("accepted279_keys_derived_from_prior_intake_and_actual_FIRST",equal(d.APPLICATION_ACCEPTED_KEYS,{...intake.accepted_module_keys,...report.phases.kernel_replay.accepted_module_keys})&&equal(spec.historical.new_keys,report.phases.kernel_replay.accepted_module_keys));
  check("current11937_ledger_exact_raw_receipt_identity",equal(d.ORIGINAL279_LEDGER,acceptance.current_ledger)&&d.ORIGINAL279_LEDGER.bytes===11937&&d.ORIGINAL279_LEDGER.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43");
  const originalProducts={...intake.installed_original_product_records,...acceptance.fresh_product_records};
  check("all105_products_exact_actual279_receipts",equal(d.ORIGINAL279_PRODUCTS,originalProducts)&&Object.keys(originalProducts).length===105&&Object.keys(intake.installed_original_product_records).length===70&&Object.keys(acceptance.fresh_product_records).length===35);
  check("raw_original105_epochs_lossless",U.equalLosslessValues(full.all105_product_fingerprints_before,full.all105_product_fingerprints_after)&&U.equalLosslessValues(full.all105_product_fingerprints_after,acceptance.all105_product_fingerprints)&&rawStats.full_acceptance.tagged_numbers>0&&rawStats.full_imported_audits.tagged_numbers>0);
  for(const m of d.APPLICATION_ACCEPTED_MODULES){
    check("accepted_source_key/"+m,graph[m].git_blob===d.APPLICATION_ACCEPTED_SOURCES[m].git_blob&&report.source_modules_sha256[m]===spec.historical.protected_sources.files[graph[m].path].sha256&&d.APPLICATION_ACCEPTED_KEYS[m]===({...intake.accepted_module_keys,...report.phases.kernel_replay.accepted_module_keys})[m]);
  }
  check("historical_manifest_full_exact",equal(spec.historical.manifest_data,originalManifest)&&equal(spec.historical.manifest_record,identity(x.history.manifest_body)));
  check("historical_protected_current_paths_exact",equal(spec.historical.protected_sources,intake.protected_sources));
  check("raw_stat_tables_not_reserialized_as_current_metadata",!bodies["original279-spec.json"].includes('"mtime_ns"')&&!bodies["original279-spec.json"].includes('"ctime_ns"'));


  const map={
    packet:"APPLICATION_PACKET",runtime:"APPLICATION_RUNTIME",registry_key:"APPLICATION_PROJECT",workflow_path:"APPLICATION_WORKFLOW",
    targets:"APPLICATION_SOURCE_INPUTS",endpoints:"APPLICATION_AUDITS",imported_audit_inputs:"APPLICATION_IMPORTED_AUDIT_INPUTS",
    audit_explicit_argument_counts:"APPLICATION_EXPLICIT_ARGUMENT_COUNTS",audit_public_types:"APPLICATION_PUBLIC_TYPES",audit_result_types:"APPLICATION_RESULT_TYPES",
    audit_proof_delimiters:"APPLICATION_AUDIT_DELIMITERS",source_proof_delimiters:"APPLICATION_SOURCE_DELIMITERS",source_audit_declarations:"APPLICATION_SOURCE_AUDITS",
    allowed_standard_imports:"APPLICATION_STANDARD_IMPORTS",fresh_module_dependencies:"APPLICATION_FRESH_DEPENDENCIES",source_graph:"APPLICATION_SOURCE_GRAPH",
    compile_closure:"APPLICATION_COMPILE_CLOSURE",full_support_literals:"APPLICATION_SUPPORT_LITERALS",retained_modules:"APPLICATION_ACCEPTED_MODULES",
    retained_accepted_keys:"APPLICATION_ACCEPTED_KEYS",retained_source_pins:"APPLICATION_ACCEPTED_SOURCES",retained_owner_pins:"APPLICATION_OWNER_PINS",
    retained_product_records:"ORIGINAL279_PRODUCTS",genuine_current279_baseline_ledger:"ORIGINAL279_LEDGER",protected_control_sha256:"CONTROL_PINS",
    protected_control_paths:"CONTROLS",source_assembly_indexes:"SOURCE_ASSEMBLY_INDEXES",source_peer_indexes:"SOURCE_PEER_INDEXES",
    source_assembly_review_index:"SOURCE_ASSEMBLY_REVIEW_INDEX",canonical_verifier:"CANONICAL_VERIFIER",source_validator:"SOURCE_VALIDATOR",resource_limits:"RESOURCE_LIMITS"
  };
  const expected={
    schema:"p196-source35-corridor22-application-v1",base_commit:null,restorer_source_git_blob:gitBlob(core),
    registry_path:"lean/registry.d/"+d.APPLICATION_PROJECT+".json",
    ...Object.fromEntries(Object.entries(map).map(([k,v])=>[k,d[v]])),
    expected_new_modules:22,expected_new_builds:22,expected_first_replays:22,expected_full_endpoints:24,expected_explicit_arguments:382,
    expected_retained_modules:15,expected_retained_products:105,expected_installed_files_including_genuine_ledger:106,
    expected_fresh_products:154,expected_final_products:259,expected_imported_modules:13,expected_mathematical_source_closure:35,expected_custody_source_graph:37,
    owner_source_visibility:"ALL_OWNER_REGISTERED_CANONICAL_SOURCES_UNCHANGED_AT_IMMEDIATE_BASE",
    current_acquisition_carrier:spec.parent,retained_inner_custody:spec.retained_inner,compiler_observation_contract:spec.compiler_observation,
    original279_root_acceptance:spec.historical.root_acceptance,original279_independent_acceptance:spec.historical.independent_acceptance,
    old_original_provider_acquisitions:0,current_parent_acquisitions:1,original279_acquisitions:1,separate_capsule_acquisitions:0,
    historical_semantic_controller_calls:0,complete_parent_archive_retention_required:true,helper_blobs:helpers,
    ledger_policy:"COPY_CURRENT279_RAW;ADD_ONLY_22_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT",
    historical_admission_boundary:"VALIDATE_SUCCESSFUL279_RAW_ACCEPTANCE_AND_OBJECTS_WITHOUT_REEXECUTING_HISTORICAL_CONTROLLERS",
    original_proof_reexecution_allowed:false,current_runtime_authority:{source_commit:null,run_id:null,job_id:null,receipt:null,keys:null,ready:false}
  };
  check("complete66_manifest_fieldset",Object.keys(expected).length===66&&equal(Object.keys(expected).sort(),Object.keys(manifest).sort())&&equal(Object.keys(expected).sort(),dictKeys(cf.expected_manifest,"return {").sort()));
  for(const key of Object.keys(expected))check("manifest/"+key,equal(manifest[key],expected[key]));
  check("concrete_repository_field_present",spec.repository==="taco-jpg/p196-algorithm"&&authority.includes('SPEC["repository"]'));
  const aliases={SPEC:spec,p:spec.parent,h:spec.historical,artifact:spec.parent.artifact,intake,acceptance,full,report,
    replay:report.phases.kernel_replay,source_audit:report.endpoint_audits[spec.historical.project],manifest:originalManifest};
  const accessPattern=/\b(SPEC|p|h|artifact|intake|acceptance|full|report|replay|source_audit|manifest)((?:\["[^"]+"\])+)/g;
  const seen=new Set();
  for(const match of authority.matchAll(accessPattern)){
    if(seen.has(match[0]))continue;seen.add(match[0]);
    const keys=[...match[2].matchAll(/\["([^"]+)"\]/g)].map(m=>m[1]);
    let v=aliases[match[1]],exists=true;
    for(const k of keys){if(v===null||typeof v!=="object"||!Object.hasOwn(v,k)){exists=false;break;}v=v[k];}
    check("literal_original_dict_path/"+match[0],exists);
  }
  check("literal_original_dict_path_scope",seen.size>=190,{paths:seen.size});
  const historicalCollector=J.source_pool["5a3fe851b180f4d5cf19eb07fa151bc32839f350"].text;
  const bindingFields=dictKeys(historicalCollector,"binding = {");
  const expectedBinding=JSON.parse(af.validate_binding.match(/set\(b\) == set\((\[[^\n]+\])\)/)[1]);
  check("actual279_binding_producer_fieldset",equal(bindingFields.slice().sort(),expectedBinding.slice().sort())&&bindingFields.length===36);
  const oldAfter=dictKeys(oldcore.finish_after_and_check,"\n        after = {");
  const oldCompiler=dictKeys(oldcore.measured_compiler,"observation = {").concat(["elapsed_seconds","error"]);
  const used=(s,v)=>[...new Set([...s.matchAll(new RegExp("\\b"+v+'\\[["\\\']([^"\\\']+)["\\\']\\]',"g"))].map(m=>m[1]))];
  check("artifact_only_after_fields_supported",used(af.validate_original279,"after").every(k=>oldAfter.includes(k)));
  check("artifact_only_compiler_fields_supported",used(af.historical_compiler_records,"row").length===14&&used(af.historical_compiler_records,"row").every(k=>oldCompiler.includes(k)));
  const authFields=[...dictKeys(af.validate_original279,"return {"),...dictKeys(af.authenticate_inputs,"result = {")];
  const canonicalFields=dictKeys(cf.validate_current_canonical,"return {");
  const intakeFields=dictKeys(cf.prepare_restore_admit,"intake = {");
  const observationFields=dictKeys(cf.measured_compiler,"observation = {").concat(["elapsed_seconds","error"]);
  const selectionFields=dictKeys(ff.main,"selection = {");
  const downloadFields=[...dictKeys(ff.main,"receipt = {"),...dictKeys(ff.main,'receipt.update({"status": "COMPLETE_ORIGINAL279_ZIP_AUTHENTICATED"'),"selection","outer279","elapsed_seconds"];
  const produced=[
    ["current_live_authority",authFields,used(core,"authority")],
    ["current_canonical",canonicalFields,used(core,"canonical")],
    ["current_intake",intakeFields,used(core,"intake")],
    ["current_compiler",observationFields,[...used(core,"observation"),...used(fetch,"observation")]],
    ["current_download",downloadFields,used(cf.validate_acquisition,"download")],
    ["current_raw_selection",selectionFields,dictKeys(cf.validate_acquisition,"expected_selection = {")]
  ];
  for(const [label,fields,reads] of produced)check("producer_consumer/"+label,reads.every(k=>fields.includes(k)),{produced:new Set(fields).size,used:new Set(reads).size});


  const guards=[
    ["one_live_preparation_authentication",(cf.prepare_restore_admit.match(/a\.authenticate_inputs\(/g)||[]).length===1&&cf.prepare_restore_admit.indexOf("a.authenticate_inputs")<cf.prepare_restore_admit.indexOf("install_exact")],
    ["fresh_after_authentication",(cf.finish_after_and_check.match(/a\.authenticate_inputs\(/g)||[]).length===1&&cf.finish_after_and_check.indexOf("a.authenticate_inputs")<cf.finish_after_and_check.indexOf("validate_intake")],
    ["no_historical_semantic_controller_execution",!authority.includes("subprocess")&&(authority.match(/exec_module\(/g)||[]).length===1&&authority.includes('SPEC["retained_inner"]["historical_semantic_controller_reexecution"] is False')],
    ["live_token_raw_bytes_before_install",af.require_live_authority.includes('authority.get("_token") is _LIVE_AUTHORITY')&&cf.install_exact.includes('a.require_live_authority(authority)')&&cf.install_exact.includes('raw == expected')],
    ["installation_105_plus_genuine_ledger",cf.prepare_restore_admit.includes('len(install) == 106 and len(authority["products"]) == 105')&&cf.prepare_restore_admit.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]')],
    ["no_after_phase_old_ledger_equality",!cf.validate_intake.includes('regular_bytes(root, LEDGER) == authority["ledger_raw"]')&&cf.validate_current_canonical.includes('ledger == {**parent["ledger"], **keys}')],
    ["foundation_absence_persisted",cf.validate_current_canonical.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger')&&af.validate_original279.includes('t.FOUNDATION not in ledger')],
    ["current105_stat_epoch_distinct",cf.prepare_restore_admit.includes('before = fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&cf.validate_intake.includes('fingerprint_modules(root, APPLICATION_ACCEPTED_MODULES)')&&cf.finish_after_and_check.includes('old_after == intake["installed_dependency_fingerprints"]')],
    ["original70_105_epoch_only",af.validate_original279.includes('historical_before70')&&af.validate_original279.includes('historical_final105')&&!cf.prepare_restore_admit.includes('historical_before70')],
    ["full259_audit_immutability",cf.validate_full_imported.includes('before == after == canonical["final_fingerprints"]')&&cf.validate_full_imported.includes('receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"])')],
    ["exact22_new_first_only",cf.validate_current_canonical.includes('replay["module_count"] == replay["requested_replay_count"] == 22')&&cf.validate_current_canonical.includes('replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0')],
    ["all24_full_source_endpoints",cf.validate_current_canonical.includes('report["phases"]["axioms"]["endpoint_entries_checked"] == 24')&&cf.validate_full_imported.includes('receipt["full_example_count"] == 24')&&cf.validate_full_imported.includes('len(rows) == 22')],
    ["raw279_all256_member_authentication",af.inspect_carrier.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}')&&af.inspect_carrier.includes('for name in sorted(set(binding["files"]) - {inner_name})')&&af.inspect_carrier.includes('stream_inner_member')],
    ["no_inner273_materialization",!af.stream_inner_member.includes("owned_file_write")&&af.inspect_carrier.includes('"inner_archive_separately_materialized": False')],
    ["raw279_identity_before_semantics",af.authenticate_inputs.indexOf("inspect_carrier")<af.authenticate_inputs.indexOf("validate_original279")],
    ["source_archived_root_separation",af.validate_original279.includes('regular_bytes(view, name, expected["bytes"])')&&af.validate_original279.includes('h["protected_sources"]["files"]')],
    ["exact_old_dict_fingerprint_schema",af.validate_fingerprints.includes('set(row) == {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}')&&af.validate_fingerprints.includes('type(row[key]) is int')],
    ["native_product_key_algorithm_literal",cf.module_key===oldcore.module_key&&cf.module_key.includes('TOOLCHAIN.encode("utf-8")')],
    ["strict_compiler_binary_streams_before_rejection",cf.measured_compiler.indexOf('f._owned_file_write(tmp, stdout_name, stdout_raw)')<cf.measured_compiler.indexOf('observation["returncode"] == 0')&&cf.measured_compiler.indexOf('f._owned_file_write(tmp, stderr_name, stderr_raw)')<cf.measured_compiler.indexOf('text == COMPILER_VERSION')],
    ["same_version_30seconds_three_phases",cf.measured_compiler.includes('timeout=30, check=False')&&cf.measured_compiler.includes('stdout_raw.decode("utf-8", errors="strict").strip()')&&cf.compiler_observation_record.includes('observation["stderr_used_for_version"] is False')],
    ["preacquisition_compiler_gate",ff.main.indexOf("require_preacquisition_compiler")<ff.main.indexOf("_archive_response")&&cf.check_compiler_before_acquisition.includes("c.require_fresh_products_absent(root)")],


    ["one_request_no_provider_refresh",ff.main.includes('receipt["original279_acquisitions"] = 1')&&(ff.main.match(/_archive_response\(/g)||[]).length===1&&!ff.main.includes('urlopen')&&ff._archive_response.includes('SPEC["parent"]["artifact"]["archive_download_url"]')],
    ["no_token_on_redirect",ff._archive_response.includes('urllib.request.Request(location, headers={"User-Agent":')&&!ff._archive_response.includes('Request(location, headers={"Authorization"')],
    ["collector_early_unverified_custody",collector.indexOf("UNVERIFIED[diagnostic_name] =")<collector.indexOf("identity = a.archive_identity")&&collector.includes('target = link_before_hash(archive, name)')&&collector.includes('target = link_before_hash(partial, name)')],
    ["collector_unknown_count_first",collector.includes("CURRENT_ACQUISITIONS = None")&&collector.indexOf('("acquisition_accounting", preserve_acquisition_accounting)')<collector.indexOf('("whole_original_archive", preserve_archive)')&&collector.includes('"current_parent_acquisition_count_known": CURRENT_ACQUISITIONS is not None')],
    ["collector_all_owner_sources",collector.includes('names.update(c.source_path(module) for module in entry["modules"])')&&preflight.includes('git("rev-parse", base + ":" + path) == t.git_blob(current)')],
    ["collector_complete_current_raw_exports",collector.includes('("canonical_report", RUNTIME + "-verification.json")')&&collector.includes('("full_acceptance", RUNTIME + "-acceptance.json")')&&collector.includes('("full_imported_audits", RUNTIME + "-full-imported-audits.json")')&&collector.includes('("current_intake", RUNTIME + "-intake.json")')&&collector.includes('"raw_json_reserialized": False')],
    ["collector_raw_export_bounds",collector.includes('8 * 1024 * 1024, 16 * 1024 * 1024, 49152')&&collector.includes('"RAW_ARTIFACT_ONLY_OR_UNAVAILABLE"')],
    ["collector_whole_only",collector.includes('output_path("original/original279.zip")')&&collector.includes('"loose_duplicate_inner_archives_preserved": False')&&collector.includes('"selected_raw_views_separately_preserved": []')],
    ["imported_no_output_object_option",imported.includes('command = ["lake", "env", "lean", str(local)]')&&!imported.includes('"-o"')&&!imported.includes("lean4checker")],
    ["imported_owned_process_groups",imported.includes("start_new_session=True")&&imported.includes('assert not cleanup.get("unexpected_residual_group", False)')&&imported.includes('os.killpg(process.pid, signal.SIGKILL)')],
    ["imported_900_60_limits",imported.includes("audit_deadline = time.monotonic() + 900")&&imported.includes("timeout=min(60, remaining)")],
    ["preflight_actual25_activation",preflight.includes("assert len(exact_paths) == 25")&&preflight.includes("assert changed == exact_paths")&&preflight.includes('git("rev-list", "--parents", "-n", "1", "HEAD").split() == [head, base]')],
    ["preflight_attempt1_same_workflow",preflight.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&preflight.includes('t.regular_bytes(root, manifest["workflow_path"]) == t.regular_bytes(packet, "workflow.yml")')],
    ["preflight_before_import_AST_gate",workflow.indexOf('ast.parse(raw.decode("utf-8"), filename=name)')<workflow.indexOf('loader.loader.exec_module(t)')&&workflow.indexOf('ast.parse(raw.decode("utf-8"), filename=name)')<workflow.indexOf('fetch_original279.py\n')],
    ["unchanged_native_limits",workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes("ulimit -v 8388608")&&workflow.includes('LEAN_NUM_THREADS: "1"')&&workflow.includes('KERNEL_REPLAY_BATCH_SIZE: "1"')],
    ["canonical_22_selection_by_exact_diff",workflow.includes('tools/verify.py --changed "$BASE_COMMIT"')&&preflight.includes('fresh_paths = {r["canonical_path"] for r in manifest["targets"]}')],
    ["source_and_compiler_before_only_intake",workflow.indexOf("restore_inputs.py check_compiler")<workflow.indexOf("timeout 300 python3 -B "+d.APPLICATION_PACKET+"/fetch_original279.py")&&workflow.indexOf("/preflight.py\n")<workflow.indexOf("restore_inputs.py check_compiler")],
    ["final_and_collect_order",workflow.indexOf("/run_imported_audits.py")<workflow.indexOf("/check.py\n")&&workflow.indexOf("/check.py\n")<workflow.indexOf("/collect_evidence.py\n")&&workflow.includes("if: always()")],
    ["no_local_execution_claim",x.python_execution===false&&x.native_execution===false&&x.original_acquisitions===0]
  ];
  for(const [id,ok] of guards)check("runtime_guard/"+id,ok);
  const fixtureParent={...Object.fromEntries(Object.entries(d.APPLICATION_ACCEPTED_KEYS).filter(([m])=>m!==d.FOUNDATION)),"unrelated.genuine.entry":"b".repeat(64)};
  const fixtureKeys=Object.fromEntries(d.APPLICATION_MODULES.map((m,i)=>[m,(i+1).toString(16).padStart(64,"0")]));
  function ledgerGuard(parent,live,keys){return !Object.keys(parent).some(k=>d.APPLICATION_MODULES.includes(k))&&equal(live,{...parent,...keys})&&!Object.hasOwn(parent,d.FOUNDATION)&&!Object.hasOwn(live,d.FOUNDATION)&&Object.entries(d.APPLICATION_ACCEPTED_KEYS).filter(([m])=>m!==d.FOUNDATION).every(([m,k])=>live[m]===k);}
  const fixtureGood={...fixtureParent,...fixtureKeys};
  const without=(o,k)=>Object.fromEntries(Object.entries(o).filter(([n])=>n!==k));
  check("ledger_predicate_positive_test_only",ledgerGuard(fixtureParent,fixtureGood,fixtureKeys));
  check("ledger_predicate_rejects_lost_old_entry",!ledgerGuard(fixtureParent,without(fixtureGood,"unrelated.genuine.entry"),fixtureKeys));
  check("ledger_predicate_rejects_lost_native2",!ledgerGuard(fixtureParent,without(fixtureGood,d.NATIVE2_RETAINED_MODULES[0]),fixtureKeys));
  check("ledger_predicate_rejects_foundation_insertion",!ledgerGuard(fixtureParent,{...fixtureGood,[d.FOUNDATION]:d.FOUNDATION_KEY},fixtureKeys));
  check("ledger_predicate_rejects_wrong_measured_key",!ledgerGuard(fixtureParent,{...fixtureGood,[d.APPLICATION_MODULES[0]]:"f".repeat(64)},fixtureKeys));
  check("ledger_predicate_rejects_preexisting_fresh_key",!ledgerGuard({...fixtureParent,[d.APPLICATION_MODULES[0]]:fixtureKeys[d.APPLICATION_MODULES[0]]},fixtureGood,fixtureKeys));
  check("ledger_predicate_rejects_unmeasured_extra",!ledgerGuard(fixtureParent,{...fixtureGood,unexpected:"e".repeat(64)},fixtureKeys));


  const patterns=[...workflow.matchAll(/^            (\/[^\n]+|\*\*\/AGENTS.md)$/gm)].map(m=>m[1]);
  const paths=new Set([
    ...d.APPLICATION_SOURCE_GRAPH.map(r=>r.path),...d.APPLICATION_SOURCE_INPUTS.map(r=>r.path),
    ...d.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>r.path),...d.APPLICATION_OWNER_PINS.map(r=>r.path),
    ...d.CONTROLS,...Object.keys(d.CONTROL_PINS),...Object.keys(helpers).map(n=>d.APPLICATION_PACKET+"/"+n),
    d.APPLICATION_PACKET+"/restore_inputs.py",d.APPLICATION_PACKET+"/candidate-inputs.json",
    d.APPLICATION_PACKET+"/workflow.yml",d.APPLICATION_WORKFLOW,".github/workflows/verify.yml","AGENTS.md",
    "lean/registry.d/"+d.APPLICATION_PROJECT+".json",
    ...Object.keys(spec.historical.protected_sources.files).filter(p=>p.startsWith("lean/P196/")&&p.endsWith(".lean"))
  ]);
  const covered=p=>patterns.some(s=>s==="**/AGENTS.md"?p==="AGENTS.md"||p.endsWith("/AGENTS.md"):s.endsWith("/")?p.startsWith(s.slice(1)):p===s.slice(1));
  check("eight_sparse_patterns_cover_all_current_reads",patterns.length===8&&[...paths].every(covered),{required_paths:paths.size,patterns});
  check("whole_lean_tools_owner_visibility",patterns.includes("/lean/")&&patterns.includes("/tools/")&&equal(d.APPLICATION_OWNER_PINS,spec.historical.owner_pins));
  check("all_owner_registry_pins_exact",d.APPLICATION_OWNER_PINS.every(p=>spec.historical.protected_sources.files[p.path]?.computed_git_blob===p.git_blob));
  const instructions=new Set();
  for(const p of paths){let parts=p.split("/");parts.pop();while(parts.length){instructions.add(parts.join("/")+"/AGENTS.md");parts.pop();}}
  check("all_optional_ancestor_instructions_covered",[...instructions].every(covered),{possible_ancestor_files:instructions.size});
  const runtime=spec.runtime;
  check("five_exact_owned_temp_views",Object.keys(runtime).length===5&&new Set(Object.values(runtime)).size===5&&Object.values(runtime).every(p=>/^[A-Za-z0-9_.-]+$/.test(p))&&af.runtime_paths.includes("all(path.parent == tmp for path in result.values())"));
  const provider=JSON.parse(bodies["original279-provider.json"]);
  check("saved_original279_provider_single_artifact",provider.artifacts.length===1&&provider.artifacts[0].id===spec.parent.artifact.id&&provider.artifacts[0].size_in_bytes===spec.parent.artifact.bytes&&provider.artifacts[0].digest==="sha256:"+spec.parent.artifact.sha256&&provider.artifacts[0].workflow_run.head_sha===spec.parent.source_commit&&provider.artifacts[0].workflow_run.id===spec.parent.run_id);
  check("current279_complete_binding_identity",spec.parent.binding.computed_git_blob==="6784cab301613d508406655e53e3a5fd3b567483"&&spec.parent.binding.bytes===75502&&spec.parent.payload_files===255&&spec.parent.zip_files===256);
  check("retained_inner273_complete_identity",spec.retained_inner.member==="original/original273.zip"&&spec.retained_inner.record.bytes===2323165684&&spec.retained_inner.record.sha256==="8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d");
  check("status_source_review_not_native_acceptance",x.native_acceptance===null&&x.current_source===null&&x.current_base===null&&x.current_run===null);
  return {
    schema:"P196.Root179.Fixed22Native.IndependentChecks.v1",status:"PASS",
    checks_passed:checks.length,checks,
    scope:{runtime_files:14,inverse_files:14,inverse_stages:16,inverse_positions:16,retained_modules:15,retained_products:105,fresh_modules:22,fresh_firsts:22,full_endpoints:24,explicit_arguments:382,fresh_products:154,final_products:259,mathematical_source_nodes:35,custody_source_nodes:37,current_paths:paths.size,sparse_patterns:patterns.length},
    source_only:true,python_execution:false,native_execution:false,original_acquisitions:0,
    raw_parent_qualification:"Four recovered original279 raw receipts are read; current279 artifact, binary products, raw ledger, after record, compiler streams and complete binding remain unacquired and are authenticated by the reviewed future runtime.",
    authorship_qualification:x.authorship_qualification,
    ledger_exercises:"Synthetic maps exercise only the literal exact-extension predicate; no map is claimed to be the original ledger or current measured keys.",
    runtime_authority:{source_commit:null,base_commit:null,run_id:null,job_id:null,acceptance:null}
  };
}
