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


function reviewPrepared285(I) {
 const checks=[],F=I.files,O=I.prior_files,B=P196RawDataBytes;
 const hashcache=new Map(),id=s=>{if(!hashcache.has(s))hashcache.set(s,{git_blob:gitBlob(s),bytes:utf8(s).length,sha256:sha256Text(s)});return hashcache.get(s);};
 function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;const x=Object.keys(a).sort(),y=Object.keys(b).sort();return x.length===y.length&&x.every((k,i)=>k===y[i]&&eq(a[k],b[k]));}
 function ck(name,pass,evidence){checks.push({id:name,pass:!!pass,...(evidence===undefined?{}:{evidence})});}
 const has=(s,...xs)=>xs.every(x=>s.includes(x)),count=(s,t)=>s.split(t).length-1;
 const data=s=>JSON.parse(s.split("r'''")[1].split("'''")[0]),T=data(F["target_constants.py"]),OT=data(O["target_constants.py"]),S=JSON.parse(F["original285-spec.json"]),P=JSON.parse(F["original279-spec.json"]),M=JSON.parse(F["candidate-inputs.json"]),H=JSON.parse(I.historical285_manifest);
 const report=B.parseLosslessJSON(I.raw285_report).value,intake=B.parseLosslessJSON(I.raw285_intake).value;
 const rec=s=>({bytes:id(s).bytes,computed_git_blob:id(s).git_blob,sha256:id(s).sha256});
 function funcs(s){const m=[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)],r={};for(let i=0;i<m.length;i++){let e=i+1<m.length?m[i+1].index:s.indexOf("\nif __name__",m[i].index);if(e<0)e=s.length;r[m[i][1]]=s.slice(m[i].index,e).trimEnd();}return r;}
 const reader=F["original285_authority.py"],core=F["restore_inputs.py"],fetch=F["fetch_original285.py"],collector=F["collect_evidence.py"],preflight=F["preflight.py"],workflow=F["workflow.yml"];
 const rf=funcs(reader),cf=funcs(core),of=funcs(O["restore_inputs.py"]),inf=funcs(F["corridor_inputs.py"]),oinf=funcs(O["corridor_inputs.py"]),pf=funcs(F["original279_authority.py"]),opf=funcs(O["original279_authority.py"]);
 const helpers=JSON.parse(core.slice(core.indexOf("HELPER_BLOBS = ")+15,core.indexOf("\nINPUTS_BLOB")));
 const expectedPins={
 "target_constants.py":"c870d40938435d18cebd60da59de5ccb1a3f77a4",
 "corridor_inputs.py":"46312771e7f279337d39cb422c712fb9e6918bb4",
 "original279-spec.json":"b4f0f47b992e18c52b7aa78f2aad3fee95bdafe8",
 "original279_authority.py":"4cda97337d38213786ef5ecea50df937a8d02644",
 "original285-spec.json":"fab7616b8d010504afbe8e67e44915d95465dc6e",
 "original285_authority.py":"a2af43a8b2a9ab49d2fd90ece2de0a97fad2d4c6",
 "original285-provider.json":"1d1641c9cb59fa906e9e9c22e1374397e38908df",
 "fetch_original285.py":"d9d737f17653bd6cefb94f52ae09dc3fb31969bc",
 "collect_evidence.py":"a2461b23bab748f519ef371411895c2c96e3a1fa",
 "preflight.py":"30b6d09726e9c6d86fa7545ebd17b496b1fe8c61",
 "restore_inputs.py":"13c72a90d46f987b8653aa9e043eca76b231b31b",
 "candidate-inputs.json":"45f1f1cd8b53f234470ad8f2f8d677271ab94df2",
 "workflow.yml":"d4e057336dce7e2a30beb28b2ab42d499f959bbc",
 "Registry.json":"70794ade0c79891d5177c8f703eba0b1626d659f",
 "run_imported_audits.py":"f4da2bbd97a7d288ef63b0b68faaebc88fc1d96e",
 "check.py":"db86496fe6c1f85fa3b86189eec91c53f645b4ee"};
 ck("scope.exact16_selected_bodies",eq(Object.keys(F).sort(),Object.keys(expectedPins).sort()));
 for(const[n,pin]of Object.entries(expectedPins))ck("source.selected."+n,id(F[n]).git_blob===pin&&eq(id(F[n]),I.source_records[n]));
 for(const[n,s]of Object.entries(O))ck("source.prior."+n,eq(id(s),I.prior_source_records[n]));
 for(const[n,pin]of Object.entries(helpers))ck("helper.exact."+n,id(F[n]).git_blob===pin);
 ck("helper.full13_map",Object.keys(helpers).length===13&&eq(M.helper_blobs,helpers));
 ck("helper.current_CORE_and_NULL_manifest",M.restorer_source_git_blob===id(core).git_blob&&M.base_commit===null);
 ck("historical.original279_spec_unchanged",F["original279-spec.json"]===O["original279-spec.json"]);
 ck("historical.original279_reader_one_pin",O["original279_authority.py"].replace('INPUTS_BLOB = "7ab97c3d41382256ec86432a29b9b3505957b267"','INPUTS_BLOB = "46312771e7f279337d39cb422c712fb9e6918bb4"')===F["original279_authority.py"]);
 ck("historical.all18_accepted_reader_functions_literal",Object.keys(pf).length===18&&eq(pf,opf));
 for(const n of ["regular_bytes","require_bound_parent_spec","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","runtime_paths","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","measured_compiler","compiler_observation_record","validate_full_imported"])ck("core.inherited."+n,cf[n]===of[n]);
 for(const n of ["require","git_blob","record","_relative","_stable","regular_bytes","parse_json","check_record","source_path","build_paths","_load_constants","validate_packet_sources","validate_checkout_sources","require_fresh_products_absent"])ck("inputs.inherited."+n,inf[n]===oinf[n]);
 ck("source.unchanged_full_imported_runner",F["run_imported_audits.py"]===O["run_imported_audits.py"]);
 ck("source.unchanged_final_checker",F["check.py"]===O["check.py"]);
 ck("source.unchanged_registry",F["Registry.json"]===O["Registry.json"]);
 const changedOld=Object.keys(OT).filter(k=>!eq(OT[k],T[k]));
 ck("constant.only_selected_source_rebinding",eq(changedOld.sort(),["APPLICATION_BLOBS","APPLICATION_SOURCE_GRAPH","APPLICATION_SOURCE_INPUTS"]));
 const failed=S.historical.failed_module;
 ck("constant.only_one_source_hash_changed",Object.keys(OT.APPLICATION_BLOBS).filter(k=>OT.APPLICATION_BLOBS[k]!==T.APPLICATION_BLOBS[k]).join("")===failed&&OT.APPLICATION_BLOBS[failed]==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"&&T.APPLICATION_BLOBS[failed]==="d109976d9f33b38c40453a4758911400c616c729");
 ck("scope.unchanged22_24_382",T.APPLICATION_MODULES.length===22&&T.APPLICATION_AUDITS.length===24&&Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((a,b)=>a+b,0)===382);
 ck("scope.frozen_full_types_and_audits",eq(OT.APPLICATION_PUBLIC_TYPES,T.APPLICATION_PUBLIC_TYPES)&&eq(OT.APPLICATION_RESULT_TYPES,T.APPLICATION_RESULT_TYPES)&&eq(OT.APPLICATION_IMPORTED_AUDIT_INPUTS,T.APPLICATION_IMPORTED_AUDIT_INPUTS));
 const cache=T.APPLICATION_COMPILE_CACHE_MODULES,newbuild=T.APPLICATION_NEW_BUILD_MODULES,accepted=T.APPLICATION_ACCEPTED_MODULES;
 ck("scope.21_cache_one_repair",cache.length===21&&eq(newbuild,[failed])&&eq(cache,T.APPLICATION_MODULES.filter(m=>m!==failed)));
 ck("scope.closed_cache_dependencies",cache.every(m=>T.APPLICATION_SOURCE_GRAPH.find(r=>r.module===m).imports.every(d=>d==="Std"||cache.includes(d)||accepted.includes(d))));
 ck("scope.accepted105_compiled147_protected252_final259",accepted.length===15&&T.APPLICATION_RETAINED_PRODUCT_PATHS.length===105&&T.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS.length===147&&T.APPLICATION_NEW_BUILD_PRODUCT_PATHS.length===7&&T.APPLICATION_PROTECTED_PRODUCT_PATHS.length===252&&eq(T.APPLICATION_PROTECTED_PRODUCT_PATHS,[...T.APPLICATION_RETAINED_PRODUCT_PATHS,...T.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS]));
 ck("scope.failed_partial_never_admitted",!T.APPLICATION_PROTECTED_PRODUCT_PATHS.includes(S.historical.failed_partial_product)&&T.APPLICATION_NEW_BUILD_PRODUCT_PATHS.includes(S.historical.failed_partial_product));
 ck("scope.current_after259",T.CACHE_REUSE_SCOPE.final_products===259&&T.CACHE_REUSE_SCOPE.first_replays===22&&T.CACHE_REUSE_SCOPE.new_builds===1&&T.CACHE_REUSE_SCOPE.failed_products_admitted===0);


 ck("parent.outer285_exact",S.parent.source_commit==="b36eb89c0e307a72a113fda418a4e5722a0d23ed"&&S.parent.base_commit==="19efdc558725ef265f5e2a63e03f96a36b866a4c"&&S.parent.run_id===51995312297&&S.parent.job_id===160762692899&&S.parent.run_attempt===1&&S.parent.terminal_conclusion==="failure");
 ck("parent.outer285_artifact_exact",S.parent.artifact.id===17930293016&&S.parent.artifact.bytes===2432071468&&S.parent.artifact.sha256==="d3e8b62cb02ce8c6cecf1626da5f1c1b2dedef1a9aada7427dfe825f2bd3e352"&&S.parent.payload_files===401&&S.parent.zip_files===402&&S.parent.missing.length===12&&eq(S.parent.custody_errors,[]));
 ck("parent.retained279_exact",eq(S.retained_inner.artifact,P.parent.artifact)&&S.retained_inner.member==="original/original279.zip"&&S.retained_inner.separate_provider_acquisitions===0&&S.retained_inner.kept_inside_whole285===true);
 ck("parent.no_nested_archive_collision",new Set([...Object.values(S.runtime),...["zip_name","view_name","binding_name"].map(k=>P.runtime[k])]).size===8&&eq([S.runtime.download_receipt,S.runtime.selection_receipt],[P.runtime.download_receipt,P.runtime.selection_receipt]));
 ck("parent.strict_limits_inherited",eq(S.limits,P.limits)&&eq(S.compiler_observation,P.compiler_observation));
 const provider=JSON.parse(F["original285-provider.json"]),art=provider.artifacts[0],pa=S.parent.artifact;
 ck("parent.saved_provider_raw_fields",eq(Object.keys(provider),["artifacts"])&&provider.artifacts.length===1&&art.id===pa.id&&art.name===pa.name&&art.size_in_bytes===pa.bytes&&art.digest==="sha256:"+pa.sha256&&art.url===pa.api_url&&art.archive_download_url===pa.archive_download_url&&art.expired===false&&art.workflow_run.id===S.parent.run_id&&art.workflow_run.head_sha===S.parent.source_commit);
 const h=S.historical;
 ck("historical.report_exact_bytes",eq(rec(I.raw285_report),h.canonical_report));
 ck("historical.intake_exact_bytes",eq(rec(I.raw285_intake),h.intake));
 ck("historical.bound_manifest_exact_bytes",eq(rec(I.historical285_manifest),h.manifest_record));
 ck("historical.binding_of_original_sources",eq(h.source_graph,OT.APPLICATION_SOURCE_GRAPH)&&eq(h.source_inputs,OT.APPLICATION_SOURCE_INPUTS)&&eq(h.audit_inputs,OT.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>({module:r.module,path:r.path,git_blob:r.git_blob,bytes:r.bytes}))));
 ck("historical.original_module_order_vs_report_sorted",eq(h.modules,T.APPLICATION_MODULES)&&eq(intake.target_modules,h.modules)&&eq(report.requested_build_modules,[...h.modules].sort()));
 ck("historical.only_failed_build_no_acceptance",report.status==="failed"&&eq(Object.keys(report.phases).sort(),["build","rules"])&&report.phases.rules.status==="passed"&&report.phases.build.status==="failed"&&report.phases.build.returncode===1);
 ck("historical.observed_unknown_qualifier",report.phases.build.diagnostic_tail.includes("ZeroGapActualSource35NextGrowingOutput.lean:247:4: unknown identifier 'NormalizationBridge.outer_large_overflow'"));
 ck("historical.original105_epoch",intake.retained_modules===15&&intake.retained_products===105&&intake.installed_files_including_ledger===106&&intake.accepted_input_compilations===0&&intake.accepted_input_replays===0&&intake.ledger_entries_synthesized===0&&intake.historical_controller_calls===0);
 ck("historical.protected_sources_exact",eq(intake.protected_sources,h.protected_sources));
 ck("historical.genuine_ledger11937",eq(intake.genuine_original279_ledger,T.ORIGINAL279_LEDGER)&&T.ORIGINAL279_LEDGER.bytes===11937&&T.ORIGINAL279_LEDGER.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43");
 ck("historical.accepted_keys_and_product_records",eq(intake.accepted_module_keys,T.APPLICATION_ACCEPTED_KEYS)&&eq(intake.installed_original_product_records,T.ORIGINAL279_PRODUCTS));
 ck("historical.original_full24_contract",eq(intake.full_public_types,T.APPLICATION_PUBLIC_TYPES)&&eq(intake.full_result_types,T.APPLICATION_RESULT_TYPES)&&eq(intake.explicit_argument_counts,T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS)&&eq(intake.requested_full_audits,T.APPLICATION_AUDITS));
 ck("historical.old154_absent_before",eq(intake.fresh_products_absent,T.APPLICATION_FRESH_PRODUCT_PATHS)&&eq(h.fresh_products_absent_before,T.APPLICATION_FRESH_PRODUCT_PATHS));
 ck("historical.saved_before_install_compiler",eq(intake.compiler_observation_record,h.compiler_observations["before-installation"]));
 ck("historical.original_manifest_interfaces",eq(H.helper_blobs,h.helper_blobs)&&H.restorer_source_git_blob===h.core_blob&&eq(H.current_acquisition_carrier,P.parent)&&eq(H.targets,h.source_inputs));
 ck("historical.failed_leaf_missing6_partial1",S.parent.missing.filter(n=>n.startsWith("lean/.lake/")).length===6&&T.APPLICATION_NEW_BUILD_PRODUCT_PATHS.filter(n=>n!==h.failed_partial_product).every(n=>S.parent.missing.includes(n)));
 const ctx={...T,HELPER_BLOBS:helpers,SPEC:S,restorer_blob:id(core).git_blob,base_commit:null};
 function expression(e){e=e.trim();if(e.startsWith("copy.deepcopy(")&&e.endsWith(")"))return expression(e.slice(14,-1));if(e==="None")return null;if(e==="True")return true;if(e==="False")return false;if(/^\d+$/.test(e))return Number(e);if(/^"[^\n]*"$/.test(e)&&!e.includes('" + '))return JSON.parse(e);if(e.startsWith("{"))return JSON.parse(e.replace(/\bNone\b/g,"null").replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true"));if(e.includes(" + "))return e.split(" + ").map(expression).join("");const m=/^(a\.p\.SPEC|SPEC|[A-Z_][A-Z_0-9]*|restorer_blob|base_commit)((?:\["[^"]+"\])*)$/.exec(e);if(!m)throw Error("Unsupported data expression "+e);let v=m[1]==="a.p.SPEC"?P:ctx[m[1]];if(v===undefined)throw Error("Undefined data symbol "+m[1]);for(const k of [...m[2].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1])){if(!v||typeof v!=="object"||!(k in v))throw Error("Absent data field "+e);v=v[k];}return v;}
 const mf=cf.expected_manifest,mfraw=mf.slice(mf.indexOf("    return {")+13,mf.lastIndexOf("\n    }")),fields=[...mfraw.matchAll(/^\s*"([^"]+)": (.*),$/gm)],derived={};
 for(const m of fields){derived[m[1]]=expression(m[2]);ck("manifest.field."+m[1],eq(M[m[1]],derived[m[1]]));}
 ck("manifest.full78_equality",fields.length===78&&eq(M,derived));
 const readRoots={SPEC:S,parent:S.parent,h:S.historical,manifest:H,report,intake,"p.SPEC":P},literal=[];
 for(const[root,obj]of Object.entries(readRoots)){const re=new RegExp("(?<![A-Za-z0-9_.])"+root.replace(/\./g,"\\.")+"((?:\\[\"[^\"]+\"\\])+)","g");for(const m of reader.matchAll(re)){const keys=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(v=>v[1]);let x=obj,ok=true;for(const k of keys){if(!x||typeof x!=="object"||!(k in x)){ok=false;break;}x=x[k];}literal.push({root,path:keys,offset:m.index,pass:ok});}}
 ck("runtime.reader_all185_literal_data_paths",literal.length===185&&literal.every(x=>x.pass),{occurrences:literal.length,missing:literal.filter(x=>!x.pass)});
 const all=[];
 for(const[name,body]of Object.entries(F).filter(([n])=>n.endsWith(".py"))){
  const coreAlias=["preflight.py","run_imported_audits.py","check.py"].includes(name),roots={SPEC:name==="original279_authority.py"?P:S,"a.SPEC":S,"a.p.SPEC":P,"p.SPEC":P,manifest:name==="original285_authority.py"?H:name==="original279_authority.py"?JSON.parse(I.historical279_manifest):M,HELPER_BLOBS:helpers};
  for(const[root,obj]of Object.entries(roots)){const re=new RegExp("(?<![A-Za-z0-9_.])"+root.replace(/\./g,"\\.")+"((?:\\[\"[^\"]+\"\\])+)","g");for(const m of body.matchAll(re)){const keys=[...m[1].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);let v=obj,ok=true;for(const k of keys){if(!v||typeof v!=="object"||!(k in v)){ok=false;break;}v=v[k];}all.push({file:name,root,path:keys,offset:m.index,pass:ok});}}
  for(const m of body.matchAll(/\bt\.([A-Z][A-Z0-9_]*)/g))all.push({file:name,root:coreAlias?"CORE_exports":"constants",path:[m[1]],offset:m.index,pass:m[1]in T||(coreAlias&&m[1]==="SPEC")});
 }
 ck("runtime.all485_literal_spec_manifest_constant_accesses",all.length===485&&all.every(x=>x.pass),{occurrences:all.length,missing:all.filter(x=>!x.pass)});


 const ff=funcs(fetch),col=funcs(collector);
 ck("custody.exact_binding_schema",has(rf.validate_binding,"set(b) == expected_fields",'len(files) == b["copied_files"] == 401','b["missing"] == parent["missing"]','b["custody_errors"] == []'));
 ck("custody.binding_payload_identity_schema",has(rf.validate_binding,'set(pin) == {"bytes", "sha256", "computed_git_blob"}','type(pin["bytes"]) is int','[0-9a-f]{64}','[0-9a-f]{40}'));
 ck("custody.whole_zip_names",has(rf.inspect_carrier,'set(members) == set(binding["files"]) | {"artifact-bindings.json"}','members[name].file_size == expected["bytes"]','sorted(set(binding["files"]) - {inner_name})'));
 ck("custody.zip_path_safety",has(rf.zip_members,"c._relative(name)","name.casefold() not in folded","not info.flag_bits & 1","stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG)"));
 ck("custody.raw_view_exact401",has(rf.inspect_carrier,'require(actual == wanted and len(actual) == 401','not item.is_symlink()','regular_bytes(view, name, len(raw)) == raw'));
 ck("custody.whole_archive_immutable",has(rf.inspect_carrier,"archive_identity(archive, remaining)","os.O_RDONLY | os.O_NOFOLLOW","c._stable(os.fstat(fd)) == c._stable(before)","c._stable(archive.lstat()) == c._stable(before)"));
 ck("custody.small_member_bounds",has(rf.inspect_carrier,'total_small <= SPEC["limits"]["small_members_total_bytes"]')&&has(rf.read_small_member,'remaining()'));
 ck("custody.inner279_exact_local_stream",has(rf.inspect_carrier,'stream_inner_member(z, members[inner_name]','SPEC["retained_inner"]["record"]')&&has(rf.stream_inner_member,"remaining()","os.O_EXCL","os.O_NOFOLLOW"));
 ck("custody.failure_partial_partition",has(rf.validate_binding,'set(t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS) <= set(files)','set(t.APPLICATION_RETAINED_PRODUCT_PATHS) <= set(files)','== {SPEC["historical"]["failed_partial_product"]}'));
 ck("custody.no_duplicate_preserved_inner",has(rf.validate_binding,'b["loose_duplicate_inner_archives_preserved"] is False','b["selected_raw_views_separately_preserved"] == []','b["native_acceptance_claimed_by_collector"] is False'));
 ck("authority.exact_archived_manifest_source",has(rf.validate_original285,'manifest["base_commit"] == parent["base_commit"]','manifest["helper_blobs"] == h["helper_blobs"]','manifest["targets"] == h["source_inputs"]','manifest["current_acquisition_carrier"] == p.SPEC["parent"]'));
 ck("authority.archived_protected_sources_and_absences",has(rf.validate_original285,'for name, pin in h["protected_sources"]["files"].items()','for name in h["protected_sources"]["absent_instruction_files"]','name not in binding["files"]'));
 ck("authority.actual_failed285_phases",has(rf.validate_original285,'set(report["phases"]) == {"rules", "build"}','report["phases"]["build"]["returncode"] == 1','report["requested_build_modules"] == sorted(h["modules"])'));
 ck("authority.current_historical_source_separation",has(rf.validate_original285,'if row["module"] != h["failed_module"]','require(current == row','current["git_blob"] == SPEC["source_repair"]["selected"]','current["imports"] == row["imports"]'));
 ck("authority.source_report_full_graph",has(rf.validate_original285,'report["source_modules_sha256"][row["module"]] == hashlib.sha256(raw).hexdigest()','== row["imports"]','read(row["path"]) == read(source_path(row["module"]))'));
 ck("authority.ledger_bytes_remain_original279",has(rf.validate_original285,'ledger_raw == accepted["ledger_raw"] and record(ledger_raw) == t.ORIGINAL279_LEDGER'));
 ck("authority.all105_products_equal_accepted279",has(rf.validate_original285,'for name, raw in accepted["products"].items()','require(read(name) == raw','p.validate_fingerprints(intake["installed_dependency_fingerprints"]'));
 ck("authority.historical105_intake_explicit",has(rf.validate_original285,'intake["retained_modules"] == 15 and intake["retained_products"] == 105','intake["installed_files_including_ledger"] == 106','intake["original_authority"] == accepted["summary"]','intake["accepted_module_keys"] == accepted["keys"]'));
 ck("authority.historical279_acquisition_not_current",has(rf.validate_original285,'download["current_parent_acquisitions"] == download["original279_acquisitions"] == 1','intake["acquisition"] == acquisition','parse_json(preparation_raw, "Original285 full preparation") == expected_preparation'));
 ck("cache.selected147_only",has(rf.validate_original285,'cache_products = {name: read(name) for name in t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS}','len(cache_products) == 147 and not set(cache_products) & set(t.APPLICATION_NEW_BUILD_PRODUCT_PATHS)'));
 ck("cache.seven_nonempty_members",has(rf.validate_original285,'len(names) == 7 and set(names) <= set(cache_products)','all(len(cache_products[name]) > 0 for name in names)'));
 ck("cache.authenticated_trace_no_invented_field",has(rf.validate_original285,'trace = parse_json(cache_products[trace_name]','isinstance(trace, dict) and len(trace) > 0','No schema fields are invented.'));
 ck("cache.recursive_failure_trace_rejection",has(rf.validate_original285,'item.get("level") not in ("error", "fatal")','"sorryAx" not in item and "error: Lean exited with code" not in item','pending.extend(item.values())','pending.extend(item)'));
 ck("cache.hash_record_bound",has(rf.validate_original285,'len(raw) <= 128 and raw.decode("ascii", errors="strict").strip() != ""'));
 ck("cache.real_object_keys",has(rf.validate_original285,'p.module_key_from_products(cache_products, module)','trace_records[module] = record(cache_products[trace_name])')&&has(pf.module_key_from_products,'hashlib.sha256','t.TOOLCHAIN','".olean"','".trace"'));
 ck("cache.no_acceptance_or_dependency_escape",has(rf.validate_original285,'module not in accepted["ledger"]','dep in set(t.APPLICATION_ACCEPTED_MODULES) | set(h["cache_modules"])','"COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"'));
 ck("authority.live_dual_token",has(rf.require_live_authority,'authority.get("_token") is _LIVE_AUTHORITY','p.require_live_authority(authority["_accepted_live"])','not set(authority["ledger"]) & set(t.APPLICATION_MODULES)'));
 ck("authority.auth_token_only_after_complete_inputs",rf.authenticate_inputs.indexOf("inspect_carrier")<rf.authenticate_inputs.indexOf("p.authenticate_inputs")&&rf.authenticate_inputs.indexOf("validate_original285")<rf.authenticate_inputs.indexOf('return {"_token"'));
 ck("authority.merge252_and_no_key_union",has(rf.authenticate_inputs,'products = {**accepted["products"], **cache["products"]}','"keys": accepted["keys"]','"cache_keys": cache["keys"]','"ledger_raw": accepted["ledger_raw"], "ledger": accepted["ledger"]'));
 ck("installation.live_exact_bytes",has(cf.install_exact,'a.require_live_authority(authority)','raw == expected','name in set(APPLICATION_PROTECTED_PRODUCT_PATHS) | {LEDGER}','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW'));
 ck("installation.initial154_absent",cf.prepare_restore_admit.indexOf("c.require_fresh_products_absent(root)")<cf.prepare_restore_admit.indexOf("a.authenticate_inputs(root, remaining)"));
 ck("installation.strict_compiler_before_copy",cf.prepare_restore_admit.indexOf('measured_compiler(root, "before-installation")')<cf.prepare_restore_admit.indexOf('install_exact(root, name, raw, authority)'));
 ck("installation.no_source_or_ledger_mutation",has(cf.prepare_restore_admit,'len(install) == 253 and len(authority["products"]) == 252','regular_bytes(root, LEDGER) == authority["ledger_raw"]','c.require_new_build_products_absent(root)'));
 ck("installation.actual252_stat_epoch",has(cf.prepare_restore_admit,'before = fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)','len(before) == 252','"installed_dependency_fingerprints": before'));
 ck("installation.failure_receipt",has(cf.prepare_restore_admit,'except BaseException as error:','state["status"] = "FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"','write_receipt(preparation, state)'));
 ck("intake.fresh_authority_and_full_types",has(cf.validate_intake,'a.require_live_authority(authority)','intake["original_authority"] == authority["summary"]','intake["full_public_types"] == APPLICATION_PUBLIC_TYPES','intake["full_result_types"] == APPLICATION_RESULT_TYPES'));
 ck("intake.all252_bytes_stats_keys",has(cf.validate_intake,'fingerprint_modules(root, APPLICATION_PROTECTED_MODULES)','len(intake["installed_dependency_fingerprints"]) == 252','== authority["cache_keys"]','for name, data in authority["products"].items()'));
 ck("intake.preparation_reconstructed",has(cf.validate_intake,'expected_preparation = {','parse_json(preparation_raw, "Complete current preparation") == expected_preparation','"initial_target_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS)'));
 ck("canonical.all22_requested",has(cf.validate_current_canonical,'report["requested_build_modules"] == sorted(APPLICATION_MODULES)','report["phases"]["build"]["selected_module_count"] == 22'));
 ck("canonical.all22_first_no_unchanged_credit",has(cf.validate_current_canonical,'replay["module_count"] == replay["requested_replay_count"] == 22','replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0','replay["accepted_module_keys"] == keys'));
 ck("canonical.cache21_same_first_objects",has(cf.validate_current_canonical,'{m: keys[m] for m in APPLICATION_COMPILE_CACHE_MODULES} == parent["cache_keys"]'));
 ck("canonical.all24_source_axioms",has(cf.validate_current_canonical,'report["phases"]["axioms"]["endpoint_entries_checked"] == 24','audit["requested"] == APPLICATION_AUDITS','set(value) <= AXIOMS'));
 ck("canonical.strict_ledger_plus22_only",has(cf.validate_current_canonical,'ledger == {**parent["ledger"], **keys}','FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger','ledger.get(FIVE_TWO) == FIVE_TWO_KEY'));
 ck("canonical.no_old_compile_and259",has(cf.validate_current_canonical,'require(unexpected == [], "An accepted old source was compiled")','len(final) == 259','displayed_build_log_may_be_truncated'));
 ck("after.fresh_whole_auth_before_receipt_checks",cf.finish_after_and_check.indexOf("a.authenticate_inputs(root, remaining)")<cf.finish_after_and_check.indexOf("validate_intake("));
 ck("after252_to259_epoch",has(cf.finish_after_and_check,'old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 252','"all259_product_fingerprints_after": canonical["final_fingerprints"]','"all252_preinstalled_bytes_and_stat_fingerprints_unchanged": True'));
 ck("after.actual_checks_before_acceptance",cf.finish_after_and_check.indexOf("validate_current_canonical(")<cf.finish_after_and_check.indexOf("validate_full_imported(")&&cf.finish_after_and_check.indexOf("validate_full_imported(")<cf.finish_after_and_check.indexOf("acceptance_pin = write_receipt("));
 ck("after.current_only285_provider",has(cf.finish_after_and_check,'"original279_acquisitions": 0, "original285_acquisitions": 1','"old_original_provider_acquisitions": 0','"historical_semantic_controller_calls": 0'));
 ck("after.failure_no_acceptance",has(cf.finish_after_and_check,'except BaseException as error:','"acceptance_claimed": False','write_receipt(failure_path, failure)'));
 ck("fetch.strict_compiler_first",ff.main.indexOf("require_preacquisition_compiler(root, tmp)")<ff.main.indexOf("_archive_response(token)"));
 ck("fetch.one_outer_request_site",count(ff.main,"_archive_response(token)")==1&&has(ff.main,'receipt["archive_endpoint_request_count"] = receipt["current_parent_acquisitions"] = 1','receipt["original285_acquisitions"] = 1','"original279_acquisitions": 0'));
 ck("fetch.no_overwrite_or_path_collision",has(ff.main,'len(set(protected)) == len(protected)','not path.exists() and not path.is_symlink()','os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW'));
 ck("fetch.exact_stream_then_auth_views",has(ff.main,'total == parent["artifact"]["bytes"] and sha.hexdigest() == parent["artifact"]["sha256"]','partial.replace(archive)','a.prepare_raw_views(root, remaining)'));
 ck("fetch.failure_keeps_archive",has(ff.main,'except BaseException as error:','"complete_outer_archive_present": archive.is_file()','"partial_outer_archive_present": partial.is_file()'));
 ck("collector.accounting_before_hash",col.main.indexOf("preserve_acquisition_accounting")<col.main.indexOf("preserve_archive")&&has(collector,"CURRENT_ACQUISITIONS = None"));
 ck("collector.measured_or_unknown_count",has(col.preserve_acquisition_accounting,'type(count) is int and count in (0, 1)','receipt["original279_acquisitions"] == 0','CURRENT_ACQUISITIONS = count'));
 ck("collector.compiler_first",col.main.indexOf("preserve_compiler_observations")<col.main.indexOf("preserve_archive"));
 ck("collector.early_hardlink_before_hash",col.preserve_archive.indexOf('target = link_before_hash(archive, name)')<col.preserve_archive.indexOf("a.archive_identity(archive, remaining)")&&has(col.preserve_archive,'UNVERIFIED[diagnostic_name] = {','"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"'));
 ck("collector.incomplete_zip_retained_before_hash",col.preserve_archive.indexOf("target = link_before_hash(partial, name)")<col.preserve_archive.indexOf("sha = hashlib.sha256()"));
 ck("collector.single_whole285_only",has(col.preserve_archive,'output_path("original/original285.zip")')&&!has(col.preserve_archive,'output_path("original/original279.zip")'));
 ck("collector.raw_receipt_export",has(col.export_current_raw,'base64.b64encode','c.record(raw) == pin','"raw_json_reserialized": False')&&has(col.preserve_current,'for module in [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]:','names.update(c.build_paths(module))'));


 const A=I.author_fixture,J=A.inverse,pool=J.source_pool,txt=pin=>pool[pin].text;
 for(const [pin,row] of Object.entries(pool))ck("inverse.pool."+pin,eq(rec(row.text),row.record)&&id(row.text).git_blob===pin);
 let stageTotal=0,componentTotal=0;
 function replayJournal(row,label){
   let cur=txt(row.before_file),ok=true;
   for(const [i,s] of row.stages.entries()){
     const before=s.before_ref?txt(s.before_ref):s.before,after=s.after_ref?txt(s.after_ref):s.after;
     const at=s.offset_utf16;
     ok=ok&&id(cur).git_blob===s.before_file&&Number.isSafeInteger(at)&&at>=0&&cur.slice(at,at+before.length)===before;
     const next=cur.slice(0,at)+after+cur.slice(at+before.length);
     ok=ok&&id(next).git_blob===s.after_file;
     ck(label+".forward."+i,ok,{before:s.before_file,after:s.after_file,offset_utf16:at});
     cur=next;
   }
   ck(label+".complete_forward",ok&&cur===txt(row.after_file));
   for(let i=row.stages.length-1;i>=0;i--){
     const s=row.stages[i],before=s.before_ref?txt(s.before_ref):s.before,after=s.after_ref?txt(s.after_ref):s.after,at=s.offset_utf16;
     ok=ok&&id(cur).git_blob===s.after_file&&cur.slice(at,at+after.length)===after;
     cur=cur.slice(0,at)+before+cur.slice(at+after.length);
     ok=ok&&id(cur).git_blob===s.before_file;
   }
   ck(label+".complete_inverse",ok&&cur===txt(row.before_file));
 }
 for(const row of J.files){replayJournal(row,"inverse.file."+row.name);stageTotal+=row.stages.length;}
 for(const [n,row] of J.component_derivations.entries()){replayJournal(row,"inverse.component."+n);componentTotal+=row.stages.length;}
 ck("inverse.complete18_33_78",J.files.length===18&&Object.keys(A.inventory.files).length===16&&stageTotal===33&&J.stage_count===33&&J.position_count===33&&componentTotal===78&&J.component_derivation_stage_count===78);
 ck("inverse.published_identity",id(JSON.stringify(J,null,2)+"\n").git_blob==="da1598fbebcacd660b61986305fc3728d3d3942b");
 for(const [name,row] of Object.entries(A.inventory.files)){
  const j=J.files.find(x=>x.name===name);
  ck("inverse.selected."+name,!!j&&j.after_file===row.git_blob&&F[name]===txt(j.after_file)&&id(F[name]).bytes===row.bytes&&id(F[name]).sha256===row.sha256);
 }
 ck("inverse.old279_download_history_only",!F["fetch_original279.py"]&&!F["original279-provider.json"]&&J.files.filter(x=>["fetch_original279.py","original279-provider.json"].includes(x.name)).every(x=>x.before_file===x.after_file&&x.stages.length===0));
 const graph=T.APPLICATION_SOURCE_GRAPH,sourceMap=Object.fromEntries(A.source_cohort.sources.map(x=>[x.module,x]));
 ck("cohort.35_read_bodies",A.source_cohort.sources.length===35&&Object.keys(sourceMap).length===35&&A.source_cohort.audits.length===22);
 for(const row of A.source_cohort.sources){
  const g=graph.find(x=>x.module===row.module),imports=[...row.raw.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
  ck("cohort.source."+row.module,!!g&&eq(rec(row.raw),row.record)&&g.git_blob===row.record.computed_git_blob&&g.bytes===row.record.bytes&&eq(imports,g.imports));
 }
 ck("cohort.current_graph37_retains_two_unrelated",graph.length===37&&T.APPLICATION_COMPILE_CLOSURE.length===35&&graph.filter(x=>!sourceMap[x.module]).length===2&&graph.filter(x=>!sourceMap[x.module]).every(x=>T.NATIVE2_RETAINED_MODULES.includes(x.module)));
 const closure=T.APPLICATION_COMPILE_CLOSURE,pos=Object.fromEntries(closure.map((m,i)=>[m,i]));
 ck("cohort.35node_topological_import_closure",new Set(closure).size===35&&closure.every(m=>sourceMap[m]&&sourceMap[m].imports.every(d=>d==="Std"||(d in pos&&pos[d]<pos[m]))));
 function explicitArguments(header){
  let level=0,brace=0,start=-1,total=0,stop=-1;
  for(let i=0;i<header.length;i++){
   const ch=header[i];
   if(ch==="{"&&level===0)brace++;
   if(ch==="}"&&level===0)brace--;
   if(ch==="("){if(level===0&&brace===0)start=i;level++;}
   else if(ch===")"){level--;if(level===0&&start>=0&&brace===0){const a=header.slice(start+1,i),c=a.indexOf(":");if(c<0)throw Error("Unannotated public binder");total+=a.slice(0,c).trim().split(/\s+/).length;start=-1;}}
   else if(ch===":"&&level===0&&brace===0){stop=i;break;}
  }
  if(stop<0||level!==0||brace!==0)throw Error("Full public header delimiter missing");
  return {count:total,result:header.slice(stop+1).trim()};
 }
 let endpointCount=0,argCount=0;
 for(const row of T.APPLICATION_IMPORTED_AUDIT_INPUTS){
  const arow=A.source_cohort.audits.find(x=>x.module===row.module),source=sourceMap[row.module].raw;
  ck("cohort.audit_identity."+row.module,!!arow&&id(arow.raw).git_blob===row.git_blob&&id(arow.raw).bytes===row.bytes&&eq(rec(arow.raw),arow.record)&&arow.path===row.path);
  for(let i=0;i<row.endpoints.length;i++){
   const endpoint=row.endpoints[i],header=T.APPLICATION_PUBLIC_TYPES[endpoint],fullExample=header.replace(/^theorem\s+[A-Za-z0-9_]+/,"example"),parsed=explicitArguments(header);
   ck("cohort.complete_header."+endpoint,count(source,header+T.APPLICATION_SOURCE_DELIMITERS[endpoint])===1&&row.full_example_headers[i]===fullExample&&count(arow.raw,fullExample+row.proof_delimiters[i])===1&&row.proof_delimiters[i]===T.APPLICATION_AUDIT_DELIMITERS[endpoint]);
   ck("cohort.full_arguments_and_result."+endpoint,parsed.count===row.explicit_arguments[i]&&parsed.count===T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]&&parsed.result===T.APPLICATION_RESULT_TYPES[endpoint].trim());
   endpointCount++;argCount+=parsed.count;
  }
 }
 ck("cohort.exact22_24_382",T.APPLICATION_MODULES.length===22&&endpointCount===24&&argCount===382&&eq(T.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(x=>x.endpoints),T.APPLICATION_AUDITS));
 ck("cohort.only_repaired_leaf_body",A.source_cohort.sources.filter(x=>x.module===h.failed_module).every(x=>id(x.raw).git_blob===S.source_repair.selected)&&A.source_cohort.new_mathematical_proofs===0);
 const required=new Set();
 for(const n of Object.keys(F))required.add(T.APPLICATION_PACKET+"/"+n);
 for(const m of [...T.APPLICATION_ACCEPTED_MODULES,...T.APPLICATION_MODULES])required.add("lean/"+m.replaceAll(".","/")+".lean");
 for(const row of T.APPLICATION_SOURCE_INPUTS)required.add(row.path);
 for(const row of T.APPLICATION_IMPORTED_AUDIT_INPUTS)required.add(row.path);
 for(const row of T.APPLICATION_OWNER_PINS)required.add(row.path);
 for(const n of Object.keys(intake.protected_sources.files))if(/^lean\/P196\/.*\.lean$/.test(n))required.add(n);
 for(const n of [...T.CONTROLS,T.APPLICATION_WORKFLOW,".github/workflows/verify.yml","AGENTS.md","lean/registry.d/"+T.APPLICATION_PROJECT+".json"])required.add(n);
 const R=I.current_read_closure,patterns=R.sparse_patterns;
 function covered(path){return patterns.some(p=>p==="**/AGENTS.md"?path==="AGENTS.md"||path.endsWith("/AGENTS.md"):p.endsWith("/")?path.startsWith(p.slice(1)):path===p.slice(1));}
 const sortedRequired=[...required].sort();
 ck("paths.complete135_source_reads",required.size===135&&eq(sortedRequired,R.required.map(x=>x.path).sort())&&sortedRequired.every(covered));
 for(const path of sortedRequired)ck("paths.covered."+path,covered(path));
 const ancestors=new Set();
 for(const path of sortedRequired){let p=path.split("/");p.pop();while(p.length){ancestors.add(p.join("/")+"/AGENTS.md");p.pop();}ancestors.add("AGENTS.md");}
 ck("paths.optional18_instruction_ancestors",ancestors.size===18&&eq([...ancestors].sort(),R.optional_ancestor_instruction_paths)&&[...ancestors].every(covered));
 ck("paths.exact9_sparse_patterns",patterns.length===9&&patterns.every(p=>workflow.includes("            "+p+"\n"))&&patterns.includes("/lean/")&&patterns.includes("/tools/")&&patterns.includes("/research/checkpoints/serotine90-zero-gap-predecessor/source35-next-growing-output/native285-helper-repair/"));
 ck("preflight.current25_activation_paths",has(preflight,"assert len(fresh_paths) == 23","assert len(exact_paths) == 25","assert changed == exact_paths",'assert old_manifest == comparison and old_manifest["base_commit"] is None'));
 ck("preflight.all_owner_sources_retained",has(preflight,'for module in entry["modules"]:', 'assert git("rev-parse", base + ":" + path) == t.git_blob(current), path'));
 ck("preflight.explicit_archive_different_from_runtime_scope",has(preflight,'manifest["expected_compiled_cache_modules"] == 21','manifest["expected_protected_products"] == 252','manifest["expected_first_replays"] == 22'));
 ck("workflow.preintake_ast_and_import_guard",has(workflow,'ast.parse(raw.decode("utf-8"), filename=name)','restore_inputs.py check_compiler','fetch_original285.py')&&workflow.indexOf("ast.parse")<workflow.indexOf("fetch_original285.py\n"));
 ck("workflow.strict_compiler_precedes_single_intake",workflow.indexOf("restore_inputs.py check_compiler")<workflow.indexOf("timeout 300 python3 -B "+T.APPLICATION_PACKET+"/fetch_original285.py"));
 ck("workflow.all22_changed_mode_canonical",has(workflow,'timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT"','ulimit -v 8388608','ulimit -t 1800'));
 ck("workflow.resource_limits_preserved",eq(T.RESOURCE_LIMITS,OT.RESOURCE_LIMITS)&&has(workflow,"timeout 900 python3","timeout 300 python3",'LEAN_NUM_THREADS: "1"'));
 ck("workflow.imported_then_final_then_collection",workflow.indexOf("timeout 900 python3")<workflow.indexOf("timeout 300 python3 -B "+T.APPLICATION_PACKET+"/check.py")&&workflow.indexOf("/check.py\n")<workflow.indexOf("/collect_evidence.py\n"));
 ck("workflow.no_old_fetch_execution",!workflow.includes("/fetch_original279.py")&&count(workflow,"timeout 300 python3 -B "+T.APPLICATION_PACKET+"/fetch_original285.py")===1);
 ck("workflow.always_custody_and_upload",count(workflow,"if: always()")===2&&has(workflow,"actions/upload-artifact@v4"));
 ck("auditrunner.exact24_382",has(F["run_imported_audits.py"],"sum(arguments) == 382",'receipt["full_example_count"] == 24','assert after == before and ledger_after == ledger_before'));
 ck("auditrunner.all259_and_deadlines",has(F["run_imported_audits.py"],"len(products) == len(set(products)) == 259","time.monotonic() + 900","timeout=min(60, remaining)"));
 ck("activation.exact25_no_new_scope",A.inventory.activation_path_count===25&&eq(A.inventory.activation_paths,[...T.APPLICATION_MODULES.map(m=>"lean/"+m.replaceAll(".","/")+".lean"),"lean/registry.d/"+T.APPLICATION_PROJECT+".json",T.APPLICATION_PACKET+"/candidate-inputs.json",T.APPLICATION_WORKFLOW]));
 ck("qualification.no_observed_future_authority",A.current_runtime.base_commit===null&&A.current_runtime.source_commit===null&&A.current_runtime.run_id===null&&A.current_runtime.job_id===null&&A.current_runtime.artifact===null&&A.current_runtime.keys===null&&A.current_runtime.ready===false);
 ck("qualification.unseen_original_member_bytes",A.baseline_authority.original285_binding_body_read===false&&A.baseline_authority.compiled_cache_product_bytes_read===false&&A.baseline_authority.genuine_ledger_body_read===false);
 ck("qualification.no_python_AST_or_controller_execution",A.static_parse.python_executed===false&&A.static_parse.ast_executed===false&&Object.values(I.operations).every(x=>x===false));


 const Z=I.author_bundle,IX=JSON.parse(Z.index_raw),C=JSON.parse(Z.contract_raw);
 const bundlePins={input_raw:"052273cd84caae8c0e18f3893a147b2334b6dc1f",verifier:"8c98eacd07aabb4eb026804fcd3827d78472548b",result_raw:"fb682918804bbac7c928f72d3ef0c013f45a508d",index_raw:"59f6cdcc18cac4dd7d3609f0d0189b59e136d368",contract_raw:"e1a302fc7f5148647366cae5b2e3df651b9300b0",notes_raw:"a4aeb5f1d510627112f2339b535668ef2571a6e2"};
 for(const [name,pin]of Object.entries(bundlePins))ck("publication."+name,id(Z[name]).git_blob===pin);
 ck("publication.author_contract_runtime_map",Object.keys(C.runtime_files).length===16&&Object.entries(C.runtime_files).every(([n,r])=>r.git_blob===id(F[n]).git_blob));
 ck("publication.index_runtime_map",Object.keys(IX.runtime_files).length===16&&Object.entries(IX.runtime_files).every(([n,r])=>r.git_blob===id(F[n]).git_blob));
 ck("publication.scope_contract_and_index",eq(C.scope,A.inventory.scope)&&eq(IX.scope,A.inventory.scope));
 ck("publication.full_inverse_and_author_records",C.complete_inverse.git_blob===id(JSON.stringify(J,null,2)+"\n").git_blob&&C.author.checks===1298&&C.author.verifier.git_blob===id(Z.verifier).git_blob&&C.author.complete_input.git_blob===id(Z.input_raw).git_blob&&C.author.result.git_blob===id(Z.result_raw).git_blob);
 ck("publication.correct_prior_host_locator",C.historical_source_contract.prior_host==="c0153f2cef4965349cc8ee6831239b69795d6cd4"&&IX.metadata_history.before==="302d142cf6259a15500b69c0519dc42356ad54c5"&&IX.metadata_history.after===C.historical_source_contract.prior_host);
 ck("publication.actual_bound_vs_inactive_manifest",C.historical_source_contract.inert_manifest_is_not_actual_bound_receipt===true&&C.historical_source_contract.original285_actual_bound_manifest.computed_git_blob===id(I.historical285_manifest).git_blob&&C.historical_source_contract.preserved_inactive_manifest.git_blob===id(O["candidate-inputs.json"]).git_blob);
 ck("publication.same25_activation_paths",eq(C.activation.paths,A.inventory.activation_paths)&&eq(IX.activation_paths,A.inventory.activation_paths)&&C.activation.path_count===25&&IX.activation_path_count===25);
 ck("publication.future_authority_NULL",eq(C.future_runtime,A.current_runtime)&&eq(IX.future_runtime,A.current_runtime));
 ck("publication.nine_followons_excluded",C.excluded_follow_on_modules===9);
 for(const [role,row]of Object.entries(I.original279_raw))ck("prior279.raw_identity."+role,eq(rec(row.raw),row.record));
 ck("prior279.exact_scoped_prior_review",I.prior_host_review.index==="b7a599163abefd55922419e9e67e9f494d9c4868"&&A.baseline_authority.accepted279_peer==="1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c");
 const reproduced=Function(Z.verifier+";return verifyCorridor22Recovery285Source;")()(A);
 ck("author1298.exact_reproduction",JSON.stringify(reproduced,null,2)+"\n"===Z.result_raw&&reproduced.checks===1298&&reproduced.status==="PASS_SOURCE_ONLY");
 const failures=checks.filter(x=>!x.pass);
 return {
  schema:"p196-original285-recovery-independent-source-checks-v1",
  status:failures.length?"FAIL_SOURCE_REVIEW":"PASS_SOURCE_ONLY",
  checks:checks.length,failed_checks:failures.length,
  scope:{selected_runtime_files:16,historical_and_current_file_pairs:18,main_inverse_stages:33,main_inverse_positions:33,component_derivation_stages:78,accepted_modules:15,accepted_products:105,compiled_only_modules:21,compiled_only_products:147,protected_before:252,new_builds:1,pending_first_replays:22,full_endpoints:24,explicit_arguments:382,final_products:259,genuine_ledger_bytes:11937},
  source_records:expectedPins,
  runtime_data_accesses:{reader_literal_occurrences:literal.length,all_current_literal_occurrences:all.length},
  current_read_closure:{required:required.size,optional_instruction_ancestors:ancestors.size,sparse_patterns:patterns.length},
  qualification:{
   original285_archive_acquired:false,original285_binding_raw_read:false,compiled_product_bytes_read:false,
   python_executed:false,ast_executed:false,lean_executed:false,controller_executed:false,
   native_acceptance_claimed:false,base_commit:null,
   note:"Complete source, explicit data-schema and custody/phase review. All raw original binary admission remains a future hosted gate. The inherited accepted279 semantic functions and current22 full interfaces remain exact. This does not execute Python, Lean, a historical controller, or any provider action.",
   mathematical_authorship:"Reviewer previously authored two unchanged mirror-forward mathematical sources; this is a runtime/API/identity review and does not claim an independent re-proof of those sources."
  },
  author_reproduction:{checks:1298,exact:true,input:bundlePins.input_raw,verifier:bundlePins.verifier,result:bundlePins.result_raw},
  results:checks
 };
}


function verifyOriginal285RecoveryPeer(E) {
 const Z=E.author_bundle;
 if(gitBlob(Z.input_raw)!=="052273cd84caae8c0e18f3893a147b2334b6dc1f"||
    gitBlob(Z.verifier)!=="8c98eacd07aabb4eb026804fcd3827d78472548b")throw Error("Unpinned author source fixture");
 const A=JSON.parse(Z.input_raw),pool=A.inverse.source_pool,F={},O={},records={},oldRecords={};
 const norm=r=>({git_blob:r.computed_git_blob,bytes:r.bytes,sha256:r.sha256});
 for(const [name,row]of Object.entries(A.inventory.files)){
  const s=pool[row.git_blob];F[name]=s.text;records[name]=norm(s.record);
 }
 for(const row of A.inverse.files)if(row.before_file!=="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"){
  const s=pool[row.before_file];O[row.name]=s.text;oldRecords[row.name]=norm(s.record);
 }
 const I={...E.supplemental,files:F,prior_files:O,source_records:records,prior_source_records:oldRecords,
  raw285_report:A.raw_evidence.canonical.raw,raw285_intake:A.raw_evidence.intake.raw,
  historical285_manifest:A.raw_evidence.actual_manifest.raw,
  author_fixture:A,author_bundle:Z};
 return reviewPrepared285(I);
}
