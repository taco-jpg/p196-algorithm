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


function verifyEarlier1047Source(input){
 const U=P196RawDataBytes,checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),n=(s,t)=>s.split(t).length-1;
 const ck=(id,ok,detail)=>{if(!ok)throw Error(id+": "+detail);checks.push({id,pass:true,detail});};
 const R=input.records,E=input.expected;
 const pins={source:"5517c6799bca8037f4b5fa1befd76761198a623a",api:"515c03b1e8d28d293ccce365a16cf5089d4c45d2",types:"ea535cc391546100b95b5cfa44b4bc059d54a01a",audit:"b99e28939647ab0bc14f7327bd3d4b2d0995c9f0",inverse:"ff679c401b474142c864b3bce692f6e8359ff40f",growing:"8ade6612d268b071ba56e820982ca01d456c94ab",growingAPI:"6b2b21d1db70f166c301530f3f8cf0bf3c6c25e1",nongrowing:"2670034f511240240802106ffd2a3dec26328f1d",nongrowingAPI:"728bf8c4ef6cb4e1402a91d9dbd778a9ab415be7",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",tenThirteen:"50864499c100ec0ca70d3ef40dcf54af139a8561",diagnostic:"d9c552b981a56ca4b490d763c5e5d6864cdbf201",spec239:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d",parentPeer:"97f2afbe5bb306e9a56175d6ee7108db8f7385d2"};
 ck("input-schema",input.schema==="p196-earlier1047-author-input-v1","Complete literal source input.");
 ck("fourteen-record-set",eq(Object.keys(R),Object.keys(pins)),"Fourteen exact text records.");
 for(const[k,pin]of Object.entries(pins)){const r=R[k],h=U.rawIdentity(U.utf8Encode(r.content,U.LIMITS.logical_record_bytes));ck("identity-"+k,r.git_blob===pin&&h.computed_git_blob===pin&&h.bytes===r.bytes&&h.sha256===r.sha256,"Exact raw bytes, SHA256 and Git identity.");}
 const S=R.source.content,A=JSON.parse(R.api.content),T=JSON.parse(R.types.content),Q=R.audit.content,I=JSON.parse(R.inverse.content),G=JSON.parse(R.growingAPI.content),N=JSON.parse(R.nongrowingAPI.content),D=JSON.parse(R.diagnostic.content),P=JSON.parse(R.spec239.content),Peer=JSON.parse(R.parentPeer.content);
 const mod="P196.Actual196NongrowthAdjacency.ZeroGapTenFourSevenEarlierIncomingProfiles",ep=mod+".ten_four_seven_earlier_incoming_profiles";
 const args=["u","t","U","T","a","b","hu","hWidth","hEdge","ha","hb","h0","h1","h2","h3","h4"];
 ck("module-endpoint",A.module===mod&&T.module===mod&&E.module===mod&&A.endpoint===ep&&T.endpoint===ep&&E.endpoint===ep,"Exact combined public endpoint.");
 ck("primary-pins",A.source===pins.source&&A.source_bytes===R.source.bytes&&A.full_type===pins.types&&A.full_imported_audit===pins.audit,"Source/API/type/audit binding is exact.");
 ck("full16-caller",eq(A.explicit_arguments,args)&&eq(T.explicit_arguments,args)&&eq(E.arguments,args)&&A.explicit_argument_count===16&&T.argument_count===16,"All16 caller arguments, without a clock premise.");
 const prefix=E.header.slice(0,E.header.lastIndexOf(") :\n")+1),parsed=[...prefix.matchAll(/\(([^()]*)\)/g)].flatMap(m=>m[1].split(":")[0].trim().split(/\s+/));
 ck("literal-binder-parse",eq(parsed,args),"The header itself yields the exact16 binders.");
 ck("full-source-header",A.full_header===E.header&&T.full_public_header===E.header&&n(S,E.header+":= by")===1,"Complete unweakened public type.");
 ck("literal-proof-boundary",E.header.endsWith(" ")&&A.header_trailing_space===true&&A.proof_delimiter===":= by"&&n(S,E.header+" := by")===0,"Trailing-space header retains ':= by'.");
 ck("full-imported-audit",n(Q,E.header.replace("theorem ten_four_seven_earlier_incoming_profiles","example")+":= by")===1&&Q.includes("    "+args.join(" ")+"\n")&&Q.includes("#print axioms "+ep),"Complete full16 imported example and axiom query.");
 ck("audit-support-scope",Q.startsWith("import "+mod+"\n")&&Q.includes("open "+mod+"\n")&&Q.includes("open "+N.module+"\n"),"Both public support predicates resolve.");
 ck("declaration-counts",(S.match(/^theorem /gm)||[]).length===1&&(S.match(/^private theorem /gm)||[]).length===1&&(S.match(/^def /gm)||[]).length===1,"One public theorem, one private refinement, one new public profile.");
 ck("two-frozen-imports",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[G.module,N.module]),"Both frozen suppliers are directly imported.");
 for(const o of E.options)ck("option-"+o,S.includes("set_option "+o+"\n")&&Q.includes("set_option "+o+"\n"),"Source/audit retain "+o+".");
 ck("ordinary-source",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom |#eval|skipKernelTC/m.test(S),"No unchecked proof device or added axiom.");
 ck("no-redundant-decide",!/\bdecide\b/.test(S),"No extra ground decision tactics.");
 ck("same-physical-caller",prefix.includes("(hu : Admissible U u)")&&prefix.includes("(hWidth : nextWidth u U = T)")&&prefix.includes("(hEdge : ∀ i, i < T → nextColumns u U i = t i)"),"Same admissible input, exact width, full target edge.");
 ck("five-target-fields",[["h0","10"],["h1","4+9*a"],["h2","7+9*b"],["h3","4"],["h4","9"]].every(([h,v],i)=>prefix.includes("("+h+" : t "+i+" = "+v+")")),"All five exact target coefficients remain explicit.");
 ck("no-clock-room-age-premise",!/\(h(?:G|NG)\s*:|\(h\w*\s*:\s*\d+\s*≤\s*[UT]\)|Canonical|orbit/.test(prefix)&&A.physical_scope.caller_clock_premise===false&&A.physical_scope.caller_width_lower_bound===false,"Clock and room are derived; no actual ancestor is invented.");
 ck("complete-support-definitions",A.public_support_definitions.length===2&&eq(A.public_support_definitions,T.public_support_definitions)&&A.public_support_definitions[0].full_definition===E.growing_definition&&A.public_support_definitions[1].full_definition===E.nongrowing_definition,"Both full support definitions are retained.");
 ck("new-growing-definition-literal",n(S,E.growing_definition)===1&&E.growing_definition.includes("∃ r s e z : Nat, r ≤ 1 ∧ s ≤ 1 ∧ e ≤ 1 ∧ z ≤ 1"),"All four growing ports are bounded and explicit.");
 ck("entire-ng-definition-literal",E.nongrowing_definition===N.public_support_definitions[0].full_definition&&n(R.nongrowing.content,E.nongrowing_definition)===1,"The entire six-case NG predicate is unchanged.");
 ck("growing-coefficient-vector",E.growing_definition.includes("[u 0, u 1, u 2, u 3, u 4] = [9, 14, 2+9*r, 2+9*s, 7+9*e]"),"Complete correlated growing coefficient vector.");
 ck("growing-low-vector",E.growing_definition.includes("[0, 0, 1, r, s, e]"),"All six actual low cuts are retained.");
 ck("growing-high-vector",E.growing_definition.includes("[1, 1, r, s, e, z]"),"All six actual high cuts, including free actual z, are retained.");
 ck("public-clock-alternatives",E.header.includes("(carry u U = 0 ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b)")&&E.header.includes("(carry u U = 1 ∧ U+1 = T ∧ GrowingTenFourSevenFiveCellProfile u U a b)"),"Both complete clock/width/profile branches are returned.");
 ck("supplier-g-header",A.reused_suppliers[0].full_header===G.full_header&&n(R.growing.content,G.full_header+":= by")===1&&G.explicit_argument_count===15,"The frozen growing full15 interface is literal.");
 ck("supplier-ng-header",A.reused_suppliers[1].full_header===N.full_header&&n(R.nongrowing.content,N.full_header+":= by")===1&&N.explicit_argument_count===17,"The frozen nongrowing full17 interface is literal.");
 ck("one-g-supplier-call",n(S,"\n    growing_ten_four_seven_incoming_profile\n")===1&&S.includes("u t U T a b hu hWidth hEdge hG ha hb h0 h1 h2"),"Growing first-three profile is reused once on the same edge.");
 ck("one-ng-supplier-call",n(S,"\n      nongrowing_ten_four_seven_incoming_profile\n")===1&&S.includes("u t U T a b hu hWidth hEdge hNG ha hb h0 h1 h2 h3 h4"),"The entire nongrowing result is reused once.");
 ck("private-full17-boundary",n(S,E.private_header+":= by")===1&&E.private_header.includes("5 ≤ U ∧ 6 ≤ T ∧ U+1 = T"),"Private refinement keeps all physical inputs and the exact growing width.");
 ck("actual-prefix-cut-projections",n(S,"List.cons.inj")===7&&S.includes("have hl3 : carry u 3 = r")&&S.includes("have hr2 : carry u (U-2) = r"),"Actual low/high list facts are projected from the frozen theorem.");
 ck("width-three-exclusion",S.includes("have hIndex : U-1 = 2 := by omega")&&S.includes("rw [hIndex, hu0, hu2] at hSym"),"U3 reflects the actual third coefficient to outer9.");
 ck("width-four-exclusion",S.includes("have hIndex : U-1-1 = 2 := by omega")&&S.includes("rw [hIndex, hu1, hu2] at hSym"),"U4 reflects the actual third coefficient to14.");
 ck("growing-room-before-use",S.indexOf("have hU5 : 5 ≤ U")<S.indexOf("have hOut3")&&S.indexOf("have hU5 : 5 ≤ U")<S.indexOf("have hOut4"),"U≥5 precedes both new active columns.");
 ck("two-same-target-transports",S.includes("(hEdge 3 (by omega)).trans h3")&&S.includes("(hEdge 4 (by omega)).trans h4"),"Both additional outputs use the same supplied full edge.");
 ck("actual-new-carry-bounds",n(S,"carry_bounded u U hu.2.2.1 ")===6,"Five new port bounds plus the actual top-carry split.");
 ck("two-actual-backward-laws",n(S,"(folded_carry_transition u U ")===2&&S.includes("u U 3 (by omega) hu.2.2.2.1")&&S.includes("u U 4 (by omega) hu.2.2.2.1"),"Actual reflected transitions at columns3/4.");
 ck("two-delayed-emission-laws",n(S,"next_column_overflow_interior u U ")===2,"Actual growing delayed emission at columns3/4.");
 for(const [id,s]of [["backward3","have hIndex4 : U-1-3 = U-4 := by omega"],["previous2","have hIndexPrevious2 : U-3+1 = U-2 := by omega"],["backward4","have hIndex5 : U-1-4 = U-5 := by omega"],["previous3","have hIndexPrevious3 : U-4+1 = U-3 := by omega"]])ck("index-"+id,S.includes(s),"Exact concrete index normalization.");
 ck("fourth-normalized-rewrite",S.includes("rw [hOut3, hIndexPrevious2, hr2, hu2, hl3] at hStep3")&&S.includes("u 3 = 2+9*carry u (U-3) ∧ carry u 4 = carry u (U-3)"),"Fourth-cell equation preserves and cancels the inherited actual r.");
 ck("fifth-normalized-rewrite",S.includes("rw [hOut4, hIndexPrevious3, hFourth.1, hFourth.2] at hStep4")&&S.includes("u 4 = 7+9*carry u (U-4) ∧ carry u 5 = carry u (U-4)"),"Fifth-cell equation preserves the actual fourth port.");
 ck("actual-fourth-fifth-bit-cases",S.includes("carry u (U-3) = 0 ∨ carry u (U-3) = 1")&&S.includes("carry u (U-4) = 0 ∨ carry u (U-4) = 1"),"Only actual bounded reflected carries are split.");
 ck("actual-port-witnesses",S.includes("refine ⟨ha0, hb0, r, carry u (U-3), carry u (U-4), carry u (U-5),")&&S.includes("hr, hr3Bound, hr4Bound, hr5Bound"),"All existential ports are carried by the same row.");
 ck("three-returned-vectors",S.includes("simp only [hu0, hu1, hu2, hFourth.1, hFifth.1]")&&S.includes("simp only [hl0, hl1, hl2, hl3, hFourth.2, hFifth.2]")&&S.includes("simp only [hG, hr1, hr2]"),"All three correlated vectors use actual equalities.");
 ck("actual-top-clock-split",E.public_proof.includes("carry_bounded u U hu.2.2.1 U (Nat.le_refl U)")&&E.public_proof.includes("carry u U = 0 ∨ carry u U = 1"),"The public result adds no caller clock assumption.");
 ck("whole-public-composition",n(S,E.public_proof)===1&&E.public_proof.includes("Or.inl ⟨hNG, hUT, hProfile⟩")&&E.public_proof.includes("Or.inr ⟨hG, hUT, hProfile⟩"),"Each whole supplier profile is returned without filtering.");
 const ng=D.result.filter(r=>r.growing===0).flatMap(r=>r.paths.map(x=>({a:r.a,b:r.b,prefix:x.xs,low:x.low,high:x.high})));
 const gr=D.result.filter(r=>r.growing===1).flatMap(r=>r.paths.map(x=>({a:r.a,b:r.b,prefix:x.xs,low:x.low,high:x.high})));
 ck("saved-record-counts",ng.length===6&&gr.length===16&&eq(E.growing_rows,gr)&&eq(E.nongrowing_rows,ng),"Only the22 supplied records are compared.");
 ck("ng-profiles-retained",eq(A.conclusions.nongrowing.rows,ng)&&eq(N.conclusions.rows,ng),"All six NG profiles including both fifth alternatives remain literal.");
 gr.forEach((x,j)=>{
   const[r,s,e,z]=[x.low[3],x.low[4],x.low[5],x.high[5]];
   const formula=x.a===0&&x.b===0&&[r,s,e,z].every(k=>k===0||k===1)&&eq(x.prefix,[9,14,2+9*r,2+9*s,7+9*e])&&eq(x.low,[0,0,1,r,s,e])&&eq(x.high,[1,1,r,s,e,z]);
   const t=[10,4,7,4,9],cells=x.prefix.every((c,i)=>Math.floor((c+x.low[i])/10)===x.low[i+1]&&Math.floor((c+x.high[i+1])/10)===x.high[i]&&(c+x.low[i])%10+(i===0?1:(x.prefix[i-1]+x.high[i])%10)===t[i]);
   ck("fixed-growing-record-"+j,formula&&cells,"Five direct identities and complete correlation for supplied growing record"+j+".");
 });
 ng.forEach((x,j)=>{const t=[10,4+9*x.a,7+9*x.b,4,9];ck("fixed-ng-record-"+j,x.prefix.every((c,i)=>Math.floor((c+x.low[i])/10)===x.low[i+1]&&Math.floor((c+x.high[i+1])/10)===x.high[i]&&(c+x.low[i])%10+(c+x.high[i+1])%10===t[i]),"Five direct identities for supplied NG record"+j+".");});
 ck("no-record-generation",A.proof_scope.diagnostic_generation_reexecuted===false&&A.proof_scope.new_candidate_enumeration===0,"No new candidate enumeration.");
 const nodes=A.source_import_closure;
 ck("five-node-source-closure",nodes.length===5&&eq(nodes.map(x=>x.source),[pins.source,pins.growing,pins.nongrowing,pins.tenThirteen,pins.foundation]),"Exact five-node union source closure.");
 for(const[k,j]of [["source",0],["growing",1],["nongrowing",2],["tenThirteen",3],["foundation",4]])ck("imports-"+k,eq([...R[k].content.matchAll(/^import (.+)$/gm)].map(m=>m[1]),nodes[j].imports),"Source-derived direct imports for "+k+".");
 ck("accepted-dependency-keys",P.all_parent_keys[nodes[3].module]===nodes[3].accepted_key&&P.all_parent_keys[nodes[4].module]===nodes[4].accepted_key,"Only the existing accepted Foundation/TenThirteen keys are retained.");
 ck("disjoint-parent-peer",Peer.check_count===71&&eq(Peer.sources,[pins.growing,pins.nongrowing])&&Peer.native===null&&nodes[1].independent_peer===pins.parentPeer&&nodes[2].independent_peer===pins.parentPeer,"Both frozen suppliers have exact source-only independent71 evidence.");
 ck("four-complete-creation-stages",I.file_count===4&&I.stage_count===4&&I.position_count===4&&I.files.length===4,"Four whole-file creations.");
 I.files.forEach((f,j)=>{const k=["source","api","types","audit"][j];let x=f.before;for(const s of f.stages){if(x.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("forward");x=x.slice(0,s.position)+s.insert+x.slice(s.position+s.remove.length);}const ok=x===f.after;for(const s of [...f.stages].reverse()){if(x.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("inverse");x=x.slice(0,s.position)+s.remove+x.slice(s.position+s.insert.length);}ck("whole-inverse-"+k,ok&&x===f.before&&f.before===""&&f.after===R[k].content&&f.after_git_blob===pins[k]&&f.before_git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","Exact whole forward/inverse for "+k+".");});
 ck("suppliers-unchanged",I.parent_module_mutations===0&&I.growing_supplier_unchanged===pins.growing&&I.nongrowing_supplier_unchanged===pins.nongrowing,"Both frozen source bodies are untouched.");
 ck("current-authority-null",[A.native,A.base,A.run,A.accepted_key,T.native,I.native].every(x=>x===null),"No current native/base/run/key authority invented.");
 ck("operations-zero",Object.values(input.operations).every(x=>x===0)&&Object.values(A.operations).every(x=>x===0),"No native/provider/ref/search or frozen5 mutation.");
 ck("necessary-only",A.conclusions.necessary_only===true&&A.conclusions.full_row_realizability===false,"No full-row occurrence or realization claim.");
 return {schema:"p196-earlier1047-author-result-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,source:pins.source,full_arguments:16,clock_branches:2,nongrowing_profiles:6,growing_actual_ports:4,saved_growing_records:16,saved_nongrowing_records:6,fixed_cells:110,new_candidate_enumeration:0,source_closure_count:5,complete_files:4,complete_stages:4,operations:input.operations,native:null};
}
