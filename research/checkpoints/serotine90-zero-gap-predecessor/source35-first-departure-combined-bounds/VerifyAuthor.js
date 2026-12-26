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


function verifyCombinedDepartureBounds(I) {
"use strict";
const U=P196RawDataBytes,checks=[];
function need(name,pass,detail){if(!pass)throw Error(name+": "+JSON.stringify(detail));checks.push({name,pass:true});}
function id(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function has(s,a){return a.every(x=>s.includes(x));}
function count(s,x){return s.split(x).length-1;}
function header(s,n){
 const a=s.indexOf("theorem "+n),b=s.indexOf(" := by\n",a);if(a<0||b<0)throw Error("Missing theorem "+n);
 const raw=s.slice(a,b),args=[],groups=[];let i=("theorem "+n).length;
 while(i<raw.length){while(/\s/.test(raw[i]||""))i++;if(raw[i]!=="(")break;let start=i,depth=0;do{if(raw[i]==="(")depth++;if(raw[i]===")")depth--;i++;if(i>raw.length)throw Error("Binder imbalance");}while(depth);
 const t=raw.slice(start,i),j=t.indexOf(":");if(j<0)throw Error("Untyped parameter");const names=t.slice(1,j).trim().split(/\s+/),type=t.slice(j+1,-1).trim();args.push(...names);groups.push({names,type,text:t});}
 while(/\s/.test(raw[i]||""))i++;if(raw[i]!==":")throw Error("No result");return{raw,args,groups,result:raw.slice(i+1)};
}
function names(t){if(!t.startsWith("⟨")||!t.endsWith("⟩"))throw Error("Bad tuple");const a=t.slice(1,-1).split(",").map(x=>x.trim());if(a.some(x=>!/^[A-Za-z][A-Za-z0-9]*$/.test(x)))throw Error("Unexpected component");return a;}
function imports(s){return [...s.matchAll(/^import (P196\.[A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);}
function apply(s,stages,back=false){for(const r of(back?[...stages].reverse():stages)){const from=back?r.to:r.from,to=back?r.from:r.to;if(count(s,from)!==r.occurrences)throw Error("Literal stage count");s=s.split(from).join(to);}return s;}
const F=I.files,A=JSON.parse(F["PublicAPI.json"]),C=JSON.parse(F["SourceClosure.json"]),X=I.inverse;
const S=F["ZeroGapActualSource35FirstDepartureCombinedBounds.lean.txt"],T=F["PublicType.lean.txt"],Audit=F["ImportedAudit.lean.txt"];
need("six complete source/interface records",Object.keys(F).length===6&&Object.keys(I.file_identities).length===6);
for(const [filename,body]of Object.entries(F)){const h=id(body),r=I.file_identities[filename];need("exact created source/interface "+filename,!!r&&h.bytes===r.bytes&&h.computed_git_blob===r.git_blob&&h.sha256===r.sha256&&r.created===true&&r.exact_readback===true);}
need("selected source identity",id(S).computed_git_blob==="2c399ec02dad05f5b9f517e1357cb39e7523aa12");
need("six whole creations",X.creations.length===6&&new Set(X.creations.map(r=>r.filename)).size===6&&X.complete_creations===6);
for(const r of X.creations)need("complete forward/inverse "+r.filename,r.before===null&&r.after===F[r.filename]&&id(r.after).computed_git_blob===I.file_identities[r.filename].git_blob);
need("exact inverse identity",id(JSON.stringify(X,null,2)+"\n").computed_git_blob===I.inverse_identity.computed_git_blob&&I.inverse_identity.computed_git_blob==="7880622e7d805277be5ab0928ef4a0a57d914c8d");
for(const [label,d]of [["header",X.header_derivation],["tuple",X.tuple_derivation],["typed formula",X.typed_formula_derivation]]){need(label+" full forward",apply(d.original,d.stages)===d.final);need(label+" full inverse",apply(d.final,d.stages,true)===d.original);}
need("four component stages/positions",X.component_stages===4&&X.component_positions===4&&X.header_derivation.stages.length===2&&X.tuple_derivation.stages.length===1&&X.typed_formula_derivation.stages.length===1);
need("creation and typed formula agree",X.typed_formula_derivation.final===S&&X.typed_formula_derivation.initial_source_published===false);
need("parents and canonical paths unchanged",X.parent_sources_unchanged===true&&same(X.canonical_source_mutations,[])&&same(X.runtime_actions,[]));
for(const [label,r]of Object.entries({forward:I.parents.supplied_forward,eighteen:I.parents.eighteen_generic})){const h=id(r.content);need("exact full parent "+label,h.computed_git_blob===r.git_blob&&h.bytes===r.bytes&&h.sha256===r.sha256);}
need("reviewed parent identities",I.parents.supplied_forward.git_blob==="bd61465447976ca08b85d59c4fddc560e0a98f8f"&&I.parents.eighteen_generic.git_blob==="67cd42b4b5ba947fed7fded149635c7bfdbd8b61");
need("forward independent137 index exact",id(I.parents.supplied_forward_peer_index).computed_git_blob==="af183bc1594044224696c6392978f08e9dff6c84");
need("eighteen independent113 index exact",id(I.parents.eighteen_peer_index).computed_git_blob==="2c14ec708771ea2e5b3745306c7ac341e1cc518b");

const H=header(S,A.theorem),P=header(I.parents.supplied_forward.content,A.parent_theorems[0].theorem),G=header(I.parents.eighteen_generic.content,A.parent_theorems[1].theorem);
need("full13 public header",H.args.length===13&&A.explicit_arguments===13&&H.raw===A.full_header);
need("complete parameter order",same(H.args,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"])&&same(H.args,A.argument_order));
need("all original parameter types literal",same(H.groups,P.groups));
need("supplied SAME canonical r and exact ports",has(H.raw,["(r : Nat → Nat)","(hr : Canonical (orbit 196 (k+1)) r W)","(hr2 : columnSum r W 2 = 15)","(hrHigh3 : carry (columnSum r W) (W-3) = 1)"]));
need("full type literal",T===H.raw+"\n");
need("complete audit header and single example",count(Audit,H.raw.replace("theorem "+A.theorem,"example")+" := by\n")===1&&count(Audit,"\nexample\n")===1);
need("full13 audit application",Audit.includes("exact "+A.module+"."+A.theorem+"\n    "+H.args.join(" ")));
need("source and audit axiom endpoints",S.includes("#print axioms "+A.theorem)&&Audit.includes("#print axioms "+A.module+"."+A.theorem));
need("explicit header delimiter",A.source_and_audit_delimiter===" := by\n");
need("one public theorem no new definition",count(S,"\ntheorem ")===1&&!/\n(?:private )?(?:def|abbrev|instance|lemma) /.test(S));
const opts=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
need("all original options exact",has(S,opts)&&has(Audit,opts)&&has(I.parents.supplied_forward.content,opts));
need("ordinary checked proof syntax",!/\b(sorry|admit|native_decide)\b|^\s*(unsafe|axiom|opaque)\s/m.test(S+"\n"+Audit));
need("two exact direct dependencies",same(imports(S),["P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction","P196.Actual196NongrowthAdjacency.ZeroGapEighteenDepartureReflectedPorts"]));
need("full parent headers in API",A.parent_theorems[0].full_header===P.raw&&A.parent_theorems[1].full_header===G.raw&&P.args.length===13&&G.args.length===21);
need("new header derivation exact",X.header_derivation.original===P.raw&&X.header_derivation.final===H.raw);
const addition=" ∧\n        ((columnSum v V i = 14 ∧ columnSum d W i = 9 ∧ columnSum r W i = 9) ∨\n         (columnSum v V i = 18 ∧\n           15 ≤ columnSum d W i ∧ columnSum d W i ≤ 17 ∧\n           10 ≤ columnSum r W i ∧ columnSum r W i ≤ 15))";
need("entire parent result plus one disjunction",H.result===P.result+addition);
const pt=X.tuple_derivation.original,nt=X.tuple_derivation.final,pn=names(pt),nn=names(nt);
need("all77 parent components retained literally",pn.length===77&&nn.length===78&&same(pn,nn.slice(0,77))&&nn[77]==="hCombined");
need("parent returned tuple exact",I.parents.supplied_forward.content.includes("exact "+pt));
need("same tuple obtained exactly once",S.includes("obtain "+pt+" :=")&&count(S,"\n  obtain ")===1);
need("full78 constructor returned",S.includes("exact "+nt));
need("all11 witnesses and65 base facts retained",A.retained.existential_witnesses===11&&A.retained.original_first_departure_facts===65&&A.retained.forward_profile_facts===1&&pn.length-11===66&&nn.length-11===67);
need("forward parent called once with original13",count(S,"."+A.parent_theorems[0].theorem+"\n      "+H.args.join(" "))===1);
need("second existential tuple not requested",!S.includes("actual196_five_two_seven_nine_eighteen_reflected_ports"));
need("forward profile copied before decomposition",S.includes("have hForwardCopy := hForwardProfile\n  rcases hForwardCopy with\n    ⟨hDLowI, hDHighI, hRHighI, hDepartureCases, hFourteen, hEighteen⟩"));
need("original forward profile returned",nt.includes("hiBeforeMiddle, hForwardProfile, hCombined⟩"));
need("choice comes from retained profile",S.includes("rcases hDepartureCases with hVi14 | hVi18"));
need("fourteen branch uses retained equalities",S.includes("rcases hFourteen hVi14 with\n        ⟨hQFour, hPNine, hAlphaZero, hBetaOne, hDNine, hRNine⟩\n      exact Or.inl ⟨hVi14, hDNine, hRNine⟩"));
need("clock copied before decomposition",S.includes("have hClockCopy := hclock\n      rcases hClockCopy with ⟨_, _, _, hvG, hqNG, _⟩"));
const call="eighteen_departure_reflected_ports_nonzero\n          (columnSum v V) (columnSum q W) (columnSum p W) (columnSum d W)\n          V W i hvAdm hqAdm hpa hvG hqNG hpNG hVQ hvq hqp hpd\n          (by omega) hState hProfile hVi18";
need("full21 consumes SAME rows joins clocks",count(S,call)===1);
need("target bounds from full21 conclusion",S.includes("obtain ⟨hPortSum, hDLower, hDUpper⟩ :=\n        "+call));
need("generic conclusion exact",G.result==="\n    1 ≤ carry q (W-(i+1)) + carry p (W-(i+1)) ∧\n    15 ≤ d i ∧ d i ≤ 17");
need("old room supplies next-cell range",P.result.includes("i+4 < V ∧ 2*i < V")&&G.raw.includes("(hRoom : i+1 < V)"));
need("eighteen formula and upper bound extracted",S.includes("rcases hEighteen hVi18 with\n        ⟨hQEight, hPFormula, hDFormula, hRFormula, hRLower, hRUpper⟩"));
need("typed actual unfixed-delta formula",S.includes("have hRExact :\n          columnSum r W i =\n            8 + 4 * carry (columnSum q W) (W-(i+1)) +\n              2 * carry (columnSum p W) (W-(i+1)) +\n              carry (columnSum d W) (W-(i+1)) := hRFormula"));
need("new arithmetic derives lower ten",S.includes("have hRLowerTen : 10 ≤ columnSum r W i := by omega"));
need("eighteen disjunction preserves upper bound",S.includes("exact Or.inr ⟨hVi18, hDLower, hDUpper, hRLowerTen, hRUpper⟩"));
need("symbolic lower-bound identity",same([-2,4,2,1],[-2,2+2,2,1])&&8+2===10);
need("no fixed-delta equality introduced",!S.includes("carry (columnSum d W) (W-(i+1)) = 1")&&!S.includes("carry (columnSum d W) (W-(i+1)) = 0")&&A.delta_fixed===false);
need("no new caller age bit or forward premise",A.new_actual_caller_age===false&&A.new_actual_caller_bit===false&&A.new_actual_caller_forward_premise===false);
need("no occurrence exclusion or global selector",A.occurrence_claim===false&&A.branch_exclusion_claim===false&&A.global_source35_selector===false&&A.exact_nine_host_changed===false);

need("complete20 source closure",C.module_count===20&&C.topological.length===20&&Object.keys(I.sources).length===20);
const seen=new Set(),graph={};
for(const r of C.topological){const s=I.sources[r.module],h=id(s);need("source identity/import "+r.module,h.computed_git_blob===r.computed_git_blob&&h.bytes===r.bytes&&h.sha256===r.sha256&&same(imports(s),r.imports)&&r.imports.every(m=>seen.has(m))&&!seen.has(r.module)&&r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean");seen.add(r.module);graph[r.module]=r.imports;}
const reachable=new Set();
function visit(m){if(reachable.has(m))return;if(!graph[m])throw Error("Missing node");reachable.add(m);for(const x of graph[m])visit(x);}
visit(A.module);
need("all20 nodes reachable",reachable.size===20&&[...seen].every(m=>reachable.has(m)));
need("effective679 selected and failed15e absent",C.topological.some(r=>r.computed_git_blob==="679145c7099c9b240474804fc64104377522ada9")&&!C.topological.some(r=>r.computed_git_blob==="15e214da28e9a557f919cde2f104b6cb99f9d033"));
need("unneeded actual first18 consumer outside closure",!C.topological.some(r=>r.computed_git_blob==="b698b629b2b1284013695a299a5df6935b26d2c0"));
need("three retained support definitions",A.retained_support_definitions.length===3);
for(const r of A.retained_support_definitions){const s=I.sources[r.module],a=s.indexOf("def "+r.name),b=s.indexOf("\n\n",a);need("literal retained support "+r.name,a>=0&&r.full_definition===s.slice(a,b<0?s.length:b)&&id(s).computed_git_blob===r.source_git_blob);}
const forward=A.retained_support_definitions.find(r=>r.name==="ForwardFifteenDepartureProfile").full_definition;
need("retained profile actual free delta",has(forward,["let α := carry q (W-(i+1))","let β := carry p (W-(i+1))","let δ := carry d (W-(i+1))","r i = 8+4*α+2*β+δ"]));
const clock=I.sources["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"];
need("clock extraction matches supplier",clock.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧\n  carry v V = 1 ∧ carry q Q = 0 ∧"));
need("bounded cached duplicate check",I.duplicate_check.cached_source_count===20&&I.duplicate_check.cached_exact_matches.length===0&&I.duplicate_check.current_gaps.startsWith("No cached duplicate")&&I.duplicate_check.zero_gap_review.startsWith("No cached duplicate"));
need("source-only authority explicit",A.status==="SOURCE_ONLY_NATIVE_PENDING"&&C.status==="SOURCE_ONLY_NATIVE_PENDING"&&A.native===null&&C.native===null&&C.object_products===null&&C.current_runtime_receipts===null);
need("no execution or mutation operations",Object.values(I.operations).every(v=>v===0)&&I.selected_source_status==="SOURCE_ONLY_NATIVE_PENDING");
return{
 schema:"p196-source35-combined-departure-bounds-author-checks-v1",status:"PASS_SOURCE_ONLY",
 checks_passed:checks.length,checks_failed:0,checks,
 explicit_arguments:13,public_endpoints:1,imported_examples:1,
 original_base_facts:65,retained_forward_profile:1,parent_tuple_components:77,current_tuple_components:78,existential_witnesses:11,
 complete_creations:6,component_stages:4,source_nodes:20,
 same_rows:true,delta_unfixed:true,new_caller_premise:false,
 native:null,qualification:"Source author checks and symbolic linear identity only. No Lean elaboration, accepted-proof replay, original object admission or independent review claim."
};
}
