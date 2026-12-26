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


/* Author verification of the literal actual21134 third-predecessor composition.
 * This is a source/interface verifier, not Lean or kernel execution.
 */
function verifyActual21134ThreeIncoming(input) {
  "use strict";
  const checks=[];
  const C=(id,ok,detail)=>{if(!ok)throw new Error(id+": "+detail);checks.push({id,status:"PASS",detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const count=(s,t)=>s.split(t).length-1;
  const raw=r=>r.content;
  const identity=s=>P196RawDataBytes.rawIdentity(P196RawDataBytes.utf8Encode(s,P196RawDataBytes.LIMITS.logical_record_bytes));
  const R=input.records,E=input.expected;
  C("input-schema",input.schema==="p196-actual21134-three-incoming-author-input-v1","Literal saved-record input.");
  const pinned={
    source:"3ec3c6bfdb83fbbf0fa7365d9e5eb399ed69a92a",
    api:"f75eef37330bd44637d74adfd8d8c8f0b5cf8b52",
    types:"92b6f2363f4bdbdd6a63fe4944bce3286cf66202",
    audit:"70b58e75358597e38eec8bf86598d281d265d244",
    inverse:"2d2763ef5b5f3ab7cfc8df8da4bcb3dfc2d1eb15",
    actualFifth:"3753a046b6b026b2977f8872e71f89e8c2dc357c",
    actualFifthAPI:"de74e41265d5f621237db7f3a7cd3c18735e4a5e",
    actualBase:"44dd4841e51b088711318cb973336a81a4c92500",
    canonicalDonor:"210ae1c68db4f26908094d3a831105f7bab9fb85",
    actualHighCut:"91c21b6357253517894d4d87632ff4f4421277b5",
    genericFifth:"87c5369a17899b931720095896f35c74d5315b80",
    parentPeer:"2dbfeb83fef09fb3b2646acd387c867a9c892311",
    combinedPeer:"3c5c9819ac31853f033577061a07ac61b104fb92",
    generic21134:"15e214da28e9a557f919cde2f104b6cb99f9d033",
    combined:"5517c6799bca8037f4b5fa1befd76761198a623a",
    combinedAPI:"515c03b1e8d28d293ccce365a16cf5089d4c45d2",
    growing:"8ade6612d268b071ba56e820982ca01d456c94ab",
    nongrowing:"2670034f511240240802106ffd2a3dec26328f1d",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    clock:"5207a3b59edc247497c92b80195729de356335ed",
    tenThirteen:"50864499c100ec0ca70d3ef40dcf54af139a8561",
    spec239:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d",
    earlierPeer:"97f2afbe5bb306e9a56175d6ee7108db8f7385d2"
  };
  C("exact-record-set",eq(Object.keys(R).sort(),Object.keys(pinned).sort()),"Exactly 23 complete source and evidence records.");
  for(const [name,pin] of Object.entries(pinned)){
    const r=R[name],id=identity(raw(r));
    C("raw-identity-"+name,r.git_blob===pin&&id.computed_git_blob===pin&&id.bytes===r.bytes&&id.sha256===r.sha256,"UTF8 bytes, Git identity and SHA256 match the pinned full record.");
  }
  const S=raw(R.source),A=JSON.parse(raw(R.api)),T=JSON.parse(raw(R.types)),D=raw(R.audit),I=JSON.parse(raw(R.inverse)),P=raw(R.actualFifth),PA=JSON.parse(raw(R.actualFifthAPI)),CA=JSON.parse(raw(R.combinedAPI));
  const name="actual196_two_eleven_three_four_high_cut_three_incoming_profile";
  const parentName="actual196_two_eleven_three_four_high_cut_fifth_profile";
  const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutThreeIncomingProfile";
  const H=E.header,PH=E.parent_header;
  C("endpoint-identity",A.module===module&&E.module===module&&A.endpoint===module+"."+name&&E.endpoint===A.endpoint,"The new public endpoint has its own module and name.");
  C("ten-caller-arguments",eq(E.arguments,["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"])&&eq(A.explicit_arguments,E.arguments)&&A.explicit_argument_count===10&&T.argument_count===10,"Full10 caller, with no additional age, ancestor, width or clock premise.");
  C("full-source-header",count(S,H+":= by")===1&&A.full_header===H&&T.full_public_header===H,"The complete public header matches source and both metadata records.");
  C("literal-delimiter",H.endsWith(" ")&&A.proof_delimiter===":= by"&&A.header_trailing_space===true&&count(S,H+" := by")===0,"The stored header retains its trailing space; append ':= by' literally.");
  C("exact-parent-header",PA.full_header===PH&&P.includes(PH+":= by"),"The parent3753 full public type is pinned verbatim.");
  const renamed=PH.replace("theorem "+parentName,"theorem "+name);
  C("rename-append-only",E.renamed_parent_header===renamed&&H===renamed+"∧\n      "+E.older_type+" ","All parent inputs and every parent conclusion are retained before the appended existential.");
  function groupsAtTop(s){
    let level=0,start=-1;const out=[];
    for(let i=0;i<s.length;i++){if(s[i]==="("){if(level===0)start=i;level++;}else if(s[i]===")"){level--;if(level===0)out.push(s.slice(start+1,i));if(level<0)throw Error("binder depth");}}
    if(level!==0)throw Error("binder closure");return out;
  }
  const inputPrefix=H.slice(H.indexOf("\n"),H.indexOf(" :\n    ∃"));
  const args=groupsAtTop(inputPrefix).map(s=>s.slice(0,s.indexOf(":")).trim()).flatMap(s=>s.split(/\s+/));
  C("parsed-full10-telescope",eq(args,E.arguments),"Arguments counted from the balanced source telescope, not metadata alone.");
  C("caller-prefix-byte-preservation",inputPrefix===PH.slice(PH.indexOf("\n"),PH.indexOf(" :\n    ∃")),"The supplied actual d,k,L and high-cut premise are unchanged.");
  function topAnd(s){
    const out=[];let par=0,br=0,cur=0,last=0;
    for(let i=0;i<s.length;i++){const c=s[i];if(c==="(")par++;else if(c===")")par--;else if(c==="[")br++;else if(c==="]")br--;else if(c==="{")cur++;else if(c==="}")cur--;else if(c==="∧"&&!par&&!br&&!cur){out.push(s.slice(last,i).trim());last=i+1;}if(par<0||br<0||cur<0)throw Error("unbalanced result");}
    if(par||br||cur)throw Error("unclosed result");out.push(s.slice(last).trim());return out;
  }
  const outerMark="    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      ";
  const oldFacts=topAnd(PH.slice(PH.indexOf(outerMark)+outerMark.length).trim());
  const facts=topAnd(H.slice(H.indexOf(outerMark)+outerMark.length).trim());
  C("seven-parent-witnesses",count(H,outerMark)===1&&eq(A.retained_outer_witnesses,["q","v","V","a","b","c","h"]),"The original seven existential witnesses are retained.");
  C("thirty-five-parent-facts",oldFacts.length===35&&facts.length===36&&eq(facts.slice(0,35),oldFacts)&&A.retained_parent_fact_count===35&&A.total_outer_result_conjuncts===36,"All 35 original outer facts are unchanged; exactly one conjunct is appended.");
  C("appended-existential",facts[35]===E.older_type&&A.appended_type===E.older_type&&T.appended_type===E.older_type,"The new existential is literal across all three interfaces.");
  const innerMark="(∃ (u : Nat → Nat) (U : Nat),\n        ";
  const inner=topAnd(E.older_type.slice(innerMark.length,-1).trim());
  C("two-new-witnesses-seven-facts",E.older_type.startsWith(innerMark)&&inner.length===7&&eq(A.appended_witnesses,["u","U"])&&A.appended_inner_fact_count===7,"New u/U carry seven canonical, physical and correlated facts.");
  C("genuine-third-time",inner[0]==="Canonical (orbit 196 (k-3)) u U"&&T.actual_row_times.d==="k"&&T.actual_row_times.q==="k-1"&&T.actual_row_times.v==="k-2"&&T.actual_row_times.u==="k-3","Actual times are k,k-1,k-2,k-3 on the SAME tuple.");
  C("new-physical-edge",norm(inner[1])==="Admissible U (columnSum u U)"&&norm(inner[2])==="nextWidth (columnSum u U) U = V"&&norm(inner[3])==="(∀ i, i < V → nextColumns (columnSum u U) U i = columnSum v V i)","The new incoming edge has the exact width and every target coefficient.");
  const combinedHeader=CA.full_header;
  C("combined-full16-interface",combinedHeader===A.combined_supplier.full_header&&raw(R.combined).includes(combinedHeader+":= by")&&CA.explicit_argument_count===16,"The exact public combined theorem is the only new branch supplier.");
  const resultMarker=" :\n    5 ≤ U";
  const combinedResult=combinedHeader.slice(combinedHeader.indexOf(resultMarker)+4).trim();
  const instantiated=combinedResult.replace(/\b(u|T)\b/g,t=>t==="u"?"(columnSum u U)":"V");
  C("entire-combined-result",norm(inner.slice(4).join(" ∧ "))===norm(instantiated),"The complete combined result, including both widths and the full NG/G disjunction, is retained.");
  C("both-clock-profiles",inner[6].includes("carry (columnSum u U) U = 0 ∧ U = V")&&inner[6].includes("carry (columnSum u U) U = 1 ∧ U+1 = V")&&inner[6].includes("NongrowingTenFourSevenProfile (columnSum u U) U a b")&&inner[6].includes("GrowingTenFourSevenFiveCellProfile (columnSum u U) U a b"),"Both clock branches refer to the SAME actual u and original a/b.");
  const proof=S.slice(S.indexOf(H)+H.length,S.indexOf("\n#print axioms"));
  C("complete-proof-literal",proof===E.proof,"The complete proof body is retained in the author input.");
  const binds=E.parent_bindings;
  const obtainText=proof.slice(proof.indexOf("obtain ⟨")+8,proof.indexOf("⟩ :="));
  const obtained=obtainText.split(",").map(x=>x.trim());
  C("all-forty-two-bindings-obtained",binds.length===42&&eq(obtained,binds)&&eq(A.retained_binding_order,binds),"Seven witnesses plus all 35 parent facts are obtained in the original order.");
  function returned(body){const p=body.lastIndexOf("exact ⟨q, v");const e=body.indexOf("⟩",p);return body.slice(p+7,e).split(",").map(x=>x.trim());}
  const oldReturned=returned(P);
  const newReturned=returned(proof);
  C("all-parent-bindings-returned",eq(oldReturned,binds)&&eq(newReturned,binds.concat(["hEarlier"])),"Every parent binding is returned literally, followed only by hEarlier.");
  C("single-parent-call",count(proof,parentName)===1&&proof.includes(parentName+"\n      k d L hd hL h0 h1 h2 h3 hHigh"),"The parent theorem is used once on the unchanged full10 caller.");
  C("derived-age-visible",binds.includes("hk17")&&oldFacts[34]==="17 ≤ k"&&proof.indexOf("hk17⟩")<proof.indexOf("have ht3"),"The k≥17 fact is available before constructing the earlier time.");
  C("orbit-add-time-bridge",proof.includes("have ht := (LychrelCertificates.orbit_add 196 (k-3) 1).symm")&&proof.includes("have hi : k-3+1 = k-2 := by omega")&&proof.includes("simpa only [hi] using ht"),"The exact orbit-add identity is transported with the already-derived age.");
  C("orbit-definition-bridge",raw(R.foundation).includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)")&&raw(R.foundation).includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b := by"),"The consumed step and orbit-add definitions are present in the accepted Foundation.");
  C("same-v-step-canonical",proof.includes("have hs3 : step (orbit 196 (k-3)) = orbit 196 (k-2) := ht3")&&proof.includes("have hvStep : Canonical (step (orbit 196 (k-3))) v V := by\n    rw [hs3]\n    exact hvcan"),"The existing v/V is the canonical target of the genuine previous step.");
  C("positive-real-orbit-input",proof.includes("canonical_step_pair_predecessor (orbit 196 (k-3)) v V\n      (DecimalDigits.orbit_positive 196 (by decide) (k-3)) hvStep"),"Only positivity of the actual orbit is used to obtain the earlier canonical digits.");
  C("local-helper-copy",count(S,E.canonical_helper)===1&&raw(R.canonicalDonor).includes(E.canonical_helper)&&raw(R.actualBase).includes(E.canonical_helper)&&E.canonical_helper.length===1199,"The canonical predecessor helper is byte-exact from 210ae and 44dd.");
  C("private-helper-not-imported",A.canonical_predecessor_helper.private_imported_call===false&&A.canonical_predecessor_helper.donor_module_imported===false&&count(S,"private theorem ")===1&&count(S,"canonical_step_pair_predecessor")===2,"The private helper is locally copied; the donor module is neither imported nor called across visibility.");
  const helper=E.canonical_helper;
  C("canonical-helper-unique-width",helper.includes("(DecimalQuantitativeMass.decimalLength_of_canonical\n      (step n) e (nextWidth (columnSum a V) V) he).symm.trans\n        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)")&&helper.includes("rw [hW] at he hrep"),"Canonical width identifies the exact supplied target width.");
  C("canonical-helper-same-numeric-target",helper.includes("(ReverseAddInverse.same_width_step_eq_iff_pair_sums\n      (step n) (step n) d e L hd he).mp rfl")&&helper.includes("exact (hsame i hi).trans (hrep i hi)"),"Pair columns are transferred at one SAME numeric step.");
  C("full-new-join-orientation",proof.includes("have huv : ∀ i, i < V →\n      nextColumns (columnSum u U) U i = columnSum v V i := by\n    intro i hi\n    exact (hvu i hi).symm"),"The canonical helper's complete join is reversed once, without replacing either row.");
  for(const [i,value] of [[0,"10"],[1,"4+9*a"],[2,"7+9*b"]]){
    C("retained-head-getter-"+i,proof.includes("have hv"+i+" : columnSum v V "+i+" = "+value+" := by\n    exact congrArg (fun xs : List Nat => xs.getD "+i+" 0) hvHead"),"The coefficient is extracted from the retained full v-prefix.");
  }
  C("fifth-facts-direct",proof.includes("huAdm hUV huv ha hb hv0 hv1 hv2 hv3 hv4")&&oldFacts.includes("columnSum v V 3 = 4")&&oldFacts.includes("columnSum v V 4 = 9"),"Existing fourth/fifth facts close the earlier-edge target, without assuming c=0 or h=1.");
  C("no-extra-carry-assumption",!/\(h\w*\s*:\s*(?:c\s*=\s*0|h\s*=\s*1)\)/.test(inputPrefix)&&!/\b(?:hc0|hh1)\b/.test(proof),"No extra c/h equality is added or invoked.");
  C("single-combined-call",count(proof,"ten_four_seven_earlier_incoming_profiles")===1&&proof.includes("(columnSum u U) (columnSum v V) U V a b\n      huAdm hUV huv ha hb hv0 hv1 hv2 hv3 hv4"),"The combined theorem is applied exactly once with all 16 real-row arguments.");
  C("whole-tail-constructor",proof.includes("exact ⟨u, U, huCan, huAdm, hUV, huv, hCombined⟩"),"The entire combined conclusion is inserted as a tail, preserving its correlations.");
  C("original-target-and-join-preserved",oldFacts.includes("Canonical (orbit 196 (k-1)) q L")&&oldFacts.includes("Canonical (orbit 196 (k-2)) v V")&&oldFacts.some(x=>x.includes("nextColumns (columnSum q L) L i = columnSum d L i"))&&oldFacts.some(x=>x.includes("nextColumns (columnSum v V) V i = columnSum q L i")),"Both earlier physical joins and the supplied d remain in the result.");
  C("prior-fifth-target-free-e",oldFacts.some(x=>x.includes("∃ e : Nat, e ≤ 1")&&x.includes("columnSum d L 4 = 9+e")),"The parent's free correlated fifth-target bit is unchanged.");
  C("three-complete-support-definitions",A.public_support_definitions.length===3&&eq(A.public_support_definitions,E.support)&&eq(T.public_support_definitions,E.support),"All three opaque public predicates are accompanied by their exact full definitions.");
  const byPin=new Map(Object.values(R).map(x=>[x.git_blob,x.content]));
  for(const d of E.support){C("support-definition-"+d.name.split(".").pop(),byPin.has(d.source)&&count(byPin.get(d.source),d.full_definition)===1,"Exact full support definition is present in its selected source.");}
  const gd=E.support.find(x=>x.name.endsWith(".GrowingTenFourSevenFiveCellProfile")).full_definition;
  const nd=E.support.find(x=>x.name.endsWith(".NongrowingTenFourSevenProfile")).full_definition;
  C("growing-correlations-retained",gd.includes("∃ r s e z : Nat")&&gd.includes("[9, 14, 2+9*r, 2+9*s, 7+9*e]")&&gd.includes("[0, 0, 1, r, s, e]")&&gd.includes("[1, 1, r, s, e, z]"),"The complete actual growing ports remain correlated.");
  C("six-nongrowing-arms-retained",count(nd,") ∨")===5&&nd.includes("[5, 2, 3, 12, 4]")&&nd.includes("[5, 2, 3, 12, 9]")&&nd.includes("[5, 6, 18, 1, 9]")&&nd.includes("[5, 6, 18, 1, 14]"),"All six NG clauses, including both fifth-column alternatives, remain literal.");
  C("one-public-one-private",count(S,"\ntheorem ")===1&&count(S,"\nprivate theorem ")===1&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S),"One public composition and one ordinary copied private helper; no proof escape.");
  C("options-preserved",eq([...S.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),E.options)&&eq([...D.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),E.options),"The ordinary source and audit options match the parent scope.");
  const example=H.replace("theorem "+name,"example");
  C("full-imported-example",count(D,example+":= by")===1&&count(D,"\nexample\n")===1&&D.startsWith("import "+module+"\n"),"The imported example repeats the entire full10 result.");
  C("full-imported-application",D.includes("exact "+A.endpoint+"\n    "+E.arguments.join(" "))&&count(D,"#print axioms "+A.endpoint)===1,"The audit explicitly supplies all10 arguments and requests the exact endpoint axioms.");
  C("source-axiom-request",count(S,"#print axioms "+name)===1,"The source asks for its one public endpoint's axioms.");
  const imports=s=>[...s.matchAll(/^import ([^\s]+)$/gm)].map(m=>m[1]);
  const closure=E.closure;
  C("complete-twelve-node-closure",closure.length===12&&new Set(closure.map(x=>x.module)).size===12&&eq(A.source_import_closure,closure),"Exact12-node source DAG, with no private donor runtime dependency.");
  const moduleMap=new Map(closure.map(x=>[x.module,x]));
  for(const row of closure){
    const body=byPin.get(row.source);
    C("imports-"+row.module.split(".").pop(),typeof body==="string"&&eq(imports(body),row.imports)&&row.imports.every(m=>m==="Std"||moduleMap.has(m)),"Every selected source's literal imports resolve in the pinned closure.");
  }
  const reached=new Set(),pending=new Set();
  function visit(m){if(m==="Std")return;if(pending.has(m))throw Error("DAG cycle");if(reached.has(m))return;pending.add(m);for(const c of moduleMap.get(m).imports)visit(c);pending.delete(m);reached.add(m);}
  visit(module);
  C("exact-reachable-dag",reached.size===12&&[...moduleMap.keys()].every(x=>reached.has(x)),"The closure contains exactly the reachable sources, with no orphan or cycle.");
  const spec=JSON.parse(raw(R.spec239));
  const accepted=closure.filter(x=>x.accepted_key);
  C("three-existing-key-bindings",accepted.length===3&&accepted.every(x=>spec.all_parent_keys[x.module]===x.accepted_key),"Only the three retained historical accepted keys are cited; no new key is invented.");
  C("current-runtime-null",A.native===null&&A.base===null&&A.run===null&&A.accepted_key===null&&T.native===null,"The new module's runtime authority remains absent.");
  const peer=JSON.parse(raw(R.parentPeer)),cp=JSON.parse(raw(R.combinedPeer));
  C("parent-independent104",peer.source===R.actualFifth.git_blob&&peer.independent_checks===104&&peer.status==="PASS_SOURCE_ONLY_NO_CORRECTION","The parent actual3753 source has its separate disjoint peer.");
  C("combined-independent35",cp.source===R.combined.git_blob&&cp.checks===35&&cp.status==="PASS_SOURCE_REVIEW_NATIVE_PENDING","Root's separate combined5517 peer is recorded without upgrading native status.");
  C("four-complete-creation-pairs",I.files.length===4&&I.file_stage_count===4&&I.file_position_count===4&&I.header_stage_count===2&&I.total_stage_count===6&&I.total_position_count===6,"Four complete creations and two exact header stages.");
  const targetPins=new Set([R.source.git_blob,R.api.git_blob,R.types.git_blob,R.audit.git_blob]);
  for(const file of I.files){
    C("creation-pin-"+file.path.split("/").pop(),file.before===""&&identity(file.before).computed_git_blob===file.before_git_blob&&identity(file.after).computed_git_blob===file.after_git_blob&&targetPins.has(file.after_git_blob)&&byPin.get(file.after_git_blob)===file.after,"Both complete file identities are literal.");
    let value=file.before;
    for(const st of file.stages){if(value.slice(st.position,st.position+st.remove.length)!==st.remove)throw Error("creation forward");value=value.slice(0,st.position)+st.insert+value.slice(st.position+st.remove.length);}
    const forward=value===file.after;
    for(const st of [...file.stages].reverse()){if(value.slice(st.position,st.position+st.insert.length)!==st.insert)throw Error("creation reverse");value=value.slice(0,st.position)+st.remove+value.slice(st.position+st.insert.length);}
    C("creation-inverse-"+file.path.split("/").pop(),forward&&value===file.before&&file.stages.length===1,"Whole-file forward and inverse both exact.");
  }
  let h=I.public_header.before;
  for(const st of I.public_header.stages){if(h.slice(st.position,st.position+st.remove.length)!==st.remove)throw Error("header forward");h=h.slice(0,st.position)+st.insert+h.slice(st.position+st.remove.length);}
  C("header-forward-exact",h===H&&I.public_header.before===PH&&I.public_header.after===H,"The public header is exactly endpoint rename plus appended existential.");
  for(const st of [...I.public_header.stages].reverse()){if(h.slice(st.position,st.position+st.insert.length)!==st.insert)throw Error("header reverse");h=h.slice(0,st.position)+st.remove+h.slice(st.position+st.insert.length);}
  C("header-inverse-exact",h===PH&&I.public_header.stages.length===2,"The inverse recovers the full original parent header.");
  C("helper-inverse-literal",I.copied_canonical_helper.before===E.canonical_helper&&I.copied_canonical_helper.after===E.canonical_helper&&I.copied_canonical_helper.changes===0&&I.copied_canonical_helper.private_donor_is_not_imported===true,"Copied helper body has no substitutions.");
  C("unchanged-parent-bindings-inverse",eq(I.retained_parent_bindings,binds)&&I.unchanged_parent===R.actualFifth.git_blob&&I.unchanged_combined===R.combined.git_blob,"Both imported source bytes and all old return bindings remain fixed.");
  C("source-only-boundary",Object.values(input.operations).every(x=>x===0)&&I.native===null&&I.provider_acquisitions===0&&I.ref_changes===0,"No Lean, controller, native, provider, ref, census or frozen-native5 operation is represented.");
  return {schema:"p196-actual21134-three-incoming-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:checks.length,checks,source:R.source.git_blob,full_arguments:10,parent_witnesses:7,parent_facts:35,parent_bindings:42,new_witnesses:2,new_inner_facts:7,total_outer_facts:36,same_times:["k","k-1","k-2","k-3"],clock_branches:2,nongrowing_clauses:6,source_closure:12,complete_files:4,complete_header_stages:2,complete_stages:6,operations:input.operations,native:null};
}
