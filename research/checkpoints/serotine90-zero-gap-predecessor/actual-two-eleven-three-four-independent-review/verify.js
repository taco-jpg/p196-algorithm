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


function verifyActual21134Peer(input) {
 const U=P196RawDataBytes, checks=[],eq=(a,b)=>U.equalLosslessValues(a,b);
 function check(id,ok,detail=null){if(!ok)throw Error("FAILED "+id);checks.push({id,status:"PASS",detail});}
 const pin={
 selected:"44dd4841e51b088711318cb973336a81a4c92500",requested:"bad1df95a526cb0e92d4348be6801218322cc457",
 audit:"f51618e84c2fa049044368fc567fa49d90d8ba58",initial_inverse:"b1eea98717b80b11e192e3467c47e76ab79f670d",
 correction_inverse:"c0a406d41bb5665759261c69ccbb0be67eeb9651",generic:"15e214da28e9a557f919cde2f104b6cb99f9d033",
 generic_peer:"214f7ebe92c18d58377a693188b68efc07dd539a",helper_donor:"210ae1c68db4f26908094d3a831105f7bab9fb85",
 clock:"5207a3b59edc247497c92b80195729de356335ed",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
 lean419_subst:"b061399cce94d3ea20dd32ae3cfa6e7aa2ffcd2b",lean419_local_context:"f946726d335c6a7a0b2ccea17c87cb6ca3819acf",
 canonical239:"a30724860f17b056743485e02943c2986f4a894a",parent239_spec:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"};
 check("exact14_input_records",eq(Object.keys(input.records).sort(),Object.keys(pin).sort()));
 for(const [name,sha] of Object.entries(pin)){const r=input.records[name],id=U.rawIdentity(U.utf8Encode(r.content,U.LIMITS.logical_record_bytes));
   check("exact_raw_"+name,r.git_blob===sha&&id.computed_git_blob===sha&&id.sha256===r.sha256&&id.bytes===r.bytes);}
 const text=n=>input.records[n].content,p=n=>JSON.parse(text(n));
 const s=text("selected"),old=text("requested"),a=text("audit"),g=text("generic"),d=text("helper_donor"),f=text("foundation"),clk=text("clock");
 const ep="actual196_two_eleven_three_four_incoming_profile",ns="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile";
 function header(x,name){const start=x.indexOf("theorem "+name),end=x.indexOf(":= by",start);if(start<0||end<0)throw Error("missing header");return x.slice(start,end);}
 function privateBlock(x,name){const m=new RegExp("^private theorem "+name+"\\b","m").exec(x);if(!m)throw Error("missing helper");
   const rest=x.slice(m.index),end=rest.slice(1).search(/^(?:private\s+)?(?:theorem|def|end)\s/gm);return end<0?rest:rest.slice(0,end+1);}
 const imports=x=>Array.from(x.matchAll(/^import\s+(\S+)\s*$/gm),y=>y[1]);
 check("one_generic_import",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]));
 check("generic_clock_foundation_chain",eq(imports(g),["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"])&&
   eq(imports(clk),["P196.Foundations.LychrelDigitSums"])&&eq(imports(f),["Std"]));
 check("all_current_source_flags_exact",eq(s.split("\n").filter(x=>x.startsWith("set_option")),[
  "set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"]));
 check("ordinary_source_no_added_meta_or_axiom",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab)\b/.test(s));
 check("exact_two_private_one_public_theorems",(s.match(/^private theorem\b/gm)||[]).length===2&&(s.match(/^theorem\b/gm)||[]).length===1);
 const h=header(s,ep),ho=header(old,ep);
 check("full9_header_unchanged",h===ho&&h===input.interface.full_header);
 check("nine_exact_caller_arguments",eq(input.interface.explicit_arguments,["k","d","L","hd","hL","h0","h1","h2","h3"]));
 check("no_extra_age_or_ancestor_premise",h.startsWith("theorem "+ep+"\n    (k : Nat) (d : Nat → Nat) (L : Nat)\n    (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)")&&
   !h.slice(0,h.indexOf(":\n    ∃")).includes("≤ k")&&!h.slice(0,h.indexOf(":\n    ∃")).includes("hq"));
 check("seven_existential_witnesses",h.includes("∃ (q v : Nat → Nat) (V a b c h : Nat),")&&eq(input.interface.existential_witnesses,["q","v","V","a","b","c","h"]));
 check("twentytwo_returned_conjuncts",h.split("∧").length===22&&input.interface.returned_conjunct_count===22);
 const ab=a.indexOf("example"),ae=a.indexOf(":= by",ab);
 check("full_audit_header_literal",a.slice(ab,ae)===h.replace("theorem "+ep,"example"));
 check("full_audit_application9",a.includes("  exact "+ns+"."+ep+"\n    k d L hd hL h0 h1 h2 h3"));
 check("single_full_audit_and_axiom_check",(a.match(/^example\b/gm)||[]).length===1&&
   a.includes("#print axioms "+ns+"."+ep)&&s.includes("#print axioms "+ep));
 const b0=p("initial_inverse"),b1=p("correction_inverse");
 for(const [label,x,from,to] of [["initial",b0,"0a6b923304f8d03f831e4ec1470a5a6d474d6085",pin.requested],
   ["substitution",b1,pin.requested,pin.selected]]){
   const before=U.rawIdentity(U.utf8Encode(x.before_source,U.LIMITS.logical_record_bytes)),
     after=U.rawIdentity(U.utf8Encode(x.after_source,U.LIMITS.logical_record_bytes));
   check(label+"_full_before_after_pins",before.computed_git_blob===from&&after.computed_git_blob===to&&x.before_git_blob===from&&x.after_git_blob===to);
   check(label+"_exact_forward_inverse",x.before_source.slice(x.position,x.position+x.old.length)===x.old&&
     x.before_source.slice(0,x.position)+x.replacement+x.before_source.slice(x.position+x.old.length)===x.after_source&&
     x.after_source.slice(x.position,x.position+x.replacement.length)===x.replacement&&
     x.after_source.slice(0,x.position)+x.old+x.after_source.slice(x.position+x.replacement.length)===x.before_source);
   check(label+"_public_header_unchanged",header(x.before_source,ep)===header(x.after_source,ep));
 }
 check("two_stage_chain_exact",b0.after_source===old&&b1.before_source===old&&b1.after_source===s);
 check("only_deterministic_substitution_change",old.split("  subst Q\n").length===2&&
   old.replace("  subst Q\n","  have hLQ : L = Q := hQeq.symm\n  subst hLQ\n")===s);
 check("no_observed_compiler_error_claim",b1.compiler_error_observed===false&&input.approved_owner_correction.compiler_error_observed===false);
 check("Lean419_variable_search_boundary",text("lean419_subst").includes("lctx.findDeclM? fun localDecl")&&
   text("lean419_local_context").includes("lctx.decls.findSomeM? fun decl"));
 check("Lean419_equality_rhs_priority",text("lean419_subst").includes("    if rhs'.isFVar then")&&
   text("lean419_subst").includes("substCore mvarId h (symm := true)"));
 check("named_L_equals_Q_substitutes_Q_only",s.includes("have hLQ : L = Q := hQeq.symm\n  subst hLQ")&&!s.includes("  subst Q\n"));
 check("canonical_helper_literal_donor210ae",privateBlock(s,"canonical_step_pair_predecessor")===privateBlock(d,"canonical_step_pair_predecessor"));
 let width=privateBlock(d,"target_width_seven");
 for(const [i,before,after] of [[0,10,2],[1,13,11],[2,14,3],[3,18,4]])width=width.replace("columnSum d L "+i+" = "+before,"columnSum d L "+i+" = "+after);
 check("width_helper_only_four_coefficient_changes",width===privateBlock(s,"target_width_seven"));
 check("width_456_use_actual_symmetry",s.includes("have hs := columnSum_symmetric d L 3 (by omega)")&&
   [4,5,6].every((L,i)=>s.includes("change columnSum d "+L+" 3 = columnSum d "+L+" "+i+" at hs")&&L-1-3===i&&[2,11,3][i]!==4));
 check("Foundation_exact_symmetry",f.includes("theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L) :\n    columnSum d L i = columnSum d L (L - 1 - i)"));
 check("Foundation_actual196_width_bound",f.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 check("Foundation_canonical_decimal_length",f.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L"));
 check("supplied_target_width_transport",s.includes("have hW : W = L :=")&&s.includes("(orbit 196 k) e W he).symm.trans")&&s.includes("(orbit 196 k) d L hd)"));
 check("initial_age7_from_width7",s.includes("have hk7 : 7 ≤ k := by omega")&&2*7-7===7);
 check("actual_time_one_relation",s.includes("orbit_add 196 (k-1) 1")&&s.includes("have hi : k-1+1 = k := by omega"));
 check("actual_time_two_relation",s.includes("orbit_add 196 (k-2) 1")&&s.includes("have hi : k-2+1 = k-1 := by omega"));
 check("Foundation_orbit_one_is_step",f.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"));
 check("Foundation_orbit_add_orientation",f.includes("theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b"));
 check("actual_predecessor_positivity",s.includes("orbit_positive 196 (by decide) (k-1)")&&s.includes("orbit_positive 196 (by decide) (k-2)")&&
   f.includes("theorem orbit_positive (n : Nat) (hn : 0 < n) (k : Nat)"));
 check("only_two_canonical_predecessor_calls",(s.match(/canonical_step_pair_predecessor \(orbit 196/g)||[]).length===2);
 check("supplied_target_retained_in_first_call",s.includes("canonical_step_pair_predecessor (orbit 196 (k-1)) d L"));
 check("SAME_q_used_in_second_call",s.includes("canonical_step_pair_predecessor (orbit 196 (k-2)) q Q"));
 const gp=p("generic_peer"),gh=header(g,"two_incoming_two_eleven_three_four_profile");
 check("generic_full13_peer_exact_interface",gp.source===pin.generic&&gp.explicit_arguments===13&&gh.trim()===gp.full_header.trim());
 check("generic_profile_called_once",(s.match(/\btwo_incoming_two_eleven_three_four_profile\b/g)||[]).length===1);
 check("generic_actual_width_and_SAME_join",s.includes("(columnSum v V) (columnSum q Q) V Q hvAdm hqAdm hvQ\n      (fun i hi => (hqv i hi).symm) hnextW"));
 check("four_exact_target_column_transports",[0,1,2,3].every(i=>s.includes("((hdq "+i+" (by omega)).symm.trans h"+i+")")));
 check("clock_profile_preserved_before_destruct",s.includes("have hcuts := hclock\n  obtain")&&s.includes("hqr2, hv0, hvl1, hvc⟩ := hcuts"));
 check("clock_profile_full14_extraction",clk.includes("4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q")&&clk.includes("carry v V = 1 ∧ carry q Q = 0"));
 check("qNG_controls_exact_width",s.includes("have hQeq : Q = L := by\n    simpa only [nextWidth, if_pos hqNG] using hQL")&&
   f.includes("if carry q L = 0 then L else L + 1"));
 check("older_coefficients_extracted_from_full_list",s.includes("congrArg (fun xs : List Nat => xs.getD 2 0) hvp")&&
   s.includes("congrArg (fun xs : List Nat => xs.getD 3 0) hvp"));
 check("width7_implies_older6",s.includes("have hLeq : L = 7 := by omega")&&s.includes("have hVeq : V = 6 := by omega")&&6+1===7);
 check("older6_reflection_normalized",s.includes("have hs := columnSum_symmetric v V 3 (by omega)")&&
   s.includes("have hi : V-1-3 = 2 := by omega\n      rw [hi] at hs")&&6-1-3===2);
 check("coefficient_congruence_contradiction",(7-4)%9!==0&&s.includes("columnSum v V 2 = 7+9*b")&&s.includes("columnSum v V 3 = 4+9*c"));
 check("width8_is_conclusion",h.includes("      8 ≤ L ∧ 9 ≤ k ∧")&&s.includes("have hL8 : 8 ≤ L := by"));
 check("age9_is_conclusion_from_same_L",s.includes("have hk9 : 9 ≤ k := by omega")&&2*8-7===9);
 const tail=s.slice(s.indexOf("  refine ⟨q, v, V, a, b, c, h"));
 check("seven_SAME_witnesses_returned",tail.startsWith("  refine ⟨q, v, V, a, b, c, h, hL8, hk9,\n    hqcan, hvcan, hqAdm, hvAdm, hVQ, hQL, hvQ,"));
 check("both_full_joins_returned",tail.includes("exact (hdq i hi).symm")&&tail.includes("exact (hqv i hi).symm"));
 check("complete_clock_and_oldest_correlations_returned",tail.includes("?_, ?_, hclock, ?_, ?_, ?_,\n    ha, hb, hc, hh, hvp, hvl, hvr⟩"));
 check("nearest_full_head_and_cut_lists_returned",tail.includes("simp only [hq0, hq1, hq2, hq3]")&&
   tail.includes("simp only [hql0, hql1, hql2, hql3, hql4]")&&tail.includes("simp only [hqNG, hqr1, hqr2, hqr3, hqr4]"));
 const report=p("canonical239"),parent=p("parent239_spec"),cm="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock",fm="P196.Foundations.LychrelDigitSums";
 check("accepted_clock_source_and_key",report.source_modules_sha256[cm]===input.records.clock.sha256&&parent.all_parent_keys[cm]==="6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9");
 check("accepted_Foundation_source_and_key",report.source_modules_sha256[fm]===input.records.foundation.sha256&&parent.all_parent_keys[fm]==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
 check("generic_still_source_only",gp.status==="PASS_SOURCE_ONLY_AFTER_ROOT_RETENTION_CORRECTION"&&gp.native.status==="UNCOMPILED_SOURCE_ONLY"&&gp.native.run===null&&gp.native.accepted_keys===null);
 check("no_duplicate_proof_or_execution",input.review_scope.generic_proof_repeated===false&&input.review_scope.canonical_helper_reproved===false&&
   ["scalar_census","orbit_scan","native_execution","provider_artifact_acquisitions","ref_mutations","source_edits_by_reviewer"].every(k=>input.review_scope[k]===0));
 return {schema:"p196-actual21134-independent-source-peer-checks-v1",status:"PASS_AFTER_OWNER_EXACT_SUBSTITUTION_CORRECTION",count:checks.length,checks,
   selected_source:pin.selected,full_audit:pin.audit,full_arguments:9,existential_witnesses:7,returned_conjuncts:22,
   bounds:{target_width_at_least:8,actual_age_at_least:9},native:null,observed_compiler_failure:false,
   limitations:["Source/interface review only; no Lean compilation or imported audit execution.",
    "The generic supplier has its separate52-check source peer; its proof was not reexecuted or rederived.",
    "The named L=Q owner correction removes context-search dependence without altering any public type or mathematical premise."]};
}
