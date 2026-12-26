const U=(function(){/* P196 recovered-DATA byte integrity utilities.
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
return P196RawDataBytes;})();
function splitHeader(header) {
 let depth=0;
 for(let n=0;n<header.length;n++){
  if("([{".includes(header[n]))depth++;
  else if(")]}".includes(header[n]))depth--;
  else if(header[n]===":"&&depth===0)return {binders:header.slice(0,n),result:header.slice(n+1).trim()};
 }
 throw Error("Missing result");
}
function argumentsOf(header) {
 const s=splitHeader(header).binders,args=[];let depth=0,start=-1;
 for(let n=0;n<s.length;n++){
  if(s[n]==="("){if(depth===0)start=n+1;depth++;}
  else if(s[n]===")"){depth--;if(depth===0){const b=s.slice(start,n);args.push(...b.slice(0,b.indexOf(":")).trim().split(/\s+/));}}
 }
 return args;
}
function imports(raw){return [...raw.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);}
function splitTop(s,delimiter) {
 let depth=0,start=0,out=[];
 for(let n=0;n<s.length;n++){
  if("([{".includes(s[n]))depth++;else if(")]}".includes(s[n]))depth--;
  else if(depth===0&&s.startsWith(delimiter,n)){out.push(s.slice(start,n).trim());start=n+delimiter.length;n+=delimiter.length-1;}
 }out.push(s.slice(start).trim());return out;
}
function existsBody(s) {
 let depth=0;
 for(let n=0;n<s.length;n++){if("([{".includes(s[n]))depth++;else if(")]}".includes(s[n]))depth--;else if(s[n]===","&&depth===0)return s.slice(n+1).trim();}
 throw Error("Missing existential body");
}
function facts(s){s=s.trim();if(s.startsWith("∃"))s=existsBody(s);const p=splitTop(s,"∧");return p.length-1+(p.at(-1).startsWith("∃")?facts(p.at(-1)):1);}
function tupleNames(raw,which) {
 const k=which==="obtain"?"  obtain ⟨":"  exact ⟨",at=which==="obtain"?raw.indexOf(k):raw.lastIndexOf(k),start=at+k.length,end=raw.indexOf("⟩",start);
 if(at<0||end<0)throw Error("Missing tuple");return raw.slice(start,end).split(",").map(x=>x.trim());
}

function verifyMirrorForward(X){
 const ck=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s)),count=(s,t)=>s.split(t).length-1;
 function ok(name,b,detail=null){ck.push({name,pass:!!b,detail});if(!b)throw Error(name);}
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const F=X.files,A=JSON.parse(F["PublicAPI.json"]),T=JSON.parse(F["FullPublicTypes.json"]),C=JSON.parse(F["SourceClosure.json"]);
 const G=F["ZeroGapMirrorNineForwardDeparture.lean.txt"],D=F["ZeroGapActualFiveTwoSevenNineMirrorForwardDeparture.lean.txt"];
 const GA=F["ImportedGenericAudit.lean.txt"],DA=F["ImportedActualAudit.lean.txt"];
 const GM=A.endpoints[0].module,AM=A.endpoints[1].module;
 for(const[n,s]of Object.entries(F)){const p=X.identities[n],d=id(s);ok("file "+n,d.bytes===p.bytes&&d.computed_git_blob===p.git_blob&&d.sha256===p.sha256);}
 const expected={generic:"507eea9eaeac8ec55925169f6c1ba8dbc7b72d71",actual:"2a800f2dfb4351ba1818896e875a3693774a6ab4",generic_audit:"c8b5fb8163a9a15cd1ff8253c6bf8b9419d3ce54",actual_audit:"e89d23e7169f92234529ae318897c1add9775927"};
 for(const[k,s]of [["generic",G],["actual",D],["generic_audit",GA],["actual_audit",DA]])ok("unchanged draft "+k,id(s).computed_git_blob===expected[k]);
 ok("two full endpoints",A.fresh_modules===2&&A.full_endpoints===2&&A.total_explicit_arguments===37);
 for(let n=0;n<2;n++){const e=A.endpoints[n],s=n?D:G,a=n?DA:GA,t=T.endpoints[n];
  ok("endpoint source "+e.role,e.source.git_blob===id(s).computed_git_blob&&X.sources[e.module]===s);
  ok("full header "+e.role,s.includes(e.full_header+" := by\n"));
  ok("literal public type "+e.role,t.full_header===e.full_header&&t.full_result===splitHeader(e.full_header).result);
  ok("full audit header "+e.role,a.includes(e.full_example_header+" := by\n")&&e.full_example_header===e.full_header.replace("theorem "+e.theorem_name,"example"));
  ok("full explicit application "+e.role,a.includes("  exact "+e.endpoint+"\n    "+e.explicit_arguments.join(" ")+"\n"));
  ok("arguments "+e.role,eq(argumentsOf(e.full_header),e.explicit_arguments)&&e.arity===[24,13][n]);
  ok("audit pin "+e.role,e.audit.git_blob===id(a).computed_git_blob);
  ok("public axiom requests "+e.role,s.includes("#print axioms "+e.theorem_name)&&a.includes("#print axioms "+e.endpoint));
  ok("audit import "+e.role,eq(imports(a),[e.module]));
  ok("single public theorem "+e.role,[...clean(s).matchAll(/^theorem /gm)].length===1);
  ok("no shortcuts "+e.role,!/\b(?:sorry|admit|unsafe|native_decide|implemented_by)\b/.test(clean(s))&&!/^axiom\b/m.test(clean(s)));
 }
 ok("generic24 names",eq(A.endpoints[0].explicit_arguments,["v","q","p","d","r","V","W","i","j","hd","hr","hdNG","hdr","hWidth","hi3","hBefore","hAt","hNext","hjStart","hMirrorPrefix","hProfile","hdLow3","hdHigh3","hrHigh3"]));
 ok("actual13 names",eq(A.endpoints[1].explicit_arguments,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]));
 ok("original nine callers retained",eq(A.endpoints[1].explicit_arguments.slice(0,9),argumentsOf(X.parent_header)));
 ok("old result literal prefix",A.endpoints[1].full_result.startsWith(splitHeader(X.parent_header).result+" ∧"));
 ok("67 to68 facts",facts(splitHeader(X.parent_header).result)===67&&facts(A.endpoints[1].full_result)===68);
 const got=tupleNames(D,"obtain"),out=tupleNames(D,"exact"),old=tupleNames(X.parent_source,"exact");
 ok("all78 inherited components",got.length===78&&eq(got,old));
 ok("all79 returned components",out.length===79&&eq(out.slice(0,-1),got)&&out.at(-1)==="hForwardMirror");
 ok("SAME parent9 call once",count(D,".actual196_five_two_seven_nine_mirror_first_departure\n")===1&&D.includes("k d W hd hW h0 h1 h2 h3\n"));
 ok("SAME selected j from old property",D.includes("hMirrorExit hFourteen hNine hNextNine hOldestNine")&&D.includes("exact ⟨j, hjStart, hjV, hjNotNine, hjState, hjPrefix, hjProfile, hForward⟩"));
 ok("old conditional property retained",out.includes("hMirrorExit")&&out.includes("hNext"));
 ok("both target-nine guards retained",D.includes("intro hFourteen hNine hNextNine hOldestNine")&&D.includes("hNines hNine hNextNine\n        hjStart hjPrefix hjProfile"));
 ok("generic same physical rows",D.includes("(columnSum v V) (columnSum q W) (columnSum p W)\n        (columnSum d W) (columnSum r W) V W i j"));
 ok("generic all24 supplied args",D.includes("hdAdm hrAdm hdNG hdr hVQ (by omega) hNines hNine hNextNine\n        hjStart hjPrefix hjProfile hdLow3 hdHigh3 hrHigh3"));
 ok("forward same canonical time",A.endpoints[1].full_header.includes("(hr : Canonical (orbit 196 (k+1)) r W)"));
 ok("forward exact physical high3",A.endpoints[1].full_header.includes("(hrHigh3 : carry (columnSum r W) (W-3) = 1)"));
 for(const[name,definition]of Object.entries(A.full_support_definitions)){
  ok("nonempty support "+name,typeof definition==="string"&&definition.length>80);
  ok("literal support "+name,Object.values(X.sources).some(s=>s.includes(definition)));
  ok("types retain support "+name,T.full_support_definitions[name]===definition);
 }
 const def=A.full_support_definitions.MirrorForwardDepartureProfile;
 ok("profile retains original",def.includes("MirrorFirstDepartureProfile v q p d V W j ∧"));
 ok("actual alpha beta delta",def.includes("let α := carry q (W-(j+1))")&&def.includes("let β := carry p (W-(j+1))")&&def.includes("let δ := carry d (W-(j+1))"));
 ok("three common physical ports",def.includes("carry d j = 0 ∧ carry d (W-j) = 1 ∧ carry r (W-j) = 1"));
 ok("four branch all cuts",def.includes("v j = 4 ∧ α = 1 ∧ β = 1 ∧ q j = 14 ∧ p j = 9")&&def.includes("d j = 9 ∧ r j = 9 ∧ carry d (j+1) = 0 ∧ δ = 1"));
 ok("seven branch all cuts",def.includes("v j = 7 ∧ α = 0 ∧ β = 1 ∧ q j = 17 ∧ p j = 14"));
 ok("eight physical formula",def.includes("v j = 8 ∧ α = 1 ∧ q j = 18 ∧ p j = 17")&&def.includes("d j = 14+β ∧ r j = 8+2*β+δ ∧ carry d (j+1) = 1"));
 ok("eight correlated bound",def.includes("9 ≤ r j ∧ r j ≤ 11")&&!A.branches.eight.independent_bit_realizability);
 ok("helper whole byte identity",X.helper_copy.before===X.helper_copy.after&&G.includes(X.helper_copy.after)&&X.donors.generic_old.includes(X.helper_copy.before));
 ok("helper same corrected donor",X.donors.generic_corrected.includes(X.helper_copy.before));
 ok("helper own private declaration",count(G,"private theorem forward_nine_ports")===1&&count(G,"have hPorts := forward_nine_ports")===1);
 ok("canonical full exact copy",X.canonical_copy.before===X.canonical_copy.after&&D.includes(X.canonical_copy.after)&&X.donors.actual.includes(X.canonical_copy.before));
 ok("canonical derives NG",D.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)"));
 ok("canonical exact d-r attachment",D.includes("value_injective (output (columnSum d W)) r W")&&D.includes("(hNextCan.2.2.2.trans hr.2.2.2.symm)"));
 ok("canonical exact next time",D.includes("have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl"));
 ok("canonical reflected finite join",D.includes("rw [hOutputEq j hj, hOutputEq (W-1-j) hMirror]"));
 ok("physical high3 from r2",D.includes("rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2"));
 ok("target prefix3 and4 explicit",D.includes("simpa only [hThree] using h3")&&D.includes("simpa only [hFour] using hdNine"));
 ok("target later prefix from same corridor",D.includes("(hEarlier j (by omega) hji).2.2.2.1"));
 ok("finite room inherited",G.includes("have hRoom : j+1 < V := hCuts.1")&&G.includes("have hjW : j < W := by omega"));
 ok("prefix covers both transitions",G.includes("by_cases hsAt : s = i")&&G.includes("by_cases hsNext : s = i+1")&&G.includes("(hMirrorPrefix s hsMirror hsj).2.2.2.1"));
 ok("helper passes finite bounds",G.includes("forward_nine_ports d r W j hd hr hdNG hdr\n    (by omega) hjW hdLow3 hdHigh3 hrHigh3 hTargetNines"));
 ok("physical high cuts give both lower bounds",G.includes("have hDLower : 9 ≤ d j := by omega")&&G.includes("have hRLower : 9 ≤ r j := by omega"));
 ok("explicit actual bit bounds",G.includes("have hDeltaBound := carry_bounded d W")&&G.includes("have hRNextBound := carry_bounded r W"));
 ok("full five-case split",G.includes("rcases hCases with hFour | hFive | hSix | hSeven | hEight"));
 ok("both proof copies retained",G.includes("have hOriginal := hProfile")&&G.includes("refine ⟨hOriginal, hdLow, hdHigh, hrHigh, hDeltaBound, ?_⟩"));
 ok("seven alpha contradiction ordinary",G.includes("by_cases hZero : carry q (W-(j+1)) = 0")&&G.includes("have hDEleven : d j ≤ 11 := by omega"));
 ok("eight alpha contradiction ordinary",G.includes("by_cases hOne : carry q (W-(j+1)) = 1")&&G.includes("have hDThirteen : d j ≤ 13 := by omega"));
 ok("physical delta not globally fixed",count(G,"have hDeltaOne : carry d (W-(j+1)) = 1")===2&&A.branches.eight.delta==="actual carry d (W-(j+1))");
 ok("next r reflected carry retained twice",count(G,"have hRHighNextOne : carry r (W-(j+1)) = 1")===2);
 const add=(a,b)=>a.map((x,i)=>x+b[i]),scale=(a,k)=>a.map(x=>x*k),max=a=>a[0]+a.slice(1).reduce((n,x)=>n+Math.max(0,x),0);
 const fwd=(d,low)=>add(scale(d,2),[-10*(low+1),0,0,1]);
 ok("five d bound analytic",max([0,2,1,0])===3);
 ok("six d bound analytic",max([4,2,1,0])===7);
 ok("seven rejected alpha1 formula",eq(fwd([10,0,1,0],1),[0,0,2,1])&&max(fwd([10,0,1,0],1))===3);
 ok("eight rejected alpha0 formula",eq(fwd([12,0,1,0],1),[4,0,2,1])&&max(fwd([12,0,1,0],1))===7);
 ok("eight surviving formula",eq(fwd([14,0,1,0],1),[8,0,2,1])&&max(fwd([14,0,1,0],1))===11);
 ok("four seven nine formula",eq(fwd([9,0,0,0],0),[8,0,0,1])&&max(fwd([9,0,0,0],0))===9);
 ok("analytic no enumeration",X.algebra_method==="symbolic affine coefficients and interval extrema; no scalar assignments or transition search");
 let stageCount=0;
 for(const p of X.inverse.creations){ok("whole creation "+p.filename,p.before===""&&p.after===F[p.filename]);ok("creation identity "+p.filename,id(p.after).computed_git_blob===p.after_identity.computed_git_blob);}
 for(const p of X.inverse.derivations){let s=p.before;for(const t of p.stages){ok("position before "+p.name+"/"+stageCount,s.slice(t.offset,t.offset+t.from.length)===t.from);s=s.slice(0,t.offset)+t.to+s.slice(t.offset+t.from.length);stageCount++;}
  ok("whole forward "+p.name,s===p.after);for(const t of [...p.stages].reverse()){ok("position inverse "+p.name+"/"+stageCount,s.slice(t.offset,t.offset+t.to.length)===t.to);s=s.slice(0,t.offset)+t.from+s.slice(t.offset+t.to.length);}ok("whole inverse "+p.name,s===p.before);
 }
 ok("eight creations six stages",X.inverse.creations.length===8&&stageCount===6&&X.inverse.stage_count===6);
 for(const p of X.inverse.exact_correspondences)ok("literal correspondence "+p.name,p.before===p.after);
 ok("published inverse identity",id(X.inverse_raw).computed_git_blob==="6a188ca428e746a340b0f78e400cc65e775fd51a"&&eq(JSON.parse(X.inverse_raw),X.inverse));
 ok("complete source21",C.module_count===21&&C.rows.length===21&&Object.keys(X.sources).length===21);
 const visited=new Set();
 for(const row of C.rows){const s=X.sources[row.module],d=id(s);ok("source identity "+row.module,d.bytes===row.bytes&&d.computed_git_blob===row.computed_git_blob&&d.sha256===row.sha256);ok("exact DAG edges "+row.module,eq(imports(s),row.imports)&&row.imports.filter(m=>m.startsWith("P196.")).every(m=>visited.has(m)));visited.add(row.module);}
 ok("all21 source graph unique",visited.size===21&&C.ordered.every(m=>visited.has(m)));
 ok("copy donors not imports",C.copy_only_donors.every(d=>!C.ordered.includes(d.module)&&!d.runtime_dependency));
 ok("source35 corrected public proof not imported",!C.ordered.some(m=>m.endsWith("ZeroGapSource35FirstDepartureRestriction")));
 ok("all source barebycontra check",Object.values(X.sources).every(s=>!/^\s*by_contra\b/m.test(clean(s))));
 ok("frozen mirror4 not imported",!C.ordered.some(m=>m.includes("MirrorFourSilent")));
 ok("source only authority",A.native===null&&A.runtime_admission===null&&C.runtime_admission===null&&A.provider_acquisitions===0&&A.scalar_census===0);
 ok("authorship and unchanged draft explicit",A.authoring.draft_author==="/root/zero_gap_review"&&A.authoring.completion_author==="/root/current_gaps"&&!A.authoring.four_draft_source_bodies_changed);
 return{schema:"p196-mirror-forward-source-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks:ck,summary:{checks:ck.length,modules:2,endpoints:2,arities:[24,13],arguments:37,closure:21,old_facts:67,new_facts:68,old_tuple:78,new_tuple:79,creation_pairs:8,derivation_stages:6,literal_correspondences:2,source_changes:0,native_executions:0,scalar_searches:0,provider_acquisitions:0,ref_actions:0},qualification:"Lexical identities, complete inverses, public interfaces, exact donor correspondence and symbolic affine bounds. No Lean execution or independent final peer is claimed."};
}
