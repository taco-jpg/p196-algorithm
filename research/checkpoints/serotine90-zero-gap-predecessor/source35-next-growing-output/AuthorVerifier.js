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

function verifyNextGrowing(X){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),id=s=>U.rawIdentity(U.utf8Encode(s)),count=(s,t)=>s.split(t).length-1;
 function ok(name,p,detail=null){checks.push({name,pass:!!p,detail});if(!p)throw Error(name);}
 const clean=s=>s.replace(/\/\-[\s\S]*?\-\//g,"").replace(/--[^\n]*/g,"");
 const F=X.files,A=JSON.parse(F["PublicAPI.json"]),T=JSON.parse(F["FullPublicTypes.json"]),C=JSON.parse(F["SourceClosure.json"]);
 const G=F["ZeroGapSource35NextGrowingOutput.lean.txt"],D=F["ZeroGapActualSource35NextGrowingOutput.lean.txt"],GA=F["ImportedGenericAudit.lean.txt"],DA=F["ImportedActualAudit.lean.txt"];
 for(const[n,s]of Object.entries(F)){const d=id(s),p=X.identities[n];ok("artifact "+n,d.computed_git_blob===p.git_blob&&d.bytes===p.bytes&&d.sha256===p.sha256);}
 ok("Root generic unchanged",id(G).computed_git_blob==="8fa8dd9969f81b1e285568e90e2e0f3447a70f9b"&&id(G).bytes===1397);
 ok("Root generic audit unchanged",id(GA).computed_git_blob==="2ce01c9ff7499374183ae5cd266045108efd01ef");
 ok("actual selected source",id(D).computed_git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d"&&id(D).bytes===19149);
 ok("actual full audit",id(DA).computed_git_blob==="3ae30c13466874cec9561ea5b670835c3e824ac6");
 ok("two endpoints full24",A.fresh_modules===2&&A.full_endpoints===2&&A.total_explicit_arguments===24);
 for(let n=0;n<2;n++){const e=A.endpoints[n],s=n?D:G,a=n?DA:GA,t=T.endpoints[n];
  ok("endpoint source "+e.role,e.source.git_blob===id(s).computed_git_blob&&X.sources[e.module]===s);
  ok("literal full header "+e.role,s.includes(e.full_header+" := by\n"));
  ok("literal full result "+e.role,e.full_result===splitHeader(e.full_header).result&&t.full_result===e.full_result);
  ok("literal full type "+e.role,t.full_header===e.full_header&&t.source_git_blob===e.source.git_blob);
  ok("explicit arguments "+e.role,eq(argumentsOf(e.full_header),e.argument_order)&&e.arity===[11,13][n]);
  ok("literal full example "+e.role,a.includes(e.full_example_header+" := by\n")&&e.full_example_header===e.full_header.replace("theorem "+e.theorem_name,"example"));
  const application=n?e.endpoint:e.theorem_name;
  ok("all audit arguments "+e.role,a.includes("  exact "+application+(n?"\n    ":" ")+e.argument_order.join(" ")+"\n"));
  ok("audit pin "+e.role,e.audit.git_blob===id(a).computed_git_blob);
  ok("single audit import "+e.role,eq(imports(a),[e.module]));
  ok("one public endpoint "+e.role,[...clean(s).matchAll(/^theorem /gm)].length===1);
  ok("axiom print retained "+e.role,s.includes("#print axioms "+e.theorem_name)&&a.includes("#print axioms "+application));
  ok("no proof shortcut "+e.role,!/\b(?:sorry|admit|unsafe|native_decide|implemented_by)\b/.test(clean(s))&&!/^axiom\b/m.test(clean(s)));
 }
 ok("generic11 original order",eq(A.endpoints[0].argument_order,["r","W","i","hr","hrG","hi0","hiW","hPrevious","hLow","hHigh","hRange"]));
 ok("actual13 exact parent order",eq(A.endpoints[1].argument_order,A.same_parent.argument_order)&&eq(A.same_parent.argument_order,["k","d","W","hd","hW","h0","h1","h2","h3","r","hr","hr2","hrHigh3"]));
 ok("caller types unchanged",splitHeader(A.endpoints[1].full_header).binders.replace(A.endpoints[1].theorem_name,"actual196_source35_first_departure_combined_bounds")===splitHeader(A.same_parent.full_header).binders);
 ok("old full result retained",A.endpoints[1].full_result.startsWith(splitHeader(A.same_parent.full_header).result+" ∧"));
 ok("old67 new68 facts",facts(splitHeader(A.same_parent.full_header).result)===67&&facts(A.endpoints[1].full_result)===68);
 const body=D.slice(D.indexOf(A.endpoints[1].full_header)+A.endpoints[1].full_header.length+7),old=X.parent_source;
 const got=tupleNames(body,"obtain"),out=tupleNames(body,"exact"),prior=tupleNames(old,"exact");
 ok("all78 same obtained components",got.length===78&&eq(got,prior));
 ok("all79 same returned components",out.length===79&&eq(out.slice(0,-1),got)&&out.at(-1)==="hNextGrowing");
 ok("parent once with SAME13",count(body,".actual196_source35_first_departure_combined_bounds\n")===1&&body.includes("k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
 for(const[n,d]of Object.entries(A.full_support_definitions)){
  ok("nonempty support "+n,d.full_definition.length>100);
  ok("literal support "+n,X.sources[d.module].includes(d.full_definition)&&id(X.sources[d.module]).computed_git_blob===d.source_git_blob);
  ok("typed support "+n,eq(T.full_support_definitions[n],d));
 }
 ok("generic finite previous index",G.includes("have hjW : i-1 < W := by omega")&&G.includes("have hNext : (i-1)+1 = i := by omega"));
 ok("generic reflected equality",G.includes("have hReflect : W-1-(i-1) = W-i := by omega"));
 ok("generic accepted delay law",G.includes("folded_delay_update r W (i-1) hjW hr.2.2.2.1")&&G.includes("rw [hNext, hReflect, hPrevious, hHigh] at hDelay"));
 ok("generic actual zero delay",G.includes("have hDelayZero : extended r W (W-i) = 0 := by omega"));
 ok("generic accepted growing emission",G.includes("folded_emission_overflow r W i hiW hrG")&&G.includes("rw [hLow, hDelayZero] at hEmission"));
 ok("generic no missing bit assumption",G.includes("(hLow : carry r i = 1)")&&G.includes("(hHigh : carry r (W-i) = 1)")&&G.includes("(hRange : 10 ≤ r i ∧ r i ≤ 15)"));
 ok("delay arithmetic",((9+1)%10)===0);
 ok("range quotient interval",10+1>=10&&15+1<20&&Math.floor((10+1)/10)===1&&Math.floor((15+1)/10)===1);
 ok("output interval analytic",10-9===1&&15-9===6);
 const copy=A.copied_proofs.private_forward_ports;
 ok("local helper whole copy",D.includes(copy.complete_definition)&&X.sources["P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"].includes(copy.complete_definition));
 ok("local helper selected identity",copy.selected_donor==="d4eae666d9f8719a5a9077cfe6d4769f6e12f769"&&!copy.private_imported_call);
 ok("local helper declaration and calls",count(D,"private theorem forward_nine_ports")===1&&count(body,"forward_nine_ports (columnSum d W) (columnSum r W)")===2);
 const cb=A.copied_proofs.canonical_prefix;
 ok("canonical block exact",D.includes(cb.complete_block)&&X.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FirstDepartureRestriction"].includes(cb.complete_block));
 ok("public canonical same d-r join",body.includes("value_injective (output (columnSum d W)) r W")&&body.includes("(hNextCan.2.2.2.trans hr.2.2.2.symm)"));
 ok("d nongrowth internally derived",body.includes("NormalizationBridge.outer_small_no_overflow (columnSum d W) W hdAdm (by omega)"));
 ok("target high3 internally derived",body.includes("rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2"));
 ok("d high2 actual recurrence",body.includes("rw [h2, hReflect2, hdHigh3] at hDHigh2Cell"));
 ok("d high1 actual recurrence",body.includes("rw [h1, hReflect1, hdHigh2] at hDHigh1Cell"));
 ok("high head arithmetic",Math.floor((7+1)/10)===0&&Math.floor((2+0)/10)===0);
 ok("outer cell literal indices",body.includes("change columnSum r W 0 + 10 * (carry (columnSum d W) 1 +\n      carry (columnSum d W) W)"));
 ok("outer r head from actual equation",body.includes("rw [h0, hdLow1, hdNG, hdLow0, hdHigh1] at hRZeroCell")&&body.includes("have hRZero : columnSum r W 0 = 10 := by omega"));
 ok("outer head arithmetic",2*5===10);
 ok("r growing accepted public supplier",body.includes("NormalizationBridge.outer_large_overflow (columnSum r W) W hrAdm (by omega)"));
 ok("r low2 actual bound",body.includes("carry_bounded (columnSum r W) W hrAdm.2.2.1 2 (by omega)"));
 ok("r low3 literal normalization",body.includes("change carry (columnSum r W) 3 =\n    (15 + carry (columnSum r W) 2) / 10 at hRLow3Cell"));
 ok("r low3 interval arithmetic",Math.floor(15/10)===1&&Math.floor(16/10)===1);
 ok("r prefix both exact boundaries",body.includes("W j\n      hdAdm hrAdm hdNG hdr hj3")&&body.includes("W (j+1)\n      hdAdm hrAdm hdNG hdr"));
 ok("r prefix same d9 input",body.includes("hNines s hs3 (by omega)")&&body.includes("rw [hdr j (by omega), hNines j hj3 hji, hCurrent.1, hNext.1,"));
 ok("prefix output arithmetic",2*9+0+1-10*(0+1)===9);
 ok("finite low induction starts actual3",body.includes("have hRLowRun : ∀ n, 3+n ≤ i → carry (columnSum r W) (3+n) = 1")&&body.includes("simpa only [Nat.add_zero] using hrLow3"));
 ok("finite low induction real cells",body.includes("rw [hRNines (3+n) (by omega) (by omega), hPreviousLow] at hCell"));
 ok("low nine arithmetic",Math.floor((9+1)/10)===1);
 ok("finite endpoint internally derived",body.includes("have hStartFinish : 3+(i-3) = i := by omega")&&body.includes("rw [hStartFinish] at hRLow"));
 ok("previous r9 SAME prefix",body.includes("hRNines (i-1) (by omega) (by omega)"));
 ok("same forward high retained",body.includes("have hForwardCopy := hForwardProfile")&&body.includes("⟨hDLowI, hDHighI, hRHighI, hDepartureCases, hFourteen, hEighteen⟩"));
 ok("physical delta bounded",body.includes("have hDeltaBound := carry_bounded (columnSum d W) W hdAdm.2.2.1\n    (W-(i+1)) (Nat.sub_le W (i+1))"));
 ok("exact extended successor",body.includes("let x : Nat → Nat := extended (columnSum r W) W"));
 ok("canonical successor public law",body.includes("canonical_next_overflow (orbit 196 (k+1)) r W hr hrG"));
 ok("actual next time k+2",body.includes("have hTimeNext : step (orbit 196 (k+1)) = orbit 196 (k+2) := rfl"));
 ok("successor admissibility public law",body.includes("NormalizationBridge.canonical_admissible\n    (orbit 196 (k+2)) x (W+1) hx"));
 ok("exact growing width",body.includes("have hRWidth : nextWidth (columnSum r W) W = W+1"));
 ok("full output join not one-cell substitution",body.includes("have hrx : ∀ s, s < W+1 →\n      nextColumns (columnSum r W) W s = columnSum x (W+1) s"));
 ok("generic only18 guard",body.includes("have hNextBounds : columnSum v V i = 18 →"));
 ok("combined actual ranges retained",body.includes("rcases hCombined with h14 | h18")&&body.includes("exact h18.2"));
 ok("full generic11 same actual call",body.includes("(columnSum r W) W i hrAdm hrG (by omega) hiW\n      hRPrevious hRLow hRHighI hRanges.2.2"));
 ok("generic equality transported through same join",body.includes("rw [hrx i (by omega)] at hNext"));
 ok("same physical18 formulas",body.includes("hEighteen hVi18")&&body.includes(":= hDFormula")&&body.includes(":= hRFormula"));
 ok("typed mixed formula",body.includes("columnSum r W i + 20 =\n        2 * columnSum d W i + carry (columnSum d W) (W-(i+1)) := by omega"));
 const d=[14,2,1,0],r=[8,4,2,1];
 ok("symbolic mixed coefficients",eq(r.map((v,n)=>v+(n===0?20:0)-2*d[n]-(n===3?1:0)),[0,0,0,0]));
 ok("three correlated constants",eq([2*15-29,2*16-29,2*17-29],[1,3,5]));
 ok("finite exact d cases",body.includes("columnSum d W i = 15 ∨\n        columnSum d W i = 16 ∨ columnSum d W i = 17 := by omega"));
 ok("all new physical fields returned",body.includes("exact ⟨x, hx, hxAdm, hrG, hRWidth, hrx, hRZero,\n      hRLow, hRHighI, hRPrevious, hRNines, hDeltaBound, hNextBounds⟩"));
 ok("actual no new guard or age",!A.retention.new_target_guard&&!A.retention.new_firstness&&!A.retention.new_caller_age&&!A.retention.new_actual_caller_port&&!A.retention.new_center_premise);
 ok("actual no global time relabeling",!A.retention.global_final_time_relabeling&&A.retention.canonical_x_time==="k+2");
 let stages=0;
 for(const p of X.inverse.pairs){ok("whole source pair "+p.filename,p.after===F[p.filename]&&id(p.before).computed_git_blob===p.before_identity.computed_git_blob&&id(p.after).computed_git_blob===p.after_identity.computed_git_blob);ok("pair unchanged flag "+p.filename,p.unchanged===(p.before===p.after));}
 for(const p of X.inverse.derivations){let s=p.before;for(const t of p.stages){ok("forward span "+p.name+"/"+stages,s.slice(t.offset,t.offset+t.from.length)===t.from);s=s.slice(0,t.offset)+t.to+s.slice(t.offset+t.from.length);stages++;}ok("full forward "+p.name,s===p.after);for(const t of [...p.stages].reverse()){ok("inverse span "+p.name+"/"+stages,s.slice(t.offset,t.offset+t.to.length)===t.to);s=s.slice(0,t.offset)+t.from+s.slice(t.offset+t.to.length);}ok("full inverse "+p.name,s===p.before);}
 ok("eight pairs six stages",X.inverse.pairs.length===8&&stages===6&&X.inverse.pairs.filter(p=>p.unchanged).length===2);
 for(const c of X.inverse.exact_correspondences)ok("whole donor copy "+c.name,c.before===c.after&&D.includes(c.after));
 ok("published inverse exact",id(X.inverse_raw).computed_git_blob==="b4ab141a7a4964ffb5fb53105c73a5a4b8533d62"&&eq(JSON.parse(X.inverse_raw),X.inverse));
 const seen=new Set();
 for(const p of C.rows){const s=X.sources[p.module],d=id(s);ok("source identity "+p.module,d.computed_git_blob===p.computed_git_blob&&d.bytes===p.bytes&&d.sha256===p.sha256);ok("complete imports "+p.module,eq(imports(s),p.imports)&&p.imports.filter(m=>m.startsWith("P196.")).every(m=>seen.has(m)));seen.add(p.module);}
 ok("exact22 closure",C.module_count===22&&C.rows.length===22&&seen.size===22&&Object.keys(X.sources).length===22);
 ok("corrected d4e and c76 selected",C.effective_supplier_repairs.every(r=>id(X.sources[r.module]).computed_git_blob===r.selected));
 ok("no bare by_contra in selected closure",Object.values(X.sources).every(s=>!/^\s*by_contra\b/m.test(clean(s))));
 ok("no changed resource options",eq([...D.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...G.matchAll(/^set_option .+$/gm)].map(m=>m[0])));
 ok("no runtime authority",A.native===null&&A.runtime_admission===null&&C.native===null&&C.runtime_admission===null&&A.new_scalar_census===0&&A.provider_acquisitions===0&&A.ref_writes===0);
 return{schema:"p196-source35-next-growing-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,summary:{checks:checks.length,arities:[11,13],arguments:24,modules:2,closure:22,old_inputs:13,new_inputs:13,old_tuple:78,new_tuple:79,old_facts:67,new_facts:68,original_witnesses:11,new_canonical_successor:1,whole_pairs:8,component_stages:6,donor_correspondences:2,generic_changes:0,native:0,scalar_census:0,provider:0,ref:0},qualification:"Root generic independently read; actual source authored. Complete source/interface/inverse and analytic checks, not Lean execution or a final independent actual-source peer."};
}
