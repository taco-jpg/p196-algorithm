function cohortByteUtility(){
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
return P196RawDataBytes;
}
function verifyCohort22Assembly(input) {
  const U=cohortByteUtility(), checks=[];
  const assert=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,pass:true,...(detail===null?{}:{detail})});};
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const keys=x=>Object.keys(x).sort();
  const eqKeys=(a,b)=>same(keys(a),[...b].sort());
  const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
  function splitHeader(s) {
    let depth=0;
    for(let i=0;i<s.length;i++){
      if("([{".includes(s[i]))depth++;
      else if(")]}".includes(s[i]))depth--;
      else if(s[i]===":"&&depth===0)return {binders:s.slice(0,i),result:s.slice(i+1).trim()};
    }
    throw Error("No outer result delimiter");
  }
  function argumentsOf(s) {
    const b=splitHeader(s).binders,out=[];let depth=0,start=-1;
    for(let i=0;i<b.length;i++){
      if(b[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(b[i]===")"){depth--;if(depth===0){const block=b.slice(start,i),colon=block.indexOf(":");if(colon<0)throw Error("Untyped explicit group");out.push(...block.slice(0,colon).trim().split(/\s+/));}}
    }
    return out;
  }
  function strings(v) {if(typeof v==="string")return[v];if(!v||typeof v!=="object")return[];return Object.values(v).flatMap(strings);}
  function allNull(x) {return Object.entries(x).every(([k,v])=>k==="ready"?v===false:v===null);}
  const inv=input.inverse, files={};
  assert("complete assembly pair count",inv.pairs.length===68);
  let copies=0,creations=0,positions=0;
  for(const p of inv.pairs) {
    assert("unique assembly destination "+p.name,!Object.hasOwn(files,p.name));
    assert("before identity "+p.name,same(id(p.before),p.before_identity));
    assert("after identity "+p.name,same(id(p.after),p.after_identity));
    let forward=p.before;
    for(const s of p.stages) {
      const removed=p[s.removed_field],inserted=p[s.inserted_field];
      if(typeof removed!=="string"||typeof inserted!=="string"||forward.slice(s.position,s.position+removed.length)!==removed)throw Error("Stage mismatch "+p.name);
      forward=forward.slice(0,s.position)+inserted+forward.slice(s.position+removed.length);
      positions++;
    }
    let reverse=p.after;
    for(const s of [...p.stages].reverse()) {
      const removed=p[s.inserted_field],inserted=p[s.removed_field];
      if(reverse.slice(s.position,s.position+removed.length)!==removed)throw Error("Inverse mismatch "+p.name);
      reverse=reverse.slice(0,s.position)+inserted+reverse.slice(s.position+removed.length);
    }
    assert("whole forward and inverse "+p.name,forward===p.after&&reverse===p.before);
    if(p.kind==="immutable_existing_blob_copy"){
      copies++;assert("immutable source or audit copy "+p.name,p.before===p.after&&id(p.after).computed_git_blob===p.origin_git_blob&&/^(sources|dependencies|audits)\//.test(p.name));
    }else{
      creations++;assert("whole metadata creation "+p.name,p.kind==="new_metadata_whole_creation"&&p.before===""&&p.origin_git_blob===null&&!/^(sources|dependencies|audits)\//.test(p.name));
    }
    assert("inert publication path "+p.name,p.path===input.directory+"/"+p.name&&!p.path.startsWith("lean/")&&!p.path.startsWith(".github/"));
    files[p.name]=p.after;
  }
  assert("copy and creation accounting",copies===57&&creations===11&&positions===68&&same(inv.counts,{files:68,immutable_copies:57,metadata_creations:11,stages:68,positions:68}));
  assert("no new proof or audit mutation claim",inv.source_mutations===0&&inv.audit_mutations===0&&inv.original_mirror7_author_inverse===null);
  const S=JSON.parse(files["SourceInventory.json"]), A=JSON.parse(files["FullPublicAPI.json"]), T=JSON.parse(files["FullPublicTypes.json"]),
    D=JSON.parse(files["SourceDefinitions.json"]), C=JSON.parse(files["ImportClosure.json"]), R=JSON.parse(files["Registry.json"]),
    P=JSON.parse(files["DependencyRequirements.json"]), F=JSON.parse(files["TargetDefinitions.json"]),
    V=JSON.parse(files["Provenance.json"]), I=JSON.parse(files["Inventory.json"]);
  const rows=S.rows, byModule=Object.fromEntries(rows.map(r=>[r.module,r])), sourceByModule=Object.fromEntries(rows.map(r=>[r.module,files[r.relative_copy]]));
  const fresh=rows.filter(r=>r.role==="fresh_target"), old=rows.filter(r=>r.role==="previously_accepted_prerequisite"), conditional=rows.filter(r=>r.role==="conditional_exact_nine_prerequisite");
  assert("source partition 22 plus 8 plus 5",rows.length===35&&fresh.length===22&&old.length===8&&conditional.length===5&&keys(byModule).length===35);
  assert("fixed selected target pins",same(input.selected_targets.map(r=>[r.module,r.git_blob]),C.roots.map(m=>[m,byModule[m].git_blob])));
  assert("complete fixed source selection",same(input.selected_sources.map(r=>[r.module,r.git_blob,r.role]),rows.map(r=>[r.module,r.git_blob,r.role])));
  let edgeCount=0;const external=new Set();
  for(const r of rows) {
    const raw=sourceByModule[r.module],got=id(raw),im=imports(raw);
    assert("literal selected source "+r.module,got.computed_git_blob===r.git_blob&&got.bytes===r.bytes&&got.sha256===r.sha256);
    assert("canonical source path "+r.module,r.canonical_path==="lean/"+r.module.replaceAll(".","/")+".lean");
    assert("exact direct imports "+r.module,same(im,r.imports)&&same(im,F.APPLICATION_SOURCE_GRAPH[r.module]));
    for(const dep of im){if(Object.hasOwn(byModule,dep))edgeCount++;else external.add(dep);}
    if(r.role==="fresh_target") {
      assert("bounded fresh source completeness "+r.module,!/^\s*(?:by_contra|sorry|admit|native_decide)\b/m.test(raw));
      assert("target dependency map "+r.module,same(F.APPLICATION_FRESH_DEPENDENCIES[r.module],im));
    }
  }
  assert("closed graph 51 edges and Std only",edgeCount===51&&same([...external],["Std"])&&C.project_edges===51);
  const seen=new Set(),active=new Set(),order=[];
  function visit(m){if(seen.has(m))return;if(active.has(m))throw Error("Cycle "+m);active.add(m);for(const dep of byModule[m].imports)if(dep!=="Std"){if(!byModule[dep])throw Error("Missing "+dep);visit(dep);}active.delete(m);seen.add(m);order.push(m);}
  for(const m of C.roots)visit(m);
  assert("all and only reachable 35 source nodes",seen.size===35&&same([...seen].sort(),keys(byModule)));
  assert("derived topological order",same(order,C.topological_order)&&same(order,F.APPLICATION_COMPILE_CLOSURE));
  assert("fresh topological order",same(order.filter(m=>byModule[m].role==="fresh_target"),C.fresh_topological_order));
  assert("source ordinals match graph order",rows.every((r,i)=>r.module===order[i]&&r.topological_ordinal===i));
  assert("no graph omissions or edits",C.missing.length===0&&C.cycles.length===0&&C.namespace_or_import_edits===0);
  assert("full source graph keys",eqKeys(F.APPLICATION_SOURCE_GRAPH,order)&&eqKeys(F.APPLICATION_FRESH_DEPENDENCIES,C.roots));
  const endpoints=A.endpoints, endpointNames=endpoints.map(e=>e.endpoint);
  assert("24 full public endpoint names",endpoints.length===24&&new Set(endpointNames).size===24);
  assert("382 explicit arguments",endpoints.reduce((n,e)=>n+e.arity,0)===382&&A.explicit_arguments===382&&T.full_explicit_arguments===382);
  const typeMaps=["source_headers","imported_example_headers","result_types","argument_orders","argument_counts","proof_delimiters"];
  for(const k of typeMaps)assert("complete public type map "+k,eqKeys(T[k],endpointNames));
  for(const k of ["APPLICATION_EXPLICIT_ARGUMENT_COUNTS","APPLICATION_PUBLIC_TYPES","APPLICATION_RESULT_TYPES","APPLICATION_AUDIT_DELIMITERS"])assert("complete target endpoint map "+k,eqKeys(F[k],endpointNames));
  const originByFamily=input.origin_apis;
  assert("all twelve original API records",keys(originByFamily).length===12);
  for(const [family,r] of Object.entries(originByFamily)){
    assert("original API identity "+family,id(r.raw).computed_git_blob===r.git_blob);
    assert("provenance API pin "+family,V.origin_apis[family].git_blob===r.git_blob);
  }
  let declarationCount=0,axiomCommands=0;
  for(const r of fresh) {
    const raw=sourceByModule[r.module],decl=[...raw.matchAll(/^theorem ([A-Za-z0-9_']+)\b/gm)].map(m=>m[1]), expected=endpoints.filter(e=>e.module===r.module);
    declarationCount+=decl.length;
    assert("complete public declaration set "+r.module,same(decl,expected.map(e=>e.theorem_name)));
    for(const e of expected) {
      const start=raw.indexOf(e.source_header),headerEnd=raw.indexOf(":= by",start);
      assert("nonempty exact full source header "+e.endpoint,e.source_header.length>0&&start>=0&&headerEnd===start+e.source_header.length&&raw.slice(start,headerEnd)===e.source_header);
      assert("literal example and delimiter "+e.endpoint,e.full_example_header===e.source_header.replace(/^theorem [A-Za-z0-9_']+/,"example")&&e.source_proof_delimiter===":= by"&&e.audit_proof_delimiter===":= by");
      const args=argumentsOf(e.source_header), result=splitHeader(e.source_header).result;
      assert("derived full result and argument order "+e.endpoint,result===e.full_result&&same(args,e.argument_order)&&args.length===e.arity);
      assert("source type maps "+e.endpoint,T.source_headers[e.endpoint]===e.source_header&&T.imported_example_headers[e.endpoint]===e.full_example_header&&T.result_types[e.endpoint]===result&&same(T.argument_orders[e.endpoint],args)&&T.argument_counts[e.endpoint]===args.length&&T.proof_delimiters[e.endpoint]===":= by");
      assert("target result and full-header maps "+e.endpoint,F.APPLICATION_PUBLIC_TYPES[e.endpoint]===e.source_header&&F.APPLICATION_RESULT_TYPES[e.endpoint]===result&&F.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e.endpoint]===args.length&&F.APPLICATION_AUDIT_DELIMITERS[e.endpoint]===":= by");
      const o=originByFamily[e.family],ss=strings(JSON.parse(o.raw));
      assert("original public header preservation "+e.endpoint,e.origin_api_git_blob===o.git_blob&&ss.includes(e.origin_api_header)&&e.origin_api_header.trimEnd()===e.source_header.trimEnd()&&e.origin_header_exact===(e.origin_api_header===e.source_header));
      const commands=[...raw.matchAll(/^#print axioms ([A-Za-z0-9_.']+)\s*$/gm)].map(m=>m[1]);
      assert("source axiom command "+e.endpoint,commands.includes(e.endpoint)||commands.includes(e.theorem_name));axiomCommands++;
    }
  }
  assert("source endpoint coverage",declarationCount===24&&axiomCommands===24);
  assert("22 imported files",F.APPLICATION_IMPORTED_AUDIT_INPUTS.length===22);
  let examples=0;
  for(let n=0;n<F.APPLICATION_IMPORTED_AUDIT_INPUTS.length;n++) {
    const r=F.APPLICATION_IMPORTED_AUDIT_INPUTS[n],name=r.path.slice(input.directory.length+1),raw=files[name],got=id(raw),
      expected=endpoints.filter(e=>e.module===r.module), starts=[...raw.matchAll(/^example\b/gm)].map(m=>m.index);
    assert("exact original audit "+n,got.computed_git_blob===r.git_blob&&got.bytes===r.bytes&&r.git_blob===input.selected_audits[n].git_blob&&r.module===input.selected_audits[n].module);
    assert("audit source import "+n,imports(raw).includes(r.module)&&imports(raw).every(m=>Object.hasOwn(byModule,m)||m==="Std"));
    assert("full imported endpoint rows "+n,same(r.endpoints,expected.map(e=>e.endpoint))&&same(r.explicit_arguments,expected.map(e=>e.arity))&&same(r.full_example_headers,expected.map(e=>e.full_example_header))&&r.proof_delimiter===":= by"&&starts.length===expected.length);
    for(let j=0;j<starts.length;j++){
      const e=expected[j],p=raw.indexOf(":= by",starts[j]),header=raw.slice(starts[j],p),
        tail=raw.slice(p+5,starts[j+1]??raw.length).split(/^#print\b/m)[0].trim(),
        tokens=tail.split(/\s+/);
      assert("literal full imported statement "+e.endpoint,header===e.full_example_header&&e.audit_git_blob===r.git_blob&&e.audit_example_ordinal===j);
      assert("full theorem application "+e.endpoint,tokens[0]==="exact"&&[e.endpoint,e.theorem_name].includes(tokens[1])&&same(tokens.slice(2),e.argument_order));
      examples++;
    }
  }
  assert("imported 24 examples and 382 arguments",examples===24&&F.APPLICATION_IMPORTED_AUDIT_INPUTS.flatMap(r=>r.explicit_arguments).reduce((x,y)=>x+y,0)===382);
  const defs=Object.entries(D.definitions);
  assert("ten fresh and one inherited explicit definitions",defs.length===11&&D.fresh_public_definitions===10&&D.inherited_explicit_support_definitions===1&&same(A.full_support_definitions,D.definitions));
  for(const [name,d] of defs){
    const raw=sourceByModule[d.module];
    assert("nonempty exact support definition "+name,d.full_definition.length>0&&raw.slice(d.source_offset,d.source_offset+d.full_definition.length)===d.full_definition&&d.source_git_blob===byModule[d.module].git_blob&&name===d.module+"."+d.name);
  }
  assert("complete fresh definition declarations",fresh.reduce((n,r)=>n+[...sourceByModule[r.module].matchAll(/^def [A-Za-z0-9_']+\b/gm)].length,0)===10);
  const reg=R[input.project];
  assert("single registry fragment",keys(R).length===1&&reg.id===input.project);
  assert("registry exact roots and endpoint maps",same(reg.roots,C.fresh_topological_order)&&same(reg.modules,C.fresh_topological_order)&&same(reg.endpoints,endpointNames)&&eqKeys(reg.endpoint_modules,endpointNames)&&endpoints.every(e=>reg.endpoint_modules[e.endpoint]===e.module));
  assert("target module and audit order",same(F.APPLICATION_MODULES,C.roots)&&same(F.APPLICATION_AUDITS,endpointNames)&&F.APPLICATION_PROJECT===input.project);
  for(const r of F.APPLICATION_SOURCE_INPUTS){
    const s=byModule[r.module];
    assert("target source input "+r.module,s.role==="fresh_target"&&r.path===s.checkpoint_path&&r.canonical_path===s.canonical_path&&r.git_blob===s.git_blob&&r.bytes===s.bytes);
  }
  assert("complete source input roots",same(F.APPLICATION_SOURCE_INPUTS.map(r=>r.module),C.roots));
  const hist=input.historical267_spec;
  assert("historical267 source metadata identity",id(hist.raw).computed_git_blob===hist.git_blob&&hist.git_blob==="ce23dbc0a38552249fb150dc6846a45df19d118b");
  const hs=JSON.parse(hist.raw);
  assert("historically accepted 8 source rows",P.previously_accepted.length===8&&same(P.previously_accepted.map(r=>r.module),old.map(r=>r.module)));
  for(const r of P.previously_accepted){
    const expected=r.module===hs.five_two.module?hs.five_two.key:hs.historical.accepted_module_keys[r.module];
    assert("accepted historical key only "+r.module,/^[0-9a-f]{64}$/.test(expected)&&r.accepted_module_key===expected&&r.git_blob===byModule[r.module].git_blob&&r.current_object_admission===null&&r.current_product_receipt===null);
  }
  assert("five conditional source rows",P.conditional_exact_nine.length===5&&same(P.conditional_exact_nine.map(r=>r.module),conditional.map(r=>r.module))&&P.conditional_exact_nine.every(r=>r.accepted_module_key===null&&r.current_object_admission===null&&r.current_product_receipt===null));
  const cg=P.conditional_gate;
  assert("conditional exact-nine authority remains absent",cg.scope_modules===5&&cg.full_endpoints===5&&cg.explicit_arguments===53&&cg.actual279_required===true&&cg.success_observed_in_this_packet===false&&["accepted_keys","source_commit","base_commit","run_id","artifact","receipt"].every(k=>cg[k]===null));
  for(const [name,x] of [["source",S.native],["API",A.native],["closure",C.native],["dependencies",P.native],["definitions",F.native],["inventory",I.runtime]])assert("unbound runtime "+name,allNull(x));
  const freshPins=fresh.map(r=>r.git_blob),audPins=F.APPLICATION_IMPORTED_AUDIT_INPUTS.map(r=>r.git_blob);
  assert("only corrected Std sources selected",freshPins.includes("d4eae666d9f8719a5a9077cfe6d4769f6e12f769")&&freshPins.includes("c76a1c50ce7429a4db18aac48aa4a74e439d9063")&&!freshPins.includes("00b8a5a9717558a1328628f48ded922fe4ca86e8")&&!freshPins.includes("67cd42b4b5ba947fed7fded149635c7bfdbd8b61"));
  assert("corrected generic audit selected",audPins.includes("e197e44ec02683a17002f60510ad311ee27cd937")&&!audPins.includes("3530253b95a283a9a9f30c7dddd853e8ff273b56"));
  assert("mirror7 provenance gap remains explicit",V.families.find(r=>r.family==="mirror7").author_creation_inverse===null);
  assert("no new runtime or proof claim",V.native_acceptance_claim===false&&V.proof_changes===0&&V.new_research===0&&V.provider_requests===0&&V.ref_mutations===0);
  assert("source inventory manifest excludes only itself",I.files.length===67&&same(I.files.map(r=>r.name).sort(),keys(files).filter(n=>n!=="Inventory.json")));
  for(const r of I.files)assert("publication identity "+r.name,same(id(files[r.name]),{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256})&&r.path===input.directory+"/"+r.name);
  assert("exact fresh scope and count data",same(F.counts,{new_modules:22,full_endpoints:24,explicit_arguments:382,imported_files:22,project_closure:35,prior_accepted:8,conditional_dependencies:5}));
  assert("future mathematical additions excluded",!rows.some(r=>/MirrorSevenSuccessor|Source35ZeroPrefix/.test(r.module))&&!freshPins.includes("6ce1f4f24b532198c08452c62a8664f44a19a1b3"));
  return {schema:"p196-source35-corridor22-author-verification-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks,
    scope:{new_modules:22,full_endpoints:24,explicit_arguments:382,imported_files:22,project_sources:35,project_edges:51,accepted_prerequisites:8,conditional_prerequisites:5},
    inverse:{files:68,copies:57,creations:11,stages:68,positions:68},
    limitations:["Pure JavaScript source/data/inverse validation only.","No Lean elaboration, native build, accepted-proof replay, runtime admission, provider acquisition or ref mutation.","Five exact-nine prerequisites remain conditional; all future execution identities are NULL."]};
}
