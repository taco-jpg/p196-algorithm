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

function verifyOriginal273Continuation(I){
"use strict";
const U=P196RawDataBytes, checks=[];
function need(name,condition){if(!condition)throw Error(name);checks.push({name,pass:true});}
function eq(a,b){return U.equalLosslessValues(a,b);}
function identity(s){return U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));}
function positions(s,x){if(x==="")return[0];const r=[];for(let p=0;(p=s.indexOf(x,p))>=0;p+=x.length)r.push(p);return r;}
function body(s,n){const r=new RegExp("^def "+n+"\\(","m"),m=r.exec(s);if(!m)throw Error("Missing body "+n);const lines=s.slice(m.index).split("\n");let k=1;for(;k<lines.length;k++)if(lines[k]!==""&&!/^\s/.test(lines[k]))break;return lines.slice(0,k).join("\n").trimEnd()+"\n";}
function inversion(row,prefix){
  need(prefix+" original complete identity",eq(identity(row.original_content),row.original_identity));
  need(prefix+" selected complete identity",eq(identity(row.selected_content),row.selected_identity));
  let s=row.original_content;
  for(const st of row.stages){
    need(prefix+" stage"+st.index+" exact original positions",eq(positions(s,st.from),st.from_positions_utf16)&&st.from_positions_utf16.length===st.occurrences);
    if(st.from===""){need(prefix+" creation starts empty",s==="");s=st.to;}
    else s=s.split(st.from).join(st.to);
    need(prefix+" stage"+st.index+" exact selected positions",st.to_positions_utf16.every(p=>s.slice(p,p+st.to.length)===st.to));
  }
  need(prefix+" complete forward",s===row.selected_content);
  for(const st of [...row.stages].reverse()){
    if(st.from===""){need(prefix+" inverse creation is whole",s===st.to);s="";}
    else for(const p of [...st.to_positions_utf16].reverse()){if(s.slice(p,p+st.to.length)!==st.to)throw Error("Inverse span");s=s.slice(0,p)+st.from+s.slice(p+st.to.length);}
  }
  need(prefix+" complete inverse",s===row.original_content);
}
need("all actual operations zero",Object.values(I.operations).every(x=>x===0));
need("future authority NULL",I.future.ready===false&&Object.entries(I.future).filter(([k])=>k!=="ready").every(([,v])=>v===null));
need("Python parse qualification explicit",I.static_parse.executed===false);
need("complete31 file pairs",I.inverse.files.length===31&&new Set(I.inverse.files.map(x=>x.name)).size===31);
for(const row of I.inverse.files)inversion(row,row.name);
for(const row of I.inverse.component_derivations)inversion(row,"component "+row.name);
need("exact complete inverse counts",eq(I.inverse.counts,{file_pairs:31,changed_files:12,file_stages:48,file_positions:52,component_pairs:2,component_stages:14,component_positions:48}));
const F=Object.fromEntries(I.inverse.files.map(x=>[x.name,x.selected_content])), B=Object.fromEntries(I.inverse.files.map(x=>[x.name,x.original_content]));
const M=JSON.parse(F["candidate-inputs.json"]), BM=JSON.parse(B["candidate-inputs.json"]), C=I.constants, S=JSON.parse(F["original273-carrier-spec.json"]), OLD=JSON.parse(F["original267-spec.json"]);
const N=F["original273_authority.py"],A=F["original267_authority.py"],T=F["restore_inputs.py"],G=F["fetch_original273.py"],K=F["collect_evidence.py"],P=F["preflight.py"],W=F["workflow.yml"];
const repair=Function(I.repair.verifier+";return verifyOriginal273LedgerRepair;")()(I.repair.input);
need("exact narrow author60 reproduction",eq(repair,I.repair.expected)&&repair.checks_passed===60);
need("inner267 source is reviewed8761 only",identity(A).computed_git_blob==="8761b7459a2359a030798d0d3154e41edcfea74c"&&A===I.repair.input.selected.content);
need("unchanged original267 authority spec",F["original267-spec.json"]===B["original267-spec.json"]&&identity(F["original267-spec.json"]).computed_git_blob==="ce23dbc0a38552249fb150dc6846a45df19d118b");
need("unchanged original263 reader identity",identity(I.old263_reader.content).computed_git_blob===I.old263_reader.git_blob);

const changedFields=["restorer_source_git_blob","helper_blobs","current_acquisition_carrier","original273_acquisitions","original267_provider_acquisitions"];
need("69 exact manifest fields",Object.keys(M).length===69);
for(const k of Object.keys(BM))if(!changedFields.includes(k))need("unchanged manifest field "+k,eq(M[k],BM[k]));
need("only five explicit manifest deltas",eq(Object.keys(M).filter(k=>!eq(M[k],BM[k]===undefined?null:BM[k])).sort(),changedFields.slice().sort()));
need("inactive base remains NULL",M.base_commit===null);
need("exact current CORE pin",M.restorer_source_git_blob===identity(T).computed_git_blob);
need("exact current carrier spec",eq(M.current_acquisition_carrier,S)&&identity(F["original273-carrier-spec.json"]).computed_git_blob==="bfdf00ad6faa9e1b91588f997f631de448797e18");
const hp=/HELPER_BLOBS = (\{[\s\S]*?\n\})\nINPUTS_BLOB/.exec(T);
need("complete helper table parsed",!!hp);const H=JSON.parse(hp[1]);
need("18 helper pins couple manifest and CORE",Object.keys(H).length===18&&eq(H,M.helper_blobs));
for(const[name,pin]of Object.entries(H))need("complete selected helper "+name,typeof F[name]==="string"&&identity(F[name]).computed_git_blob===pin);
const wp=/^ {10}pins = (\{[\s\S]*?^ {10}\})/m.exec(W);
need("complete workflow source table",!!wp&&eq(JSON.parse(wp[1]),{"restore_inputs.py":identity(T).computed_git_blob,...H}));
need("strict31 selected files account",Object.keys(F).length===Object.keys(H).length+3+10);
need("all ten source and audit bodies unchanged",I.inverse.files.filter(x=>/^sources\/|^audits\//.test(x.name)).length===10&&I.inverse.files.filter(x=>/^sources\/|^audits\//.test(x.name)).every(x=>x.original_content===x.selected_content));
need("five complete endpoint arities53",eq(C.APPLICATION_AUDITS.map(e=>C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e]),[13,10,12,9,9])&&C.APPLICATION_AUDITS.reduce((n,e)=>n+C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e],0)===53);
for(const row of C.APPLICATION_SOURCE_INPUTS){
  const name=row.path.slice(C.APPLICATION_PACKET.length+1),s=F[name];
  need("exact source pin "+row.module,identity(s).computed_git_blob===row.git_blob&&identity(s).bytes===row.bytes);
  for(const e of C.APPLICATION_ENDPOINTS[row.module])need("complete public type "+e,s.split(C.APPLICATION_PUBLIC_TYPES[e]+" := by").length===2);
}
for(const row of C.APPLICATION_IMPORTED_AUDIT_INPUTS){
  const s=F[row.path.slice(C.APPLICATION_PACKET.length+1)];
  need("exact imported audit "+row.module,identity(s).computed_git_blob===row.git_blob&&identity(s).bytes===row.bytes);
  for(let j=0;j<row.endpoints.length;j++){const e=row.endpoints[j];need("complete example boundary "+e,s.split(row.full_example_headers[j]+row.proof_delimiters[j]).length===2&&row.full_example_headers[j]===C.APPLICATION_PUBLIC_TYPES[e].replace(/^theorem\s+[A-Za-z0-9_]+/,"example"));}
}
need("10 retained70 and15 final105 scope",C.APPLICATION_ACCEPTED_MODULES.length===10&&C.APPLICATION_RETAINED_PRODUCT_PATHS.length===70&&C.APPLICATION_FRESH_PRODUCT_PATHS.length===35&&M.expected_final_products===105);
need("two retained257 scopes stay present",C.NATIVE2_RETAINED_MODULES.every(x=>C.APPLICATION_ACCEPTED_MODULES.includes(x)));
need("FiveTwoG genuine key remains existing",M.required_five_two_key_already_in_genuine_ledger===C.FIVE_TWO_KEY&&A.includes('parent["ledger"].get(n.FIVE_TWO) == key')&&A.includes('foundation["ledger"].get(n.FIVE_TWO) == key'));
need("raw11217 ledger identity unchanged",eq(S.custody.current_baseline_ledger,C.ORIGINAL267_LEDGER)&&eq(M.genuine_current267_baseline_ledger,C.ORIGINAL267_LEDGER)&&C.ORIGINAL267_LEDGER.bytes===11217);
need("new273 endpoint only",S.parent.artifact.id===17925770736&&S.parent.artifact.bytes===2323165684&&S.parent.artifact.sha256==="8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d"&&S.parent.artifact.archive_download_url.endsWith("/17925770736/zip"));
need("same retained267 authority parent",eq(S.retained267.parent,OLD.parent)&&S.retained267.historical_authority_spec_git_blob===identity(F["original267-spec.json"]).computed_git_blob);
need("exact retained267 record",eq(S.retained267.exact_record,{bytes:2319119255,computed_git_blob:"6c2e4c75849b74c38a080afc752817aaf770bf1d",sha256:"b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad"}));
need("123 names and118 absent paths",S.parent.expected_payloads===122&&S.parent.expected_total_files===123&&S.parent.expected_missing.length===118&&new Set(S.parent.expected_missing).size===118);
need("failed273 no fresh proofs",S.historical_failed_fresh_scope.new_builds===0&&S.historical_failed_fresh_scope.first_replays===0&&S.historical_failed_fresh_scope.full_audits===0&&S.historical_failed_fresh_scope.reusable_fresh_products.length===0);
need("33 exact original source and manifest pins",Object.keys(S.historical_fixed_file_records).length===33&&Object.entries(S.historical_fixed_file_records).every(([n,p])=>p.bytes>=0&&/^[0-9a-f]{40}$/.test(p.computed_git_blob)&&/^[0-9a-f]{64}$/.test(p.sha256)));
need("original273 bound/NULL templates differ only base",eq({...S.historical_bound_manifest,base_commit:null},S.historical_null_manifest)&&S.historical_bound_manifest.base_commit===S.parent.base_commit);
const provider=JSON.parse(F["original273-provider.json"]),summary=JSON.parse(F["original273-collector-summary.json"]),failure=JSON.parse(F["original273-failure.json"]);
for(const[name,key]of [["original273-provider.json","provider_metadata_git_blob"],["original273-collector-summary.json","collector_summary_git_blob"],["original273-failure.json","failure_receipt_git_blob"]])need("saved exact outer record "+name,identity(F[name]).computed_git_blob===S.parent[key]);
need("actual saved provider identity",provider.id===S.parent.artifact.id&&provider.size_in_bytes===S.parent.artifact.bytes&&provider.digest==="sha256:"+S.parent.artifact.sha256&&provider.workflow_run.head_sha===S.parent.source_commit);
need("actual complete collector observation",eq(summary,S.historical_observations.collector)&&eq(summary.binding,S.parent.binding)&&summary.copied_files===122&&summary.custody_errors.length===0&&summary.original267_complete_zip_retained===true);
need("actual pre-native boundary",failure.failed_stage===8&&failure.new_builds===0&&failure.new_first_replays===0&&failure.new_full_audits===0&&failure.new_acceptance===null&&failure.failed_line===743);
need("actual original267 spent once preserved",failure.original267_acquisitions===1&&failure.original273_artifact_acquisitions===0&&failure.job_log_intakes===1);

for(const name of ["regular_bytes","require_application_target_pins","current_manifest","validate_packet_sources","validate_checkout_sources","write_receipt","protect_sources","compare_protected","installed_file_fingerprint","module_key","fingerprint_modules","measured_compiler","compiler_observation_record","check_compiler_before_acquisition","install_exact","prepare_restore_admit","validate_intake","validate_current_canonical","validate_full_imported"])
 need("unchanged CORE function "+name,body(T,name)===body(B["restore_inputs.py"],name));
for(const name of ["load_pinned","remaining","output_path","copy_small","preserve_compiler_observations","preserve_view","preserve_selected","preserve_current","export_current_raw"])
 need("unchanged collector function "+name,body(K,name)===body(B["collect_evidence.py"],name));
need("unchanged audit runner",F["run_imported_audits.py"]===B["run_imported_audits.py"]);
need("unchanged final checker",F["check.py"]===B["check.py"]);
need("unchanged target constants",F["target_constants.py"]===B["target_constants.py"]);
need("unchanged strict primitives",F["exact_nine_inputs.py"]===B["exact_nine_inputs.py"]);
need("exact old and new specs loaded separately",N.includes('INNER_AUTHORITY_BLOB = "8761b7459a2359a030798d0d3154e41edcfea74c"')&&N.includes('CARRIER273_BLOB = "bfdf00ad6faa9e1b91588f997f631de448797e18"')&&N.includes('SPEC, SPEC_RAW = p267.SPEC, p267.SPEC_RAW'));
need("whole original273 exact owned path",N.includes('archive.absolute() == paths["zip_name"]')&&N.includes('all(path.parent == tmp for path in paths.values())')&&N.includes('not set(paths.values()) & set(p267.runtime_paths().values())'));
need("all123 ZIP paths guarded by historical reader",N.includes('members = a.zip_members(z, 123, remaining)')&&N.includes('set(members) == set(binding["files"]) | {"artifact-bindings.json"}'));
need("every outer raw record checked",N.includes('a.read_small_member(z, members, name, binding["files"][name], remaining)')&&N.includes('members[name].file_size == pin["bytes"]')&&N.includes('for name in sorted(small):'));
need("fixed33 original source and both original manifests",N.includes('CARRIER273["historical_fixed_file_records"].items()')&&N.includes('manifest == CARRIER273["historical_bound_manifest"]')&&N.includes('manifest == CARRIER273["historical_null_manifest"]'));
need("archived observations pinned before parsing",N.indexOf('c.check_record(download_raw')<N.indexOf('download = parse_json(download_raw')&&N.indexOf('c.check_record(selection_raw')<N.indexOf('selection = parse_json(selection_raw'));
need("all failure semantics remain diagnostic",N.includes('preparation["status"] == "FAILED_CLOSED_NO_NATIVE_ACCEPTANCE"')&&N.includes('preparation["failed_at"] == "STARTED"')&&N.includes('preparation["acceptance_claimed"] is False'));
need("32MiB and256MiB outer bounds retained",N.includes('CARRIER273["limits"]["individual_small_member_bytes"]')&&N.includes('CARRIER273["limits"]["outer_small_members_total_bytes"]'));
need("complete nested267 raw bytes bound both phases",N.includes('nested = a.extract_nested(z, members[nested_name]')&&N.includes('nested = p267.archive_identity(old_paths["zip_name"], remaining)')&&N.includes('"The actual nested267 member differs from its retained ZIP"'));
need("raw view exact122 membership",N.includes('actual == set(data) and len(data) == 122')&&N.includes('not path.is_symlink()'));
need("unchanged inner267 complete authentication called",N.includes('authority = p267.authenticate_inputs(root, remaining)')&&N.includes('p267.require_live_authority(authority)'));
need("actual273 retained selection compared with live complete authority",N.includes('old_selection["five_two_raw_records"] == authority["five_two_records"]')&&N.includes('old_selection["foundation_binding_derived_records"] == authority["foundation_resolved_records"]')&&N.includes('for name in ("outer267", "outer263", "outer257", "retained255")'));
need("two real live tokens before installation",N.includes('authority["_live273"] = _LIVE273')&&N.includes('authority.get("_live273") is _LIVE273')&&body(T,"install_exact").includes('a.require_live_authority(authority)'));
need("no receipt replaces live restoration authority",body(T,"prepare_restore_admit").indexOf('a.authenticate_inputs(root, remaining)')<body(T,"prepare_restore_admit").indexOf('install_exact(root, name, raw, authority)'));
need("after uses fresh full authentication",body(T,"finish_after_and_check").includes('authority = a.authenticate_inputs(root, remaining)'));
need("same selected70 exact records and genuine ledger",body(T,"install_exact")===body(B["restore_inputs.py"],"install_exact")&&body(T,"validate_intake")===body(B["restore_inputs.py"],"validate_intake"));
need("both genuine memberships and same Foundation kept by exact8761",A.includes('n.FIVE_TWO_KEY')&&A.includes('"Same Foundation product"')&&I.repair.expected.genuine_ledger_membership_preserved===true);
need("new downloader uses only outer273 authority",G.includes('_path = _PACKET / "original273_authority.py"')&&G.includes('CARRIER = a.CARRIER273')&&G.includes('parent = a.require_current_carrier()'));
need("old267 download receipt never created",G.includes('receipt_path, selection_path = paths["download_receipt"], retained["selection_receipt"]')&&!N.includes('write_receipt('));
need("counter increment before only endpoint",G.indexOf('receipt["original273_acquisitions"] = 1')<G.indexOf('response = _archive_response(token)')&&G.includes('"original267_provider_acquisitions": 0'));
need("preacquisition compiler function exact",body(G,"require_preacquisition_compiler")===body(I.inverse.component_derivations[0].original_content,"require_preacquisition_compiler"));
need("original provider record is historical, current no metadata endpoint",G.includes('"fresh_provider_metadata_request_count": 0')&&G.includes('return {"provider": c.record(provider_raw)'));
need("same no-auth object-storage redirect",body(G,"_archive_response")===body(I.inverse.component_derivations[0].original_content,"_archive_response").replaceAll("267","273"));
need("owned exclusive partial and immutable archive hash",G.includes('os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW')&&G.includes('sha.hexdigest() == parent["artifact"]["sha256"]')&&G.includes('partial.replace(archive)'));
need("same300 intake budget",G.includes('time.monotonic() - started <= 300')&&G.includes('remaining()'));
need("collector keeps whole273 once",body(K,"preserve_archive").includes('output_path("original/original273.zip")')&&!body(K,"preserve_archive").includes('"original/original267.zip"'));
need("collector creates no loose duplicate267",K.includes('"loose_duplicate_original267_zip_preserved": False')&&K.includes('"retained_original267_member_in_outer": "original/original267.zip"'));
need("fallback same-inode custody before full hash",body(K,"preserve_archive").indexOf('target = link_before_hash(archive, name)')<body(K,"preserve_archive").indexOf('identity = a.current_archive_identity(target, remaining)'));
need("partial diagnostics never accepted",K.includes('"UNVERIFIED_RAW_DIAGNOSTIC_NOT_ACCEPTANCE_AUTHORITY"')&&K.includes('"measured_sha256": None')&&K.includes('"native_acceptance_claimed_by_collector": False'));
need("whole raw current evidence unchanged visibility limits",body(K,"export_current_raw")===body(B["collect_evidence.py"],"export_current_raw")&&K.includes('8 * 1024 * 1024, 16 * 1024 * 1024, 49152'));
need("no semantic raw JSON rewrite",K.includes('"raw_json_reserialized": False'));

function step(src,label){const mark="      - name: "+label+"\n",i=src.indexOf(mark);if(i<0)throw Error("Step "+label);const j=src.indexOf("\n      - ",i+mark.length);return src.slice(i,j<0?src.length:j);}
for(const label of ["Require the exact eight-path activation and five full public statements","Install the pinned Lean toolchain manager","Record the exact compiler version and both raw streams before any parent intake","Run unchanged canonical verification for five builds and five FIRST replays","Check all five full imported statements without writing product objects","Freshly reauthenticate original inputs and preserve70 old and105 final products","Upload complete original custody and exact-nine evidence"])
 need("unchanged hosted step "+label,step(W,label)===step(B["workflow.yml"],label));
need("hosted AST precedes import and any acquisition",W.indexOf('ast.parse(raw.decode("utf-8"), filename=name)')<W.indexOf('native5_workflow_source_gate')&&W.indexOf('native5_workflow_source_gate')<W.indexOf('Acquire original273 once'));
need("compiler and activation precede only273 intake",W.indexOf('Require the exact eight-path activation')<W.indexOf('Acquire original273 once')&&W.indexOf('Record the exact compiler version')<W.indexOf('Acquire original273 once'));
need("only current273 executable provider command",W.includes('/fetch_original273.py\n')&&!W.includes('/fetch_original267.py\n'));
need("no scope/resource changes",eq(M.resource_limits,BM.resource_limits)&&W.includes('timeout 1800 python3 -B tools/verify.py --changed "$BASE_COMMIT"')&&W.includes('timeout 900 python3 -B')&&W.includes('ulimit -v 8388608'));
need("unchanged branch and scoped workflow trigger",W.includes('branches: [research/serotine90-zero-gap-predecessor-20261224]')&&W.includes('paths:\n      - .github/workflows/serotine90-exact-nine-five-source-native.yml'));
need("one current concurrency group and no cancellation",W.includes('group: p196-serotine90-exact-nine-original273-five-two-exact')&&W.includes('cancel-in-progress: false'));
need("preflight still exact eight activation paths",P.includes('assert len(exact_paths) == 8')&&P.includes('assert changed == exact_paths')&&P.includes('old_manifest == comparison and old_manifest["base_commit"] is None'));
need("unchanged existing sources and owner base bytes",P.includes('git("rev-parse", base + ":" + path) == pin["git_blob"]')&&P.includes('for module in entry["modules"]'));
need("all current and historical Python files parsed before intake",P.includes('for name, blob in helpers.items():')&&P.includes('for path, blob in manifest["historical_helper_blobs"].items():')&&P.includes('ast.parse(core_raw.decode("utf-8")'));
need("no provider call in preflight",!P.includes("urlopen")&&!P.includes("urllib")&&!P.includes("requests."));
need("CORE exposes physical carrier consistently",T.includes('CARRIER = a.CARRIER273')&&T.includes('a.CARRIER273_RAW == g.a.CARRIER273_RAW')&&body(T,"runtime_paths").includes('a.current_carrier_paths()'));
need("same selection schema in bridge and CORE",N.includes('"p196-exact-nine-original273-retained267-raw-selection-v1"')&&T.includes('"p196-exact-nine-original273-retained267-raw-selection-v1"'));
need("same complete selection status in all three", [N,T,G].every(s=>s.includes("COMPLETE273_AND_RETAINED267_263_257_255_251_239_VIEWS_AUTHENTICATED")));
need("same download schema in all consumers",[T,G,K].every(s=>s.includes("p196-exact-nine-original273-download-v1")));
need("current acquisition counters explicit everywhere",[N,T,G,K,P,W].every(s=>s.includes("original273_acquisitions")&&s.includes("original267_provider_acquisitions")));
need("same current product/ledger receipt schemas",T.includes('INTAKE_SCHEMA = "p196-exact-nine-70-original-products-intake-v1"')&&T.includes('AFTER_SCHEMA = "p196-exact-nine-final105-preservation-v1"')&&T.includes('ACCEPTANCE_SCHEMA = "p196-exact-nine-five-first-five-full-acceptance-v1"'));
need("complete original type records retained after native",body(T,"finish_after_and_check").includes('"complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES)')&&body(T,"finish_after_and_check").includes('"public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES)'));
const expectedPaths=I.baseline_closure.current_checkout_paths.filter(x=>x.path!==C.APPLICATION_PACKET+"/fetch_original267.py").map(x=>x.path);
expectedPaths.push(...["original273_authority.py","fetch_original273.py","original273-carrier-spec.json","original273-provider.json","original273-collector-summary.json","original273-failure.json"].map(x=>C.APPLICATION_PACKET+"/"+x));
need("complete126 current source paths",I.closure.current_checkout_paths.length===126&&eq(I.closure.current_checkout_paths.map(x=>x.path).sort(),expectedPaths.sort()));
need("110 required and16 optional instructions",I.closure.current_checkout_paths.filter(x=>x.required).length===110&&I.closure.current_checkout_paths.filter(x=>!x.required).length===16);
need("unchanged eight sparse patterns",eq(I.closure.patterns,I.baseline_closure.patterns)&&I.closure.patterns.length===8&&I.closure.patterns.every(p=>W.includes("            "+p+"\n")));
for(const row of I.closure.current_checkout_paths){
 const covered=I.closure.patterns.some(p=>p==="**/AGENTS.md"?row.path.endsWith("/AGENTS.md")||row.path==="AGENTS.md":p.endsWith("/")?row.path.startsWith(p.slice(1)):row.path===p.slice(1));
 need("sparse path "+row.path,covered);
}
for(const name of Object.keys(H))need("current helper has exact read-closure entry "+name,I.closure.current_checkout_paths.some(x=>x.path===C.APPLICATION_PACKET+"/"+name&&x.required));
need("current273 and old267 path namespaces disjoint",Object.values(S.runtime).every(x=>!Object.values(OLD.runtime).includes(x))&&new Set(Object.values(S.runtime)).size===4);
need("runtime paths exact owned basenames",Object.values(S.runtime).every(x=>x.startsWith(C.APPLICATION_RUNTIME+"-original273")&&!x.includes("/")&&!x.includes("..")));
need("complete archived original273 and failed-product qualification",I.closure.archived_current273.file_count===123&&I.closure.archived_current273.loose_duplicate267_in_output===false&&I.closure.current_acquisition.original267_provider_requests===0);
need("no native acceptance or provider claim in author",Object.values(I.operations).every(x=>x===0)&&I.static_parse.executed===false&&I.future.receipt===null);
return {schema:"p196-exact-nine-original273-complete-host-author-checks-v1",status:"PASS_SOURCE_ONLY",checks_passed:checks.length,checks_failed:0,checks,narrow_author_reproduced:60,complete_file_pairs:31,file_stages:48,file_positions:52,component_stages:14,component_positions:48,current_required_paths:110,optional_instructions:16,sparse_patterns:8,source_scope:[5,5,5,53,70,105],Python_AST_executed:false,original_provider_requests:0,archive_acquisitions:0,native:null};
}
