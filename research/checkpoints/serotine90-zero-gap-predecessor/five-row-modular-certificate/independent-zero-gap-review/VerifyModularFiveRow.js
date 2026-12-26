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



function modularPeerMask(text) {
  const out=[];let cursor=0,i=0;
  function blank(end){out.push(text.slice(cursor,i),text.slice(i,end).replace(/[^\r\n]/g," "));cursor=end;i=end;}
  while(i<text.length) {
    if(text.startsWith("--",i)){const n=text.indexOf("\n",i+2);blank(n<0?text.length:n);continue;}
    if(text.startsWith("/-",i)){let j=i+2,depth=1;while(j<text.length&&depth){if(text.startsWith("/-",j)){depth++;j+=2;}else if(text.startsWith("-/",j)){depth--;j+=2;}else j++;}if(depth)throw Error("unterminated Lean comment");blank(j);continue;}
    if(text[i]==='"'){let j=i+1,done=false;while(j<text.length){if(text[j]==="\\"){j+=2;continue;}if(text[j]==='"'){j++;done=true;break;}j++;}if(!done)throw Error("unterminated Lean string");blank(j);continue;}
    i++;
  }
  out.push(text.slice(cursor));return out.join("");
}
function modularPeerDeclarations(source) {
  const mask=modularPeerMask(source);
  const commands=[...mask.matchAll(/^(?:(private)[ \t]+)?(inductive|structure|def|abbrev|theorem|instance|import|namespace|open|set_option|end|#check|#print)\b[ \t]*([A-Za-z_][A-Za-z0-9_']*)?/gm)];
  const declarations=[],kinds=new Set(["inductive","structure","def","abbrev","theorem","instance"]);
  for(let i=0;i<commands.length;i++){
    const m=commands[i];if(!kinds.has(m[2]))continue;
    const end=i+1<commands.length?commands[i+1].index:source.length;
    declarations.push({name:m[3],kind:m[2],private:!!m[1],offset:m.index,end,body:source.slice(m.index,end).trimEnd(),code:mask.slice(m.index,end).trimEnd()});
  }
  return {mask,declarations};
}
function modularPeerExplicitArgs(header,name) {
  let i=header.indexOf(name)+name.length;const args=[];
  while(i<header.length) {
    while(i<header.length&&/\s/.test(header[i]))i++;
    if(header[i]!=="(")break;
    let depth=1,j=i+1;while(j<header.length&&depth){if(header[j]==="(")depth++;else if(header[j]===")")depth--;j++;}
    if(depth)throw Error("public binder unbalanced");
    const group=header.slice(i+1,j-1),colon=group.indexOf(":");if(colon<0)throw Error("public binder type missing");
    args.push(...group.slice(0,colon).trim().split(/\s+/));i=j;
  }
  if(header.slice(i).trimStart()[0]!==":")throw Error("unexpected implicit or residual public binder");
  return args;
}


function reviewModularFiveRowPeer(fixtures) {
  const U=P196RawDataBytes,checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const ck=(name,condition,evidence=null)=>{if(!condition)throw Error("FAIL "+name);checks.push({name,status:"PASS",evidence});};
  const identity=text=>U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes));
  const get=pin=>{if(typeof fixtures[pin]!=="string")throw Error("missing fixture "+pin);return fixtures[pin];};
  const pinned=pin=>{const text=get(pin);ck("fixture."+pin,identity(text).computed_git_blob===pin);return text;};
  const index=JSON.parse(pinned("973195f2dc0a37679622f55e155427b99d8ad47c"));
  function assemble(pin,kind) {
    const manifest=JSON.parse(pinned(pin));let cursor=0;const texts=[];
    ck(kind+".UTF16_offset_semantics",manifest.schema==="p196-utf8-literal-parts-v1"&&manifest.offset_unit==="UTF16_CODE_UNITS");
    for(let i=0;i<manifest.parts.length;i++){
      const p=manifest.parts[i],text=get(p.git_blob),id=identity(text);
      ck(kind+".part."+i,p.part===i&&p.offset===cursor&&p.end-p.offset===text.length&&p.bytes===id.bytes&&p.git_blob===p.computed_git_blob&&id.computed_git_blob===p.git_blob&&id.sha256===p.sha256);
      texts.push(text);cursor=p.end;
    }
    const text=texts.join(""),id=identity(text);
    ck(kind+".complete_raw_identity",same(id,{bytes:manifest.whole.bytes,computed_git_blob:manifest.whole.git_blob,sha256:manifest.whole.sha256}));
    return {text,manifest,id};
  }
  const bundleRaw=assemble(index.module_bundle_parts,"bundle"),inputRaw=assemble(index.complete_inverse_input_parts,"inverse");
  const input=JSON.parse(inputRaw.text),bundle=JSON.parse(bundleRaw.text),modules=bundle.modules;
  ck("parts.four_plus_six",bundleRaw.manifest.parts.length===4&&inputRaw.manifest.parts.length===6);
  ck("parts.separate_complete_bundle_matches_inverse_copy",same(bundle,input.module_bundle));
  const original=input.original.full_source,oldId=identity(original);
  ck("original.complete_0d5_identity",same(oldId,input.original.identity)&&oldId.computed_git_blob===index.original_source);
  const generator=pinned(index.generator),api=JSON.parse(pinned(index.public_api)),types=JSON.parse(pinned(index.full_types));
  const audit=pinned(index.imported_audit),contract=JSON.parse(pinned(index.contract)),inventory=JSON.parse(pinned(index.source_inventory));
  const correspondence=JSON.parse(pinned(index.complete_declaration_correspondence));
  ck("generator.literal_source_copy",generator===input.generator.full_source);
  ck("source_scope.fifty_modules",modules.length===50&&inventory.sources.length===50&&index.source_module_count===50);
  const originalParsed=modularPeerDeclarations(original),oldDecls=originalParsed.declarations,oldByName=new Map(oldDecls.map(d=>[d.name,d]));
  ck("declarations.unique_original",oldByName.size===oldDecls.length&&oldDecls.length===6959);
  ck("declarations.original_partition",oldDecls.filter(d=>d.kind==="theorem").length===3988&&oldDecls.filter(d=>d.kind==="theorem"&&d.private).length===3983&&oldDecls.filter(d=>d.kind==="theorem"&&!d.private).length===5);
  const byModule=new Map(),assigned=new Map(),perModule=[],external="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry";
  const namespace="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates";
  const expectedOptions=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 64000000"];
  let kernelCount=0,visibility=0,publicToPrivate=0;const allProofNames=[];
  for(const m of modules) {
    const parsed=modularPeerDeclarations(m.source),decls=parsed.declarations,id=identity(m.source);
    ck("module.identity."+m.module,same(id,m.identity));
    const art=index.artifacts.find(a=>a.module===m.module);
    ck("module.publication."+m.module,!!art&&art.git_blob===id.computed_git_blob&&art.bytes===id.bytes&&art.sha256===id.sha256&&art.canonical_destination===m.path&&m.path==="lean/"+m.module.replaceAll(".","/")+".lean");
    const imports=[...parsed.mask.matchAll(/^import ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
    ck("module.imports_and_context."+m.module,same(imports,m.imports)&&imports.every(x=>x===external||byModule.has(x))&&same([...parsed.mask.matchAll(/^namespace ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),[namespace])&&same([...parsed.mask.matchAll(/^end ([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]),[namespace])&&same(m.source.split("\n").filter(x=>x.startsWith("set_option ")),expectedOptions));
    ck("module.no_added_trust_or_tactic_escape."+m.module,!/\b(?:axiom|constant|sorry|admit|native_decide|unsafe|run_tac|elab|macro|syntax|implemented_by)\b/.test(parsed.mask));
    let allLiteral=true,allKinds=true,localOrder=true,lastOld=-1;
    for(const d of decls) {
      const old=oldByName.get(d.name);
      if(!old||assigned.has(d.name))throw Error("missing/duplicate declaration "+d.name);
      const expected=old.private&&!d.private?old.body.slice(8):old.body;
      if(d.body!==expected)allLiteral=false;
      if(d.kind!==old.kind)allKinds=false;
      if(old.offset<lastOld)localOrder=false;lastOld=old.offset;
      if(old.private!==d.private){visibility++;if(!old.private)publicToPrivate++;}
      assigned.set(d.name,{...d,module:m.module,path:m.path,git_blob:id.computed_git_blob});
    }
    ck("module.all_declaration_bodies_literal."+m.module,allLiteral&&allKinds&&localOrder,{declarations:decls.length});
    const kc=(parsed.mask.match(/\bdecide\s+\+kernel\b/g)||[]).length;kernelCount+=kc;
    const closure=new Set(imports);for(const n of imports)for(const p of byModule.get(n)?.closure||[])closure.add(p);
    const row={m,parsed,decls,imports,closure,id,kernel_sites:kc};byModule.set(m.module,row);
    perModule.push({module:m.module,path:m.path,git_blob:id.computed_git_blob,bytes:id.bytes,role:m.role,declarations:decls.length,theorems:decls.filter(d=>d.kind==="theorem").length,private_theorems:decls.filter(d=>d.kind==="theorem"&&d.private).length,kernel_sites:kc,imports});
    allProofNames.push(...m.proof_names);
  }


  ck("declarations.selected_exact_bijection",assigned.size===6959&&oldDecls.every(d=>assigned.has(d.name)));
  ck("visibility.exact_ordinary_removals",visibility===2996&&publicToPrivate===0);
  ck("kernel.all_original_sites",kernelCount===11826&&(originalParsed.mask.match(/\bdecide\s+\+kernel\b/g)||[]).length===11826);
  const changed=oldDecls.filter(d=>assigned.get(d.name).private!==d.private),promotedDefs=changed.filter(d=>d.kind==="def"),promotedThms=changed.filter(d=>d.kind==="theorem");
  ck("visibility.partition_2947_plus_1_plus_48",promotedDefs.length===2947&&promotedThms.length===49&&promotedThms.some(d=>d.name==="cellCheck_from_columns"));
  const mapping=oldDecls.map(d=>{const n=assigned.get(d.name);return {name:d.name,kind:d.kind,private:d.private,offset:d.offset,selected:{module:n.module,path:n.path,private:n.private,kind:n.kind,source_offset:n.offset,git_blob:n.git_blob},visibility_changed:d.private!==n.private};});
  ck("correspondence.all_6959_complete_rows",same(mapping,correspondence.declarations));
  ck("correspondence.exact_counts",correspondence.counts.all_original_declarations===6959&&correspondence.counts.all_selected_declarations===6959&&correspondence.counts.original_theorems===3988&&correspondence.counts.visibility_changes===2996);
  const references=[];let totalReferences=0;
  for(const row of byModule.values()) {
    let local=0,cross=0;const edges=new Set();
    for(const d of row.decls) {
      const tokens=[...new Set(d.code.match(/[A-Za-z_][A-Za-z0-9_']*/g)||[])];
      for(const name of tokens) {
        if(name===d.name||!assigned.has(name))continue;
        const target=assigned.get(name);totalReferences++;
        if(target.module===row.m.module){if(target.offset>=d.offset)throw Error("forward local declaration "+d.name+" -> "+name);local++;}
        else {if(!row.closure.has(target.module)||target.private)throw Error("inaccessible imported declaration "+d.name+" -> "+name);cross++;edges.add(target.module);}
      }
    }
    ck("references.complete_accessible."+row.m.module,true,{local,cross,imported_definition_owners:[...edges].sort()});
    references.push({module:row.m.module,local,cross,imported_definition_owners:[...edges].sort()});
  }
  ck("graph.only_original_geometry_external",[...new Set(modules.flatMap(m=>m.imports).filter(n=>!byModule.has(n)))].join("")===external&&modules[0].imports.length===1);
  ck("graph.all_fifty_reachable_from_facade",byModule.get(namespace).closure.size===50&&modules.every(m=>m.module===namespace||byModule.get(namespace).closure.has(m.module)));
  const leaves=modules.filter(m=>m.role==="independent_certificate_subtree"),aggregators=modules.filter(m=>m.role==="thin_certificate_aggregation"),proofUnits=[...leaves,...aggregators];
  ck("graph.forty_independent_leaves_eight_aggregators",leaves.length===40&&aggregators.length===8&&leaves.every(m=>same(m.imports,[modules[0].module])));
  ck("proofs.3982_once",allProofNames.length===3982&&new Set(allProofNames).size===3982);
  ck("proofs.per_unit_bounds",proofUnits.every(m=>byModule.get(m.module).decls.length===m.proof_names.length&&m.proof_names.length<=128&&byModule.get(m.module).kernel_sites===m.kernel_sites&&m.kernel_sites<=384)&&Math.max(...proofUnits.map(m=>m.proof_names.length))===127&&Math.max(...proofUnits.map(m=>m.kernel_sites))===380);
  ck("data.private_cellCheckAt_boundary",assigned.get("cellCheckAt").private===true&&assigned.get("cellCheckAt").module===modules[0].module&&!assigned.get("cellCheck_from_columns").private&&modules.slice(1).every(m=>!modularPeerMask(m.source).includes("cellCheckAt")));
  const datarow=byModule.get(modules[0].module);
  ck("data.engine_and_tree_declarations",datarow.decls.length===2975&&datarow.decls.filter(d=>d.kind==="def"&&/^def\s+[A-Za-z_][A-Za-z0-9_']*\s*:\s*StateTree\s*:=/.test(d.body)).length===2958);
  const expectedPublic=["allStates_of_contains","checked_transfer","allStates_node_intro","five_row_residual_finite_certificate","initial_cut_membership"];
  ck("api.original_public_set",same(oldDecls.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),expectedPublic));
  ck("api.five_full_contracts",api.full_endpoint_count===5&&api.full_argument_count===29&&api.full_types.length===5&&types.public_contracts.length===5);
  ck("api.type_records_identical",same(api.full_types,types.public_contracts));
  const publicRows=[];
  for(let n=0;n<expectedPublic.length;n++){
    const name=expectedPublic[n],old=oldByName.get(name),now=assigned.get(name),end=old.body.indexOf(":="),header=old.body.slice(0,end),entry=api.full_types[n],args=modularPeerExplicitArgs(header,name);
    ck("api.full_literal_header."+name,entry.name===name&&entry.full_header===header&&entry.qualified_name===namespace+"."+name&&entry.defined_in===now.module&&same(entry.explicit_arguments,args)&&entry.explicit_argument_count===args.length&&now.body===old.body);
    const example=header.replace("theorem "+name,"example")+" := by\n  exact "+namespace+"."+name+(args.length?" "+args.join(" "):"")+"\n\n";
    ck("audit.complete_example."+name,audit.split(example).length===2);
    publicRows.push({name,qualified_name:entry.qualified_name,defined_in:entry.defined_in,arguments:args,count:args.length,header_git_blob:identity(header).computed_git_blob,
     exact_source_delimiter:":= by",exact_audit_delimiter:" := by",source_header_with_space_delimiter_matches:modules.reduce((s,m)=>s+(m.source.split(header+" := by").length-1),0),
     source_header_without_added_space_matches:modules.reduce((s,m)=>s+(m.source.split(header+":= by").length-1),0)});
  }
  ck("audit.exact_five_29",[...audit.matchAll(/^example\b/gm)].length===5&&publicRows.reduce((s,x)=>s+x.count,0)===29);
  ck("audit.original_root_import",audit.split("\n").filter(x=>x.startsWith("import ")).join("")==="import "+namespace&&!/\b(?:sorry|admit|axiom)\b/.test(modularPeerMask(audit)));
  ck("api.complete_twelve_finite_conjuncts",(api.full_types[3].full_header.match(/∧/g)||[]).length===11&&modules.at(-1).source.includes("#print axioms five_row_residual_finite_certificate"));
  ck("api.source_audit_delimiter_difference_explicit",publicRows.every(p=>p.source_header_with_space_delimiter_matches===0&&p.source_header_without_added_space_matches===1));
  ck("inventory.exact_topological_order",same(inventory.topological_modules,modules.map(m=>m.module)));
  ck("inventory.all_sources",inventory.sources.every((r,i)=>r.module===modules[i].module&&r.git_blob===modules[i].identity.computed_git_blob&&r.bytes===modules[i].identity.bytes&&r.sha256===modules[i].identity.sha256&&r.canonical_destination===modules[i].path&&same(r.imports,modules[i].imports)));


  const target=byModule.get("P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificateParts.TailTwoPart02");
  ck("first_failed_theorem.unchanged_literal_in_context",target.id.computed_git_blob==="d566a5fe7f56cb63a43ed54eabb77aaf3d71cd51"&&target.m.proof_names.indexOf("tail_2_afterTail1_rootLRLLRLLRL_ok")===32&&target.m.proof_names.length===115&&target.kernel_sites===313);
  let rawRebuilt="",cursor=0;
  const data=modules[0],dataBody=data.source.slice(0,-data.creation.appended.length),patches=data.creation.prefix_replacements;
  const pieces=[];let selectedCursor=0;
  for(let i=0;i<patches.length;i++){const p=patches[i],at=p.original_offset-8*i;if(p.from!=="private "||p.to!==""||!original.startsWith(p.from,p.original_offset))throw Error("data reversal");pieces.push(dataBody.slice(selectedCursor,at),"private ");selectedCursor=at;}
  pieces.push(dataBody.slice(selectedCursor));rawRebuilt=pieces.join("");cursor=bundle.original_proof_interval[0];
  ck("inverse.data_literal",rawRebuilt===original.slice(0,cursor));
  const restored=[];
  for(const m of proofUnits){
    const text=m.source.slice(m.creation.prefix.length,-m.creation.suffix.length);let at=0;
    for(const f of m.creation.fragments){const len=f.original_end-f.original_start-(f.exported?8:0),fragment=(f.exported?"private ":"")+text.slice(at,at+len);if(fragment!==original.slice(f.original_start,f.original_end))throw Error("proof literal inverse");restored.push({start:f.original_start,end:f.original_end,text:fragment});at+=len;}
    ck("inverse.complete_proof_unit."+m.module,at===text.length);
  }
  restored.sort((a,b)=>a.start-b.start);
  for(const x of restored){if(x.start!==cursor)throw Error("proof coverage inverse");rawRebuilt+=x.text;cursor=x.end;}
  ck("inverse.complete_proof_range",cursor===bundle.original_proof_interval[1]);
  const facade=modules.at(-1),suffix=facade.source.slice(facade.creation.prefix.length);
  ck("inverse.complete_public_suffix",suffix===original.slice(cursor));
  rawRebuilt+=suffix;ck("inverse.complete_original_byte_identity",rawRebuilt===original&&identity(rawRebuilt).computed_git_blob==="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b");
  ck("contract.all_claimed_counts",contract.counts.all_original_declarations===6959&&contract.counts.module_count===50&&contract.counts.visibility_changes===2996&&contract.counts.original_total_kernel_tactic_sites===11826&&contract.counts.source_total_utf8_bytes===perModule.reduce((s,m)=>s+m.bytes,0));
  ck("status.no_native_performance_or_geometry_rebuild",index.native===null&&index.performance_claim===false&&index.required_geometry.rebuild_authorized===false&&inventory.native===null&&contract.execution.native===null&&contract.execution.performance_claim===false);
  const generated=Function(generator+";return generateModularFiveRow;")()(original);
  for(const m of generated.modules)m.identity=byModule.get(m.module).id;
  ck("generator.complete_reproduction",same(generated,bundle));
  return {schema:"p196-fiverow-modular-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_UNCOMPILED",check_count:checks.length,checks,source_modules:50,original_declarations:6959,theorems:3988,certificate_proofs:3982,visibility_changes:visibility,kernel_calls:kernelCount,full_public_arguments:29,correspondence_rows:mapping.length,per_module:perModule,public_contracts:publicRows,reference_summary:{total_references:totalReferences,modules:references},raw_parts:{bundle:bundleRaw.manifest.parts.length,inverse:inputRaw.manifest.parts.length},whole_original_reconstructed:true,all_proof_and_data_bodies_literal:true,geometry_rebuild:false,performance_claim:false,native:null};
}
