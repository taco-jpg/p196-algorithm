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

/* Independent original279 acceptance review.
 * Runs only pure-JS integrity, lossless-record, statement and identity checks.
 * Raw-byte utility is the previously supplied utility, not a new cryptographic construction.
 * Does not execute Python, Lean, replay, provider requests or artifact acquisition.
 */
function verifyOriginal279Independent(packet) {
  "use strict";
  const U=P196RawDataBytes, checks=[], add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const sorted=a=>[...a].sort(), ks=o=>Object.keys(o), own=(o,k)=>Object.prototype.hasOwnProperty.call(o,k);
  const count=(s,t)=>s.split(t).length-1;
  const id=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const pin=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.computed_git_blob===(b.computed_git_blob||b.git_blob);
  const digest=/^[0-9a-f]{64}$/, blob=/^[0-9a-f]{40}$/;
  const fpKeys=["bytes","sha256","device","inode","size","mtime_ns","ctime_ns"].sort();
  const isInteger=x=>Number.isSafeInteger(x)||!!(x&&x[U.NUMBER_TAG]==="unsafe-integer"&&/^[0-9]+$/.test(x.source));
  const positive=x=>typeof x==="number"?Number.isSafeInteger(x)&&x>0:!!(x&&/^[1-9][0-9]*$/.test(x.source));
  function paths(module) {
    const stem=module.replace(/\./g,"/"), lib="lean/.lake/build/lib/lean/"+stem, ir="lean/.lake/build/ir/"+stem;
    return [lib+".olean",lib+".olean.hash",lib+".ilean",lib+".ilean.hash",lib+".trace",ir+".c",ir+".c.hash"];
  }
  function pyJSON(x) {
    if(x===null)return "null";
    if(typeof x==="string")return JSON.stringify(x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
    if(typeof x==="number"){if(!Number.isSafeInteger(x))throw Error("unsafe Python-JSON integer");return String(x);}
    if(typeof x==="boolean")return String(x);
    if(Array.isArray(x))return "["+x.map(pyJSON).join(", ")+"]";
    return "{"+Object.keys(x).sort().map(k=>pyJSON(k)+": "+pyJSON(x[k])).join(", ")+"}";
  }
  function explicitBinders(header) {
    const names=[];let pos=header.indexOf("\n");
    if(pos<0)throw Error("multiline header required");
    while(pos<header.length) {
      if(/\s/.test(header[pos])){pos++;continue;}
      if(header[pos]===":")return names;
      if(header[pos]!=="(")throw Error("unexpected caller boundary");
      const begin=++pos;let depth=1,colon=-1;
      while(pos<header.length&&depth){const c=header[pos];if(c==="(")depth++;if(c===")")depth--;if(c===":"&&depth===1&&colon<0)colon=pos;pos++;}
      if(depth||colon<begin)throw Error("incomplete caller binder");
      names.push(...header.slice(begin,colon).trim().split(/\s+/));
    }
    throw Error("missing result boundary");
  }
  function functionText(s,name) {
    const mark="def "+name+"(",begin=s.indexOf(mark);
    if(begin<0)return null;const end=s.indexOf("\ndef ",begin+mark.length);
    return s.slice(begin,end<0?s.length:end);
  }
  const expected={source:"69a40c3935e0ca556c1e7d6407e83fa19c9e0f45",base:"8363215c1c713783884b378517fa77323b162d59",tree:"fa045568dcb2645458ba69f07210baf79955252e",run:51988282296,job:160740341947,attempt:1};
  const prefix="P196.Actual196NongrowthAdjacency.";
  const targetRows=[
    ["ZeroGapGrowingNineCutForcesLowOutputCut","6f88809f4c761d124fe950c89da05fae7a67d188","02b232677a4c4de426dab155bfb10c95502ebb6f",13,"d22c99b2d5e8478c757c4cd6cf7e3d03dace4d74b974fcc844071768d2314265"],
    ["ZeroGapActualTwoElevenThreeFourFifthExactNine","184faef08ac69a9995ccfd8463ed41f31edd6ed2","1680e29d6bbec63152ee26b330af09ae0c9d221d",10,"005c8096e8aa265fbd971a91a8e29f98c62a703ff7c1d090164468aa799358ec"],
    ["FiveTwoSevenIncomingProfile","3f2d1a5bcb983d41515878edcabbe8a6255d7e7d","b7cd65f46dd17a4d8668dc736ab6f0b23716e77d",12,"5fdf17987ec8420c18b8ad0964ceb5520ea31006bbef4d85c837ce9cf8f055b4"],
    ["ZeroGapActualFiveTwoSevenNineFifthProfile","d74b60f151829f8ce075ea309273dfcc72361f08","fee09f442a309d373925cf69e6492431896a6f4c",9,"26c2cbdac48146f4be97e97e0bcf2f3ba6c2af09114ae6f5596f350d6b37b16b"],
    ["ZeroGapActualFiveTwoSevenNineFifthExactNine","6c9d1f31a4503fa309e3acdd3f5b0e1990d6cd1d","6d0905d11f4bc7eeb58b15493e45d90df02f134e",9,"45c725421895ea1d285955176d4f0a82bb33d8f91149f775450be0f224cf5744"]
  ];
  const targetModules=targetRows.map(r=>prefix+r[0]);
  const receiptRows=[
    ["canonical_report","e5ac3aea7e232e671f11a553fa870cd31d137940",829139,17],
    ["full_acceptance","9cea43a33701ca66d8a976050171c77971deb676",270528,6],
    ["full_imported_audits","4114019407b45bcc1a3b44d911d599efac259708",94736,2],
    ["current_intake","940d2ea02274c4e0a99bc582b154fe813466238e",348369,8]
  ];
  add("complete saved Root input identity",pin(id(packet.saved_input.body),packet.saved_input)&&packet.saved_input.git_blob==="38dd666ebf86619fab3817454391daedd4c47b2e");
  const input=JSON.parse(packet.saved_input.body),m=JSON.parse(input.manifest);
  add("whole sole log exact immutable identity",id(input.log).computed_git_blob==="bab827bf6cf2e1f5b7cca8d998c309807a6a76d8");
  add("actual commit source/sole parent/tree",input.commit.sha===expected.source&&input.commit.parents.length===1&&input.commit.parents[0].sha===expected.base&&input.commit.tree.sha===expected.tree&&eq(input.expected,{source:expected.source,base:expected.base,tree:expected.tree}));
  add("run identity/source/attempt/terminal success",input.run.id===expected.run&&input.run.head_sha===expected.source&&input.run.run_attempt===1&&input.run.status==="completed"&&input.run.conclusion==="success");
  add("one exact terminal job",input.jobs.total_count===1&&input.jobs.jobs.length===1&&input.jobs.jobs[0].id===expected.job&&input.jobs.jobs[0].run_id===expected.run&&input.jobs.jobs[0].head_sha===expected.source&&input.jobs.jobs[0].run_attempt===1&&input.jobs.jobs[0].status==="completed"&&input.jobs.jobs[0].conclusion==="success");
  const job=input.jobs.jobs[0];
  for(const n of [1,2,3,4,5,6,7,8,9,10,11,12,13,26,27])add("original job step "+n+" completed successfully",job.steps.filter(s=>s.number===n).length===1&&job.steps.find(s=>s.number===n).conclusion==="success");
  add("before-intake compiler precedes sole original273 intake",job.steps.find(s=>s.number===6).completed_at<=job.steps.find(s=>s.number===7).started_at);
  const records=[];
  for(const line of input.log.split("\n")) {
    const start=line.indexOf("{");
    if(start<0||!line.endsWith("}"))continue;
    try {const v=U.parseLosslessJSON(line.slice(start)).value;records.push({text:line.slice(start),value:v,prefix:line.slice(0,start)});}catch(_){}
  }
  const chunks=records.filter(r=>r.value.schema==="p196-exact-nine-raw-current-chunk-v1").map(r=>r.value);
  const one=(predicate,label)=>{const a=records.filter(x=>predicate(x.value));if(a.length!==1)throw Error(label+" is not unique");return a[0];};
  const compact=one(v=>v.schema==="COMPACT_EXACT_NINE_ACCEPTANCE_V1","compact acceptance").value;
  const compiler=one(v=>v.schema==="COMPACT_EXACT_NINE_COMPILER_OBSERVATION_V1","compact compiler").value;
  const collector=one(v=>v.binding&&own(v,"copied_files"),"collector").value;
  add("exact33 raw chunks and four unique file roles",chunks.length===33&&input.files.length===4&&new Set(input.files.map(f=>f.role)).size===4&&new Set(chunks.map(p=>p.path)).size===4);
  const raw={},rawIds={},recovery=[];
  for(const [role,hash,bytes,parts] of receiptRows) {
    const file=input.files.find(f=>f.role===role),rows=chunks.filter(c=>c.path===file.path);
    add(role+" fixed whole identity and part count",file.git_blob===hash&&file.computed_git_blob===hash&&file.bytes===bytes&&file.parts===parts&&rows.length===parts);
    let offset=0,allBytes=new Uint8Array(bytes),ok=true;
    for(let n=0;n<rows.length;n++) {
      const p=rows[n],b=U.decodeCanonicalBase64(p.data);
      const transport=U.asciiIdentity(p.data);
      ok=ok&&p.part_index===n&&p.part_count===parts&&p.offset===offset&&eq(p.whole,rows[0].whole)&&p.raw_json_reserialized===false&&pin(transport,p.transport)&&pin(U.rawIdentity(b),p.raw_part)&&b.length>0&&offset+b.length<=bytes;
      if(offset+b.length>bytes)throw Error(role+" chunk overflow");
      allBytes.set(b,offset);offset+=b.length;
      add(role+" chunk "+n+" raw/transport identities and canonical base64",pin(U.rawIdentity(b),p.raw_part)&&pin(transport,p.transport)&&U.encodeCanonicalBase64(b)===p.data);
    }
    add(role+" ordered contiguous no-gap/no-overlap lossless stream",ok&&offset===bytes);
    const identity=U.rawIdentity(allBytes),text=U.utf8Decode(allBytes);
    add(role+" complete recovered raw bytes equal saved body",text===file.body&&pin(identity,file)&&identity.computed_git_blob===hash&&eq(identity,rows[0].whole));
    const parsed=U.parseLosslessJSON(text);raw[role]=parsed.value;rawIds[role]=identity;
    recovery.push({role,path:file.path,...identity,parts,numeric_tokens:parsed.number_tokens?parsed.number_tokens.length:null});
  }
  const a=raw.full_acceptance,c=raw.canonical_report,u=raw.full_imported_audits,t=raw.current_intake;
  add("all current source identities agree",Object.values(raw).every(x=>x.source_commit===expected.source)&&compact.source_commit===expected.source&&compiler.source_commit===expected.source);
  add("all current base identities agree",a.base_commit===expected.base&&c.base===expected.base&&t.base_commit===expected.base&&compact.base_commit===expected.base&&m.base_commit===expected.base);
  add("bound manifest full identity across intake/acceptance",id(input.manifest).computed_git_blob==="fca9216cfddc4add6f4b7003b85669dbf41d1ab3"&&eq(a.manifest,id(input.manifest))&&eq(t.manifest,id(input.manifest)));
  add("full acceptance and raw canonical statuses",a.status==="FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED"&&compact.status===a.status&&c.status==="passed"&&c.mode==="changed"&&c.errors.length===0);
  add("four exact raw receipt identity joins",eq(a.canonical_report,rawIds.canonical_report)&&eq(a.full_imported_audits,rawIds.full_imported_audits)&&eq(a.intake,rawIds.current_intake)&&eq(compact.acceptance,rawIds.full_acceptance)&&eq(compact.canonical_report,rawIds.canonical_report)&&eq(compact.full_imported_audits,rawIds.full_imported_audits)&&eq(compact.intake,rawIds.current_intake));
  add("manifest five/53/70/105 scope",m.expected_new_modules===5&&m.expected_new_builds===5&&m.expected_first_replays===5&&m.expected_full_endpoints===5&&m.expected_explicit_arguments===53&&m.expected_retained_modules===10&&m.expected_retained_products===70&&m.expected_fresh_products===35&&m.expected_final_products===105&&m.expected_installed_files_including_genuine_ledger===71);
  add("five target order is exact",eq(m.targets.map(x=>x.module),targetModules)&&eq(a.target_modules,targetModules)&&eq(t.target_modules,targetModules)&&eq(compact.target_modules,targetModules));
  add("exact requested canonical build/audit scope",eq(c.requested_build_modules,sorted(targetModules))&&eq(c.requested_audit_projects,[m.registry_key])&&eq(ks(c.endpoint_audits),[m.registry_key])&&c.kernel_replay_batch_size===1);
  for(const phase of ["rules","build","kernel_replay","axioms"])add("canonical "+phase+" complete",c.phases[phase].status==="passed"&&(!own(c.phases[phase],"errors")||eq(c.phases[phase].errors,[])));
  add("actual five fresh builds",c.phases.build.returncode===0&&c.phases.build.selected_module_count===5&&a.new_builds===5);
  add("actual five FIRST same-object replays",c.phases.kernel_replay.module_count===5&&c.phases.kernel_replay.requested_replay_count===5&&c.phases.kernel_replay.accepted_unchanged_count===0&&c.phases.kernel_replay.incomplete_count===0&&c.phases.kernel_replay.batch_size===1&&a.first_same_object_replays===5);
  add("complete five full statements with53 arguments",c.phases.axioms.endpoint_entries_checked===5&&a.full_source_audits===5&&a.full_imported_examples===5&&a.explicit_arguments===53&&u.full_example_count===5&&u.results.length===5&&u.status==="ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED");
  add("keys exact in canonical, full and compact receipts",eq(c.phases.kernel_replay.accepted_module_keys,a.accepted_module_keys)&&eq(a.accepted_module_keys,compact.accepted_module_keys)&&eq(ks(a.accepted_module_keys).sort(),targetModules.slice().sort()));
  const endpointRows=[];
  for(let n=0;n<targetRows.length;n++) {
    const [short,sourcePin,auditPin,arity,key]=targetRows[n],module=prefix+short;
    const target=m.targets[n],src=input.sources.find(x=>x.role==="source"&&x.meta.module===module),audit=input.sources.find(x=>x.role==="audit"&&x.meta.module===module),ai=m.imported_audit_inputs[n],ar=u.results[n];
    const sid=id(src.body),aid=id(audit.body),endpoints=m.source_audit_declarations[module];
    add(short+" immutable source and report binding",src.sha===sourcePin&&src.meta.git_blob===sourcePin&&target.git_blob===sourcePin&&sid.computed_git_blob===sourcePin&&sid.bytes===target.bytes&&c.source_modules_sha256[module]===sid.sha256&&a.target_source_blobs[module]===sourcePin);
    add(short+" source protected at both selected paths",pin(t.protected_sources.files[target.canonical_path],sid)&&pin(t.protected_sources.files[target.path],sid));
    add(short+" exact full audit source binding",audit.sha===auditPin&&ai.git_blob===auditPin&&aid.computed_git_blob===auditPin&&aid.bytes===ai.bytes&&ar.source_git_blob===auditPin&&eq(ar.source,aid)&&pin(t.protected_sources.files[ai.path],aid));
    add(short+" exact module and one complete endpoint",ai.module===module&&ar.module===module&&endpoints.length===1&&eq(ai.endpoints,endpoints)&&eq(ar.endpoints,endpoints)&&eq(ar.explicit_arguments,[arity])&&eq(ai.explicit_arguments,[arity]));
    const endpoint=endpoints[0],h=m.audit_public_types[endpoint],eh=ai.full_example_headers[0],names=explicitBinders(h),anames=explicitBinders(eh);
    add(short+" complete source theorem boundary once",count(src.body,h+" := by")===1&&h.startsWith("theorem "+endpoint.split(".").pop()+"\n"));
    add(short+" complete imported header and delimiter once",count(audit.body,eh+ai.proof_delimiters[0])===1&&ai.full_example_headers.length===1&&ai.proof_delimiters.length===1&&ai.proof_delimiters[0]===(short==="FiveTwoSevenIncomingProfile"?" :=":" := by"));
    add(short+" entire caller/result exactly transported into example",h.replace(/^theorem \S+/,"example")===eh&&eq(names,anames)&&names.length===arity&&m.audit_explicit_argument_counts[endpoint]===arity&&a.explicit_endpoint_argument_counts[endpoint]===arity&&t.explicit_argument_counts[endpoint]===arity);
    add(short+" measured FIRST key has no prior retained-key collision",a.accepted_module_keys[module]===key&&digest.test(key)&&!own(a.retained_accepted_keys,module));
    add(short+" actual full audit exit, no timeout and complete cleanup",ar.returncode===0&&ar.timeout===false&&ar.cleanup.parent_reaped===true&&ar.cleanup.group_absent===true&&ar.cleanup.output_pipe_complete===true&&ar.cleanup.pid===ar.cleanup.pgid&&ar.cleanup.kill_sent===false&&ar.cleanup.term_sent===false);
    add(short+" full audit uses direct Lean import without product flag",eq(ar.command,["lake","env","lean","/home/runner/work/_temp/serotine90-exact-nine-five-source-native-full-imported-audits/Audit"+n+".lean"])&&ar.log.bytes>0&&blob.test(ar.log.computed_git_blob)&&digest.test(ar.log.sha256));
    const observed=c.endpoint_audits[m.registry_key].observed_axioms[endpoint],axioms=n===0?["propext","Quot.sound"]:["propext","Classical.choice","Quot.sound"];
    add(short+" exact observed standard axiom list",eq(observed,axioms)&&eq(a.full_source_endpoints.observed_axioms[endpoint],observed)&&eq(compact.observed_axioms[endpoint],observed));
    const imports=src.body.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7).trim());
    add(short+" fresh import closure matches retained source graph",imports.every(x=>m.compile_closure.includes(x))&&eq(imports.filter(x=>targetModules.includes(x)),m.fresh_module_dependencies[module])&&imports.filter(x=>targetModules.includes(x)).every(x=>targetModules.indexOf(x)<n));
    endpointRows.push({module,source_git_blob:sourcePin,audit_git_blob:auditPin,endpoint,explicit_arguments:arity,accepted_key:key,observed_axioms:observed});
  }
  add("entire type/result maps align",eq(a.complete_source_public_types,m.audit_public_types)&&eq(t.full_public_types,m.audit_public_types)&&eq(a.public_result_types,m.audit_result_types)&&eq(t.full_result_types,m.audit_result_types));
  add("entire imported input and requested endpoint maps align",eq(u.inputs,m.imported_audit_inputs)&&eq(a.full_source_endpoints.requested,m.endpoints)&&eq(t.requested_full_audits,m.endpoints)&&eq(c.endpoint_audits[m.registry_key].requested,m.endpoints));
  add("all caller counts derived as13/10/12/9/9",eq(endpointRows.map(x=>x.explicit_arguments),[13,10,12,9,9])&&endpointRows.reduce((s,x)=>s+x.explicit_arguments,0)===53);
  const accepted=m.retained_modules,freshPaths=targetModules.flatMap(paths),oldPaths=accepted.flatMap(paths),allPaths=[...oldPaths,...freshPaths];
  add("fifteen physical modules with no duplicate source",accepted.length===10&&new Set(accepted).size===10&&new Set([...accepted,...targetModules]).size===15);
  add("thirteen mathematical closure versus two additional custody modules",m.compile_closure.length===13&&m.expected_imported_modules===8&&accepted.filter(x=>!m.compile_closure.includes(x)).length===2&&m.source_graph.length===15);
  add("exact70 complete retained products",eq(ks(t.installed_dependency_fingerprints).sort(),oldPaths.slice().sort())&&eq(ks(t.installed_original_product_records).sort(),oldPaths.slice().sort()));
  add("exact35 fresh product paths absent before native",eq(t.fresh_products_absent.slice().sort(),freshPaths.slice().sort())&&eq(ks(a.fresh_product_records).sort(),freshPaths.slice().sort()));
  add("exact105 final product paths and disjoint complete sets",new Set(allPaths).size===105&&eq(ks(a.all105_product_fingerprints).sort(),allPaths.slice().sort()));
  add("exact71 installation destinations including untouched genuine ledger",eq(ks(t.destinations).sort(),[...oldPaths,"lean/.lake/kernel-replay-ok.json"].sort())&&t.installed_files_including_ledger===71&&t.retained_modules===10&&t.retained_products===70);
  for(const module of accepted) {
    const pp=paths(module),source=m.retained_source_pins[module];
    add(module+" all seven inherited bytes match installation and final epoch",pp.every(path=>{const before=t.installed_dependency_fingerprints[path],original=t.installed_original_product_records[path],dest=t.destinations[path];return before.bytes===original.bytes&&before.sha256===original.sha256&&eq(before,a.all105_product_fingerprints[path])&&dest.newly_installed===true&&eq(dest.record,original);}));
    add(module+" unchanged canonical source/control evidence",c.source_modules_sha256[module]===source.sha256&&pin(t.protected_sources.files[source.path],source)&&m.retained_accepted_keys[module]===a.retained_accepted_keys[module]);
  }
  for(const module of targetModules)add(module+" complete fresh binary identity set",paths(module).every(path=>{const fp=a.all105_product_fingerprints[path],p=a.fresh_product_records[path];return fp.bytes===p.bytes&&fp.sha256===p.sha256&&blob.test(p.computed_git_blob)&&digest.test(p.sha256);}));
  for(const [path,fp] of Object.entries(a.all105_product_fingerprints))add(path+" exact lossless complete fingerprint preserved through audits",eq(ks(fp).sort(),fpKeys)&&fp.bytes===fp.size&&positive(fp.size)&&positive(fp.device)&&positive(fp.inode)&&isInteger(fp.mtime_ns)&&isInteger(fp.ctime_ns)&&digest.test(fp.sha256)&&eq(fp,u.all105_product_fingerprints_before[path])&&eq(fp,u.all105_product_fingerprints_after[path]));
  const sample=Object.values(a.all105_product_fingerprints)[0].mtime_ns;
  const altered={...sample,source:(BigInt(sample.source)+1n).toString()};
  add("nanosecond comparison retains exact unsafe integer token",sample[U.NUMBER_TAG]==="unsafe-integer"&&Number(sample.source)===Number(altered.source)&&!eq(sample,altered));
  add("all105 audit before/after maps are exactly unchanged",eq(u.all105_product_fingerprints_before,u.all105_product_fingerprints_after)&&eq(a.all105_product_fingerprints,u.all105_product_fingerprints_after)&&a.all105_unchanged_across_full_imported_examples===true&&a.all70_old_bytes_and_stat_fingerprints_unchanged===true&&compact.final105_unchanged===true&&compact.retained70_unchanged===true);
  add("all original70 byte identities equal authenticated authority selection",eq(t.installed_original_product_records,a.original_authority.retained_product_records)&&eq(t.original_authority,a.original_authority));
  const authority=a.original_authority,prior=authority.original267,five=authority.five_two,physical=authority.physical_carrier273;
  add("complete original267 source/run/job authority",prior.source_commit==="33095983e81afc144fb31f8e02edbfb55d9c4154"&&prior.run_id===51973228699&&prior.job_id===160692674355&&prior.original267_full_acceptance_constructor_equal===true&&prior.original267_full_after_constructor_equal===true);
  add("original63 old epochs remain historical",prior.original28_product_epoch_preserved===true&&prior.original63_product_epoch_preserved===true&&prior.historical_stats_are_not_current_installation_stats===true&&ks(prior.original63_fingerprints).length===63);
  add("FiveTwoG existing two genuine ledger memberships",five.key==="41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020"&&five.original239_ledger_entry===five.key&&five.actual267_ledger_entry===five.key&&five.new_original239_first_claimed===false);
  add("FiveTwoG original source/owner exact",five.source.computed_git_blob==="25137efc804f29b5b1fdb1571764fd975dac8db3"&&five.owner.computed_git_blob==="70433433d7f306f38dd5ef7f7725d09cbdb7dee2"&&eq(five.actual267_genuine_ledger,a.genuine_original267_ledger));
  add("FiveTwoG seven byte records with historical stats only",paths(prefix+"ZeroGapFiveTwoIncomingGrowth").every(p=>eq(five.raw_member_records[p],t.installed_original_product_records[p])&&five.original239_seven_preserved_fingerprints[p].bytes===t.installed_original_product_records[p].bytes&&five.original239_seven_preserved_fingerprints[p].sha256===t.installed_original_product_records[p].sha256)&&five.historical_stats_are_not_current_installation_stats===true);
  add("Foundation object authority is distinct from absent ledger membership",a.retained_accepted_keys["P196.Foundations.LychrelDigitSums"]==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"&&five.same_foundation_key===a.retained_accepted_keys["P196.Foundations.LychrelDigitSums"]&&a.foundation_key_present_in_current_ledger===false&&t.foundation_key_present_in_genuine_ledger===false&&compact.foundation_key_present===false);
  add("current parent267 genuine11217-byte ledger copied intact",a.genuine_original267_ledger.bytes===11217&&a.genuine_original267_ledger.computed_git_blob==="be5210a179040ecfaf90095d291ab8bba233b685"&&eq(a.genuine_original267_ledger,m.genuine_current267_baseline_ledger)&&eq(a.genuine_original267_ledger,t.genuine_original267_ledger)&&eq(a.genuine_original267_ledger,authority.genuine_current267_ledger)&&eq(t.destinations["lean/.lake/kernel-replay-ok.json"].record,a.genuine_original267_ledger));
  add("actual current11937-byte ledger remains unchanged across full examples",a.current_ledger.bytes===11937&&a.current_ledger.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43"&&eq(a.current_ledger,compact.current_ledger)&&eq(u.ledger_before,u.ledger_after)&&eq(u.ledger_after,a.current_ledger));
  add("only five measured FIRST keys asserted by executed strict ledger guard",compact.genuine_current267_ledger_plus_five_actual_first_keys===true&&m.ledger_policy==="COPY_CURRENT267_RAW;ASSERT_EXISTING_FIVE_TWO_KEY;ADD_ONLY_FIVE_ACTUAL_FIRST_KEYS;FOUNDATION_STAYS_ABSENT");
  add("all retained accepted keys and native2 keys remain exact",eq(t.accepted_module_keys,m.retained_accepted_keys)&&eq(a.retained_accepted_keys,m.retained_accepted_keys)&&eq(t.retained_native2_keys,a.retained_native2_keys)&&eq(a.retained_native2_keys,compact.retained_native2_keys));
  add("no accepted-source compilation or kernel replay",a.old_source_compilations===0&&a.old_kernel_replays===0&&t.accepted_input_compilations===0&&t.accepted_input_replays===0&&u.accepted_input_compilations===0&&u.kernel_replay_invocations===0&&authority.accepted_compilations===0&&authority.accepted_replays===0);
  add("no synthetic key, source overwrite or historical controller call",a.synthetic_ledger_entries===0&&t.ledger_entries_synthesized===0&&t.source_overwrites===0&&t.historical_controller_calls===0&&authority.synthetic_ledger_entries===0&&five.synthetic_ledger_entries===0);
  const phases=["before-acquisition","before-installation","after-native"],version="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)";
  add("strict compiler version/toolchain",c.compiler_version===version&&t.compiler_version_observation===version&&compiler.compiler_version===version&&c.toolchain==="leanprover/lean4:v4.19.0");
  add("exact separated-stream compiler policy",eq(m.compiler_observation_contract.command,["lake","env","lean","--version"])&&m.compiler_observation_contract.timeout_seconds===30&&m.compiler_observation_contract.exact_stdout_version===version&&m.compiler_observation_contract.stderr_used_for_version===false&&m.compiler_observation_contract.raw_stdout_and_stderr_retained_before_checks===true&&m.compiler_observation_contract.before_sole_archive_acquisition_required===true&&eq(m.compiler_observation_contract.phases,phases));
  for(const phase of phases){const p=a.compiler_observations[phase];add(phase+" exact compiler stdout/returncode/30s record",p.returncode===0&&p.timeout_seconds===30&&eq(p.stdout,id(version+"\n"))&&blob.test(p.receipt.computed_git_blob)&&p.receipt.bytes>0&&blob.test(p.stderr.computed_git_blob)&&digest.test(p.stderr.sha256));}
  add("before-intake compiler receipt joins log and intake",compiler.acceptance_claimed===false&&compiler.status==="EXACT_COMPILER_VERSION_PASSED"&&eq(compiler.observation,a.compiler_observations["before-acquisition"].receipt)&&eq(t.acquisition.compiler_before_acquisition,a.compiler_observations["before-acquisition"]));
  add("before-installation compiler observation joins intake",eq(t.compiler_observation_record,a.compiler_observations["before-installation"]));
  add("recorded initial stderr is distinct from exact stdout",a.compiler_observations["before-acquisition"].stderr.bytes===164&&eq(a.compiler_observations["before-installation"].stderr,id(""))&&eq(a.compiler_observations["after-native"].stderr,id("")));
  const core=packet.sources.selected_core.body,baseCore=packet.sources.held_core.body,verify=packet.sources.canonical_verifier.body,repair=JSON.parse(packet.sources.repository_repair.body);
  for(const [label,expectedPin] of [["selected_core","379c64ee5537f83cc912d78bec9cf37ca290a6c7"],["held_core","017abac6d4291497465d8db891ff9a53d5ca389f"],["canonical_verifier","10fbd2b28ebef21370adac7f9a18f0a91632b5d3"],["repository_repair","440448f6321fd20c7e96e93eeab4315109afcf45"]])add(label+" exact complete source record",id(packet.sources[label].body).computed_git_blob===expectedPin);
  let rewritten=baseCore;
  for(const [oldPin,newPin]of [["e6022eba6608a6160f6a96870b4bc3bb216651b5","4b4c33a7deb2124b0ad4c61a956aed417a025cfe"],["caf9b0fbc2126504cdffbcc1ffcb5a8272cf5670","246f9fad74a86638ac3fb328d6f414c670cbb4b0"],["2e1fd257e0da6a51d5519657b34583d45ac217a3","5a3fe851b180f4d5cf19eb07fa151bc32839f350"]]){add("current CORE sole pin span "+oldPin,count(rewritten,oldPin)===1);rewritten=rewritten.replace(oldPin,newPin);}
  add("entire actual CORE changes only three reviewed helper pins",rewritten===core&&m.restorer_source_git_blob===id(core).computed_git_blob&&repair.selected.some(x=>x.computed_git_blob===id(core).computed_git_blob));
  for(const name of ["module_key","measured_compiler","compiler_observation_record","validate_current_canonical","validate_full_imported","finish_after_and_check"])add("actual "+name+" complete guard unchanged from reviewed host",functionText(core,name)!==null&&functionText(core,name)===functionText(baseCore,name));
  add("same-object key uses actual toolchain then olean and trace bytes",core.includes('h = hashlib.sha256(TOOLCHAIN.encode("utf-8"))\n    h.update(regular_bytes(root, stem + ".olean"))\n    h.update(regular_bytes(root, stem + ".trace"))')&&verify.includes('h = hashlib.sha256(TOOLCHAIN.encode())')&&verify.includes('h.update(open(base + ".trace", "rb").read())'));
  add("strict runtime replay keys compared to current same-object bytes",core.includes('keys = {m: module_key(root, m) for m in APPLICATION_MODULES}')&&core.includes('replay["accepted_module_keys"] == keys'));
  add("strict runtime exact parent ledger plus only five current keys",core.includes('not set(parent["ledger"]) & set(APPLICATION_MODULES)')&&core.includes('ledger == {**parent["ledger"], **keys}')&&core.includes('FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger'));
  add("acceptance follows fresh parent, source, fingerprint and imported validation",core.includes('authority = a.authenticate_inputs(root, remaining)')&&core.includes('canonical = validate_current_canonical(root, tmp, manifest, authority)')&&core.includes('full_raw, full = validate_full_imported(root, tmp, canonical)')&&core.includes('compare_protected(root, intake["protected_sources"])')&&core.includes('old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 70'));
  add("canonical engine/parser identity bound in raw report",c.verification_script_sha256===id(verify).sha256&&c.verification_script_sha256===m.protected_control_sha256["tools/verify.py"]&&eq(c.verification_support_sha256,{"lean_source.py":m.protected_control_sha256["tools/lean_source.py"]}));
  const sourceTree=pyJSON({modules:c.source_modules_sha256,registry:c.registry_sha256,toolchain:c.toolchain});
  add("independent source-tree serialization/hash",U.sha256Bytes(U.utf8Encode(sourceTree))===c.source_tree_sha256);
  add("canonical allowed axioms remain precisely standard",eq(c.allowed_axioms,["Classical.choice","Quot.sound","propext"]));
  add("registered project inventory is not the acceptance scope",c.registered_projects===647&&c.registered_endpoint_entries===12690&&c.requested_audit_projects.length===1&&packet.evidence_boundary.registered_projects_are_not_new_accepted_scope===true);
  const carrier=m.current_acquisition_carrier;
  add("sole actual273 carrier versus current279 artifact separated",carrier.parent.artifact.id===17925770736&&a.archive.bytes===carrier.parent.artifact.bytes&&a.archive.sha256===carrier.parent.artifact.sha256&&eq(a.archive,t.acquisition.archive));
  add("all123 outer273 members and33 fixed files authenticated",physical.archive_total_files===123&&physical.archive_payload_files===122&&physical.raw_view_files===122&&physical.all123_file_names_sizes_and_raw_identities_authenticated===true&&physical.historical_fixed_sources_authenticated===33&&eq(physical.binding,carrier.parent.binding));
  add("historical118 absences preserved without failed fresh admission",eq(physical.historical_missing,carrier.parent.expected_missing)&&physical.historical_missing.length===118&&physical.historical_failed_fresh_complete_sets===0&&physical.historical_failed_fresh_products_admitted===0);
  add("exact retained267 ZIP remains inside whole273",physical.retained_original267_member==="original/original267.zip"&&eq(physical.retained_original267_archive,carrier.retained267.exact_record)&&eq(physical.retained_original267_archive,t.acquisition.outer267.archive));
  add("exact nested267532/263240/25798/25552 authorities retained",t.acquisition.outer267.archive_total_files===532&&t.acquisition.outer263.archive_total_files===240&&t.acquisition.outer257.archive_total_files===98&&t.acquisition.retained255.archive_total_files===52&&eq(t.acquisition.outer267.retained_original263_archive,t.acquisition.outer263.archive)&&eq(t.acquisition.outer263.retained_original257_archive,t.acquisition.outer257.archive)&&eq(t.acquisition.outer257.retained_original255_archive,t.acquisition.retained255.archive));
  add("one current273 request and zero older provider acquisitions",a.current_parent_acquisitions===1&&a.original273_acquisitions===1&&a.original267_provider_acquisitions===0&&a.old_original_provider_acquisitions===0&&t.acquisition.current_parent_acquisitions===1&&t.acquisition.original273_acquisitions===1&&t.acquisition.original267_provider_acquisitions===0&&t.acquisition.old_original_provider_acquisitions===0&&compact.current_parent_acquisitions===1&&compact.original273_acquisitions===1&&compact.original267_provider_acquisitions===0);
  add("no separate capsule or loose alternative donor intake",a.separate_capsule_acquisitions===0&&t.acquisition.separate_capsule_acquisitions===0&&a.complete_parent_archive_present_and_authenticated===true&&a.complete_parent_archive_retention_required_in_artifact===true);
  add("collector measured custody255 payloads and zero gaps",collector.acceptance_claimed===false&&collector.current_parent_acquisition_count_known===true&&collector.current_parent_acquisitions===1&&collector.original273_acquisitions===1&&collector.original267_provider_acquisitions===0&&collector.original273_complete_zip_retained===true&&collector.copied_files===255&&eq(collector.custody_errors,[])&&eq(collector.missing,[])&&eq(collector.unverified_diagnostic_files,{}));
  add("current binding exact reported identity only",collector.binding.bytes===75502&&collector.binding.computed_git_blob==="6784cab301613d508406655e53e3a5fd3b567483"&&collector.binding.sha256==="d87206b7746017184c36030701926c456a802792395d3d63e1c9c3d31ffdad6b");
  const artifact=input.artifacts.artifacts[0];
  add("one actual279 artifact metadata matches source/run",input.artifacts.artifacts.length===1&&artifact.id===17928192626&&artifact.size_in_bytes===2357792789&&artifact.digest==="sha256:1ddb4e7c31b9b2bf93f059c052b8a9ecf2d904658b52f6793182e7d1b99a9e04"&&artifact.workflow_run.id===expected.run&&artifact.workflow_run.head_sha===expected.source&&artifact.name==="serotine90-exact-nine-five-source-native-evidence-51988282296-1"&&artifact.expired===false);
  add("displayed canonical completion and FIRST messages agree",input.log.includes("[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check")&&input.log.includes("[axioms] 5 endpoints checked")&&input.log.includes("ALL CHECKS PASSED (changed files only, against "+expected.base+")"));
  add("source repair exact provenance and historical qualification",input.source_reviews.repository_repair==="440448f6321fd20c7e96e93eeab4315109afcf45"&&input.source_reviews.independent==="506f58aded08057f3f18d76229576b2e8694590d"&&repair.qualification.includes("missed")&&repair.semantic_edits===2);
  add("future source-only manifest fields were not fabricated runtime authority",m.current_runtime_authority.source_commit===null&&m.current_runtime_authority.run_id===null&&m.current_runtime_authority.job_id===null&&m.current_runtime_authority.keys===null&&m.current_runtime_authority.ready===false);
  add("reviewer made no original/provider/native/ref action",Object.values(packet.reviewer_actions).every(x=>x===0));
  add("artifact-only raw ledger/product/streams/after boundaries preserved",packet.evidence_boundary.original279_artifact_acquired===false&&packet.evidence_boundary.product_binary_bodies_in_input===false&&packet.evidence_boundary.genuine_ledger_body_in_input===false&&packet.evidence_boundary.current_binding_body_in_input===false&&packet.evidence_boundary.full_after_body_in_input===false&&packet.evidence_boundary.compiler_stream_bodies_in_input===false&&packet.evidence_boundary.full_raw_current_receipts===4);
  const rootV=packet.root_reproduction.verifier,rootC=packet.root_reproduction.checks;
  add("exact Root verifier/check input identities",id(rootV.body).computed_git_blob==="62fdf57da1477c701e5d65f1b806e5453b35a275"&&id(rootC.body).computed_git_blob==="e195516e39075071005ba4ce3ae43c60d8e66c92");
  const reproduced=new Function(rootV.body+";return verifyOriginal279;")()(input);
  add("Root214 output reproduced byte-exactly",reproduced.passed===214&&reproduced.failed===0&&JSON.stringify(reproduced,null,2)+"\n"===rootC.body);
  return {schema:"p196-original279-independent-acceptance-checks-v1",status:checks.every(x=>x.pass)?"PASS_SCOPED_ACTUAL_FIVE_FULL_ENDPOINTS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    actual:{...expected,artifact_id:17928192626,artifact_acquired_by_reviewer:false},scope:{fresh_modules:5,FIRST_replays:5,full_endpoints:5,explicit_arguments:53,retained_modules:10,retained_products:70,fresh_products:35,final_products:105},
    endpoints:endpointRows,recovered_raw_receipts:recovery,raw_current_receipt_bytes:receiptRows.reduce((s,x)=>s+x[2],0),verified_chunk_count:33,
    evidence_boundary:packet.evidence_boundary,reviewer_actions:packet.reviewer_actions,root214_reproduced:true,mathematical_scope:"Five named statements only; no general P196 result or occurrence claim."};
}
