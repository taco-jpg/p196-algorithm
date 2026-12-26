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

/* Source-only author verification of the SAME earlier-growth width bound. */
function verifyActual21134GrowingEarlierWidth(input) {
 "use strict";
 const out=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g," ").trim(),n=(s,t)=>s.split(t).length-1;
 const C=(id,b,detail)=>{if(!b)throw Error(id+": "+detail);out.push({id,status:"PASS",detail});};
 const ident=s=>P196RawDataBytes.rawIdentity(P196RawDataBytes.utf8Encode(s,P196RawDataBytes.LIMITS.logical_record_bytes));
 const R=input.records,E=input.expected;
 const pins={
 source:"3a3ead891724bb7cd2d203883bf46604243e19bf",api:"7488b205c2c8a6a9a0ba9c43e94340efce4ca263",types:"c9b0ed42e6affe1f12cf3e6b8d12a8b61117a6ee",audit:"5e19d13a8995ffa035f9f372805fe2fe9289a43a",inverse:"675a152248e442337c021ba6222ee6bbc7aa5d0b",
 parentSource:"3ec3c6bfdb83fbbf0fa7365d9e5eb399ed69a92a",parentApi:"f75eef37330bd44637d74adfd8d8c8f0b5cf8b52",parentTypes:"92b6f2363f4bdbdd6a63fe4944bce3286cf66202",parentAudit:"70b58e75358597e38eec8bf86598d281d265d244",parentPeer:"dae45a96d5de3070039a0ba3ec55a3d328dd1a17",
 actualFifth:"3753a046b6b026b2977f8872e71f89e8c2dc357c",actualHighCut:"91c21b6357253517894d4d87632ff4f4421277b5",actualBase:"44dd4841e51b088711318cb973336a81a4c92500",genericFifth:"87c5369a17899b931720095896f35c74d5315b80",generic21134:"15e214da28e9a557f919cde2f104b6cb99f9d033",combined:"5517c6799bca8037f4b5fa1befd76761198a623a",growing:"8ade6612d268b071ba56e820982ca01d456c94ab",nongrowing:"2670034f511240240802106ffd2a3dec26328f1d",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",clock:"5207a3b59edc247497c92b80195729de356335ed",tenThirteen:"50864499c100ec0ca70d3ef40dcf54af139a8561",spec239:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"};
 C("record-set",eq(Object.keys(R).sort(),Object.keys(pins).sort()),"Exactly22 full source/evidence records.");
 for(const [k,pin]of Object.entries(pins)){const r=R[k],id=ident(r.content);C("raw-"+k,r.git_blob===pin&&id.computed_git_blob===pin&&id.bytes===r.bytes&&id.sha256===r.sha256,"Full UTF8/Git/SHA identity is exact.");}
 const S=R.source.content,A=JSON.parse(R.api.content),T=JSON.parse(R.types.content),D=R.audit.content,I=JSON.parse(R.inverse.content),PA=JSON.parse(R.parentApi.content),PT=JSON.parse(R.parentTypes.content),H=E.header,PH=E.parent_header;
 const name="actual196_two_eleven_three_four_growing_earlier_width",parentName="actual196_two_eleven_three_four_high_cut_three_incoming_profile",module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourGrowingEarlierWidth";
 C("full10-identity",A.module===module&&A.endpoint===module+"."+name&&A.explicit_argument_count===10&&eq(A.explicit_arguments,["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"])&&eq(E.arguments,A.explicit_arguments),"The public theorem retains the full10 caller.");
 C("full-header-literal",S.includes(H+":= by")&&n(S,H+":= by")===1&&A.full_header===H&&T.full_public_header===H,"The complete public type is literal.");
 C("header-delimiter",H.endsWith(" ")&&A.proof_delimiter===":= by"&&A.header_trailing_space===true&&n(S,H+" := by")===0,"The retained trailing-space boundary is explicit.");
 C("parent-full-header",PA.full_header===PH&&PT.full_public_header===PH&&R.parentSource.content.includes(PH+":= by"),"The unchanged parent3ec3 header is complete.");
 const renamed=PH.replace("theorem "+parentName,"theorem "+name);
 C("sole-result-extension",H===renamed.replace(E.old_inner_type,E.new_inner_type)&&E.new_inner_type===E.old_inner_type.slice(0,-1)+" ∧\n        "+E.guard+")","Only endpoint rename and one inner appended guard change the public type.");
 C("literal-growing-guard",E.guard==="(carry (columnSum u U) U = 1 → 13 ≤ L ∧ 19 ≤ k)"&&A.appended_guard===E.guard&&T.appended_guard===E.guard,"The stronger bounds remain conditional on the SAME actual u's growing clock.");
 const pref=s=>s.slice(s.indexOf("\n"),s.indexOf(" :\n    ∃"));
 C("no-new-caller-premise",pref(H)===pref(PH)&&T.no_new_caller_premise===true,"No additional width, age, canonical row or clock premise.");
 function topAnd(s){const o=[];let p=0,b=0,c=0,start=0;for(let i=0;i<s.length;i++){if(s[i]==="(")p++;else if(s[i]===")")p--;else if(s[i]==="[")b++;else if(s[i]==="]")b--;else if(s[i]==="{")c++;else if(s[i]==="}")c--;else if(s[i]==="∧"&&!p&&!b&&!c){o.push(s.slice(start,i).trim());start=i+1;}if(p<0||b<0||c<0)throw Error("delimiter");}if(p||b||c)throw Error("unclosed delimiter");o.push(s.slice(start).trim());return o;}
 const om="    ∃ (q v : Nat → Nat) (V a b c h : Nat),\n      ";
 const oldOuter=topAnd(PH.slice(PH.indexOf(om)+om.length).trim()),newOuter=topAnd(H.slice(H.indexOf(om)+om.length).trim());
 C("all-thirty-five-outer-facts",oldOuter.length===36&&newOuter.length===36&&eq(oldOuter.slice(0,35),newOuter.slice(0,35))&&oldOuter[35]===E.old_inner_type&&newOuter[35]===E.new_inner_type,"All35 prior fifth-profile facts remain in order, with the SAME inner existential.");
 const im="(∃ (u : Nat → Nat) (U : Nat),\n        ";
 const oi=topAnd(E.old_inner_type.slice(im.length,-1).trim()),ni=topAnd(E.new_inner_type.slice(im.length,-1).trim());
 C("same-u-U-seven-inner-facts",E.old_inner_type.startsWith(im)&&E.new_inner_type.startsWith(im)&&oi.length===7&&ni.length===8&&eq(ni.slice(0,7),oi)&&ni[7]===E.guard,"All seven earlier-edge facts remain; one guarded fact is appended.");
 C("complete-original-profiles",oi[6]===ni[6]&&ni[6].includes("NongrowingTenFourSevenProfile")&&ni[6].includes("GrowingTenFourSevenFiveCellProfile"),"Both complete correlated branches are unchanged.");
 const proof=S.slice(S.indexOf(H)+H.length,S.indexOf("\n#print axioms"));
 C("complete-public-proof",proof===E.proof&&S.includes(E.helper),"Both the full public proof and new private boundary proof are in the literal input.");
 C("single-parent-call",n(proof,parentName)===1&&proof.includes(parentName+"\n      k d L hd hL h0 h1 h2 h3 hHigh"),"The parent is used once on the original full10 inputs.");
 const got=proof.slice(proof.indexOf("obtain ⟨")+8,proof.indexOf("⟩ :=")).split(",").map(x=>x.trim());
 C("all-parent-bindings-obtained",eq(got,E.outer_bindings.concat(["hEarlier"]))&&E.outer_bindings.length===42,"Seven witnesses and35 facts plus the entire previous third-predecessor result are obtained.");
 C("same-inner-witnesses-obtained",proof.includes("obtain ⟨u, U, huCan, huAdm, hUV, huv, hU5, hV5, hCases⟩ := hEarlier"),"The existing u/U are selected from the parent's existential.");
 const ri=proof.lastIndexOf("exact ⟨q, v"),re=proof.indexOf("⟩",ri);
 const returned=proof.slice(ri+7,re).split(",").map(x=>x.trim());
 C("all-old-bindings-returned",eq(returned,E.outer_bindings.concat(E.inner_bindings,["hGrowingWidth"]))&&returned.length===52,"All existing witnesses, joins, facts and both profiles are returned unchanged.");
 C("local-clock-case-analysis",proof.includes("have hGrowingWidth : carry (columnSum u U) U = 1 → 13 ≤ L ∧ 19 ≤ k := by\n    intro hGrow\n    rcases hCases with hNG | hG")&&proof.includes("have hZero := hNG.1\n      omega"),"The old disjunction is only analyzed inside the guarded proof; the NG result is retained globally.");
 C("exact-growing-branch-profile",proof.includes("obtain ⟨hUG, hUVGrow, hUProfile⟩ := hG"),"The genuine growing clock, width relation and entire actual-port profile supply the boundary proof.");
 C("boundary-widths-derived",proof.includes("have hL12eq : L = 12 := by omega\n          have hV11 : V = 11 := by omega\n          have hU10 : U = 10 := by omega"),"The exact U10/V11/L12 boundary follows from existing lower bounds and both SAME width joins.");
 C("deterministic-width-substitution",proof.includes("subst hL12eq\n          subst hV11\n          subst hU10"),"The substitutions name the intended equality proofs.");
 C("existing-v-q-clocks",proof.includes("have hvG : carry (columnSum v 11) 11 = 1 := hclock.2.2.2.1")&&proof.includes("have hqNG : carry (columnSum q 12) 12 = 0 := hclock.2.2.2.2.1"),"The existing clock predicate supplies vG and qNG; neither is assumed anew.");
 C("actual-target-admissibility",proof.includes("NormalizationBridge.canonical_admissible (orbit 196 k) d 12 hd"),"The SAME supplied d gives the target symmetry used at the boundary.");
 C("correlated-fifth-bit-transfer",proof.includes("change carry (columnSum q 12) 7 = e at hqE")&&proof.includes("rw [hqE]\n            exact ht4")&&proof.includes("htLow5.trans hqE.symm"),"The previously retained fifth-target e is replaced only by its actual q carry7 identity.");
 C("entire-real-row-private-application",proof.includes("(columnSum u 10) (columnSum v 11) (columnSum q 12) (columnSum d 12)\n            a b huAdm hvAdm hqAdm htAdm hGrow hvG hqNG\n            huv hvq hqd hUProfile hv4 hvLow5 hvHigh5 hvHigh4 hqLow5\n            htFour htFive hHigh"),"All three full physical joins and actual cuts are passed on the SAME four rows.");
 const helper=E.helper;
 C("boundary-admissible-four-rows",helper.includes("(hU : Admissible 10 u) (hV : Admissible 11 v)")&&helper.includes("(hQ : Admissible 12 q) (hT : Admissible 12 t)"),"The private contradiction uses actual admissible widths10/11/12/12.");
 C("boundary-full-three-joins",helper.includes("(huv : ∀ i, i < 11 → nextColumns u 10 i = v i)")&&helper.includes("(hvq : ∀ i, i < 12 → nextColumns v 11 i = q i)")&&helper.includes("(hqt : ∀ i, i < 12 → nextColumns q 12 i = t i)"),"No scalar-only replacement of the physical edge.");
 C("growing-centre-fields",helper.includes("congrArg (fun xs : List Nat => xs.getD 4 0) hHead")&&helper.includes("congrArg (fun xs : List Nat => xs.getD 5 0) hLow")&&helper.includes("change u 4 = u 5 at hUSym"),"The actual profile gives u4 and low5; even-width symmetry gives u5.");
 C("accepted-even-centre-use",helper.includes("have hUCenter := even_center_overflow u 5 hUG")&&helper.includes("change nextColumns u 10 5 = 2 * ((u 5 + carry u 5) % 10) at hUCenter")&&helper.includes("rw [huv 5 (by decide), hu5, hULow5] at hUCenter"),"The accepted even-centre formula is normalized before the mod10 implication.");
 C("exact-v-emission-normalization",helper.includes("change nextColumns v 11 5 + 10 * (carry v 6 + carry v 7) =\n    v 5 + v 4 + carry v 5 + carry v 6 at hVEmit")&&helper.includes("rw [hvq 5 (by decide), hv5, hV4, hVLow5, hVHigh6, hVHigh7] at hVEmit"),"The growing V11 output equation has exactly the actual delayed cut6/7 atoms.");
 C("q-centre-symmetry",helper.includes("change q 5 = q 6 at hQSym")&&helper.includes("have hq6 : q 6 = 4 := by omega"),"The q12 centre pair is the SAME coefficient4.");
 for(const [tag,row,width,i,next]of[["QRec5","q",12,5,6],["QRec6","q",12,6,7],["TRec5","t",12,5,6],["TRec6","t",12,6,7],["TRec7","t",12,7,8]]){
  C("normalized-recurrence-"+tag,helper.includes("have h"+tag+" := (folded_carry_transition "+row+" "+width+" "+i)&&helper.includes("change carry "+row+" "+next+" = ("+row+" "+i+" + carry "+row+" "+i+") / 10 at h"+tag),"An accepted physical recurrence is rewritten to literal matching indices.");
 }
 C("q-ground-carries",helper.includes("rw [hq5, hQLow5] at hQRec5\n  have hQLow6 : carry q 6 = 0 := hQRec5")&&helper.includes("rw [hq6, hQLow6] at hQRec6\n  have hQLow7 : carry q 7 = 0 := hQRec6"),"Known coefficients and carry values are substituted before exact ground quotient proofs.");
 C("exact-target-emission-normalization",helper.includes("change nextColumns q 12 5 + 10 * (carry q 6 + carry q 7) =\n    2 * q 5 + carry q 5 + carry q 6 at hTEmit")&&helper.includes("rw [hqt 5 (by decide), hq5, hQLow5, hQLow6, hQLow7] at hTEmit"),"The qNG emitted target fifth-interior cell uses the real full join.");
 C("target-correlations",helper.includes("have hT5 : carry t 5 = 0 := hTLow5.trans hQLow7")&&helper.includes("change t 5 = t 6 at hTSym5")&&helper.includes("change t 4 = t 7 at hTSym4"),"The existing fifth-bit relation and actual target symmetry supply both centre-side nines.");
 C("actual-high-cut-contradiction",helper.includes("have hT8 : carry t 8 = 0 := hTRec7\n  omega")&&helper.includes("(hTHigh8 : carry t 8 = 1)"),"The final recurrence contradicts the supplied actual reflected cut at L-4.");
 C("no-postclosed-ground-decide",!/rw \[[^\n]*\]\n\s+(?:decide|rfl)\b/.test(helper),"No redundant bare decide/rfl is appended after a goal-closing ground rewrite.");
 C("same-canonical-age-transport",proof.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&proof.includes("(DecimalQuantitativeMass.decimalLength_of_canonical\n          (orbit 196 k) f W hf).symm.trans\n          (DecimalQuantitativeMass.decimalLength_of_canonical\n            (orbit 196 k) d L hd)")&&proof.includes("simpa only [hWL] using hUpper"),"The accepted numeric width bound is transported to the SAME supplied d/L.");
 C("age-nineteen",proof.includes("have hMass : 2 * L ≤ k+7")&&proof.includes("exact ⟨hL13, by omega⟩")&&2*13-7===19,"Only the exact width inequality supplies the guarded age bound.");
 const f=R.foundation.content;
 for(const sig of [
 "theorem even_center_overflow (q : Nat → Nat) (k : Nat)\n    (hc : carry q (2 * k) = 1) :\n    nextColumns q (2 * k) k = 2 * extended q (2 * k) k := by",
 "theorem next_column_overflow_interior (q : Nat → Nat) (L i : Nat)",
 "theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)",
 "theorem folded_carry_transition (q : Nat → Nat) (L i : Nat)",
 "theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by",
 "theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)"
 ]){C("foundation-"+sig.split(" ")[1],f.includes(sig),"The consumed accepted public law is present in the exact full Foundation source.");}
 C("fixed-two-centre-evaluations",eq(E.fixed_evaluations,[{e:0,u4:7,u5:7,carry_u5:0,v5:14},{e:1,u4:16,u5:16,carry_u5:1,v5:14}])&&E.fixed_evaluations.every(x=>x.u4===7+9*x.e&&x.u5===x.u4&&x.carry_u5===x.e&&2*((x.u5+x.carry_u5)%10)===x.v5),"Only the two stated bit evaluations are checked; no candidate search.");
 const c=E.fixed_chain;
 C("fixed-q-emission",c.q5===c.v5+c.v4+c.vlow5+c.vhigh6-10*(c.vhigh6+c.vhigh7)&&c.q6===c.q5&&c.qlow6===Math.floor((c.q5+c.qlow5)/10)&&c.qlow7===Math.floor((c.q6+c.qlow6)/10),"The single fixed centre chain gives q5=q6=4 and zero carries6/7.");
 C("fixed-target-emission",c.t4===9+c.qlow7&&c.tlow5===c.qlow7&&c.t5===2*c.q5+c.qlow5+c.qlow6-10*(c.qlow6+c.qlow7)&&c.t6===c.t5&&c.t7===c.t4,"The retained correlated bit and emission give target columns4..7 all9.");
 C("fixed-target-carry-chain",c.tlow6===Math.floor((c.t5+c.tlow5)/10)&&c.tlow7===Math.floor((c.t6+c.tlow6)/10)&&c.tlow8===Math.floor((c.t7+c.tlow7)/10)&&c.tlow8===0&&c.required_thigh8===1,"The real carry recurrence reaches0 at the required cut8=1.");
 C("all-support-definitions",eq(A.public_support_definitions,E.support)&&eq(T.public_support_definitions,E.support)&&eq(PA.public_support_definitions,E.support),"All three complete profile definitions are inherited unchanged.");
 const byPin=new Map(Object.values(R).map(x=>[x.git_blob,x.content]));
 for(const s of E.support)C("support-"+s.name.split(".").pop(),byPin.get(s.source)?.includes(s.full_definition),"The exact full predicate body is supplied by its original source.");
 C("ordinary-source-boundary",n(S,"\nprivate theorem ")===1&&n(S,"\ntheorem ")===1&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(S),"One new ordinary private boundary proof and one full10 public consequence.");
 C("same-options",eq([...S.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),E.options)&&eq([...D.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),E.options),"All original source/audit options remain unchanged.");
 C("complete-full10-imported-audit",n(D,H.replace("theorem "+name,"example")+":= by")===1&&D.includes("exact "+A.endpoint+"\n    "+E.arguments.join(" "))&&n(D,"#print axioms "+A.endpoint)===1,"The imported audit repeats the complete guarded result and all ten inputs.");
 C("source-axiom-request",n(S,"#print axioms "+name)===1,"The one public endpoint has an explicit axiom request.");
 const imports=s=>[...s.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]);
 C("exact-thirteen-source-union",E.closure.length===13&&eq(A.source_import_closure,E.closure)&&new Set(E.closure.map(x=>x.module)).size===13,"One new module extends the exact parent12 closure.");
 const mm=new Map(E.closure.map(x=>[x.module,x]));
 for(const row of E.closure)C("imports-"+row.module.split(".").pop(),eq(imports(byPin.get(row.source)||""),row.imports)&&row.imports.every(x=>x==="Std"||mm.has(x)),"Every literal source import is resolved.");
 const seen=new Set(),active=new Set();function visit(m){if(m==="Std"||seen.has(m))return;if(active.has(m))throw Error("cycle");active.add(m);for(const k of mm.get(m).imports)visit(k);active.delete(m);seen.add(m);}visit(module);
 C("complete-reachable-DAG",seen.size===13,"Every recorded source is reachable from the new target; no unrelated module is added.");
 const spec=JSON.parse(R.spec239.content),ak=E.closure.filter(x=>x.accepted_key);
 C("only-three-old-accepted-keys",ak.length===3&&ak.every(x=>spec.all_parent_keys[x.module]===x.accepted_key),"Only historical Foundation/Clock/TenThirteen authority is retained.");
 const pp=JSON.parse(R.parentPeer.content);
 C("parent-independent94",pp.source===R.parentSource.git_blob&&pp.independent_check_count===94&&pp.status==="PASS_SOURCE_ONLY_NATIVE_PENDING","The parent wrapper's completed independent source peer is preserved.");
 C("new-native-authority-null",A.native===null&&A.base===null&&A.run===null&&A.accepted_key===null&&T.native===null,"The new source has no invented runtime acceptance.");
 C("inverse-counts",I.files.length===4&&I.file_stage_count===4&&I.header_stage_count===2&&I.total_stage_count===6&&I.total_position_count===6,"Four whole creations plus two exact header edits.");
 const fp=new Set([R.source.git_blob,R.api.git_blob,R.types.git_blob,R.audit.git_blob]);
 for(const file of I.files){
  C("inverse-identities-"+file.path.split("/").pop(),file.before===""&&ident(file.before).computed_git_blob===file.before_git_blob&&ident(file.after).computed_git_blob===file.after_git_blob&&fp.has(file.after_git_blob)&&byPin.get(file.after_git_blob)===file.after,"Complete source text and pre/post identities match.");
  let x=file.before;for(const s of file.stages){if(x.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("file forward");x=x.slice(0,s.position)+s.insert+x.slice(s.position+s.remove.length);}const forward=x===file.after;
  for(const s of [...file.stages].reverse()){if(x.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("file reverse");x=x.slice(0,s.position)+s.remove+x.slice(s.position+s.insert.length);}
  C("inverse-pair-"+file.path.split("/").pop(),forward&&x===file.before&&file.stages.length===1,"Both complete directions are exact.");
 }
 let x=I.public_header.before;
 for(const s of I.public_header.stages){if(x.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("header forward");x=x.slice(0,s.position)+s.insert+x.slice(s.position+s.remove.length);}
 C("header-forward",x===H&&I.public_header.before===PH,"The public type changes only by rename and one guard insertion.");
 for(const s of [...I.public_header.stages].reverse()){if(x.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("header reverse");x=x.slice(0,s.position)+s.remove+x.slice(s.position+s.insert.length);}
 C("header-reverse",x===PH&&I.public_header.stages.length===2&&I.unchanged_parent_source===R.parentSource.git_blob,"The inverse returns the entire original parent type.");
 C("coordination-record",input.coordination.issue===505&&input.coordination.comment_id===8096632813&&input.coordination.bounded_comment_count===127,"The precise assigned source direction was announced before authoring.");
 C("no-extra-execution",Object.values(input.operations).every(x=>x===0)&&I.native===null&&I.frozen_native5_changes===0,"No native, controller, original intake, ref, orbit/candidate search or frozen-native5 change.");
 return {schema:"p196-actual21134-growing-earlier-width-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",check_count:out.length,checks:out,source:R.source.git_blob,full_arguments:10,retained_outer_witnesses:7,retained_outer_facts:35,retained_inner_witnesses:2,retained_inner_facts:7,total_inner_facts:8,new_guard:E.guard,source_closure:13,complete_creation_pairs:4,header_stages:2,fixed_centre_evaluations:2,fixed_carry_chains:1,new_candidate_enumeration:0,operations:input.operations,native:null};
}
