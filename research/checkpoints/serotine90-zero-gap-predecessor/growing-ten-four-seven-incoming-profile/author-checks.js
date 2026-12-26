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


function verifyGrowing1047Source(input) {
  const U=P196RawDataBytes,checks=[];
  const check=(name,ok,detail=null)=>{if(!ok)throw new Error("FAIL: "+name);checks.push({name,status:"PASS",detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=(s)=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count=(s,n)=>s.split(n).length-1;
  const imports=(s)=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  const opts=(s)=>[...s.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]);
  const names=(s)=>[...s.matchAll(/\(([A-Za-z][A-Za-z0-9_ ]*)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<0)throw new Error("missing declaration");return s.slice(a,b);};
  const pins={"source":"8ade6612d268b071ba56e820982ca01d456c94ab","api":"6b2b21d1db70f166c301530f3f8cf0bf3c6c25e1","types":"770b86d2e73cc64a57903beed712bd8a5bf1a989","audit":"e2ba8a0a172536cc4162f76c21d0c87edfb57d29","inverse":"a9d0d4c8d7a3bf6070e13537a9cd7be4d73057ca","accepted_supplier":"50864499c100ec0ca70d3ef40dcf54af139a8561","foundation":"8a865176625283648a8a20dd2411ed77670eb0a2","held_outer_ten":"f04e9e2f4765d95b7999527cb6730768a964c6d7","held_clock":"5207a3b59edc247497c92b80195729de356335ed","accepted239_spec":"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"};
  check("ten complete literal input records",eq(Object.keys(input.records).sort(),Object.keys(pins).sort()));
  for(const [key,pin] of Object.entries(pins)){const r=input.records[key],z=id(r.content);check("exact raw identity "+key,r.git_blob===pin&&z.computed_git_blob===pin&&z.bytes===r.bytes&&z.sha256===r.sha256,{git_blob:pin,bytes:z.bytes});}
  const R=input.records,s=R.source.content,audit=R.audit.content,foundation=R.foundation.content,supplier=R.accepted_supplier.content;
  const api=JSON.parse(R.api.content),types=JSON.parse(R.types.content),inverse=JSON.parse(R.inverse.content),spec=JSON.parse(R.accepted239_spec.content);
  const endpoint="growing_ten_four_seven_incoming_profile",module="P196.Actual196NongrowthAdjacency.ZeroGapGrowingTenFourSevenIncomingProfile";
  const h=header(s,endpoint),premises=h.slice(0,h.indexOf(" :\n    3 ≤ U"));
  check("full15 explicit caller",eq(names(premises),input.expected_arguments)&&input.expected_arguments.length===15&&api.explicit_argument_count===15&&types.argument_count===15);
  check("complete public source API/type match",h===api.full_header&&h===types.full_public_header&&api.source===pins.source&&api.source_bytes===R.source.bytes);
  check("explicit exact trailing-space delimiter",h.endsWith(" ")&&count(s,h+":= by")===1&&count(s,h+" := by")===0&&api.header_trailing_space===true&&api.proof_delimiter===":= by");
  check("full imported example with all15 arguments",count(audit,h.replace("theorem "+endpoint,"example")+":= by")===1&&audit.includes("  exact "+module+"."+endpoint+"\n    "+input.expected_arguments.join(" ")));
  check("source and audit axiom-print declarations",s.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+module+"."+endpoint));
  check("sole accepted508 module import",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenIncomingProfiles"])&&eq(imports(audit),[module]));
  check("ordinary four options unchanged from accepted supplier",eq(opts(s),opts(supplier))&&eq(opts(audit),opts(supplier))&&opts(s).length===4);
  check("one public theorem and no copied private helper",count(s,"\ntheorem ")===1&&!/^private (theorem|def) /m.test(s)&&!/^def /m.test(s)&&api.proof_scope.private_copied_declarations===0);
  check("no admitted or metaprogrammed proof",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab)\b/.test(s));
  check("admissible input retained",premises.includes("(hu : Admissible U u)")&&api.physical_scope.input==="same admissible u/U");
  check("exact physical width and full target relation",premises.includes("(hWidth : nextWidth u U = T)")&&premises.includes("(hEdge : ∀ i, i < T → nextColumns u U i = t i)")&&types.full_physical_edge_premise==="∀ i, i < T → nextColumns u U i = t i");
  check("growing clock and both actual bit bounds explicit",premises.includes("(hG : carry u U = 1)")&&premises.includes("(ha : a ≤ 1) (hb : b ≤ 1)"));
  check("all three SAME target coefficients exact",premises.includes("(h0 : t 0 = 10)")&&premises.includes("(h1 : t 1 = 4+9*a)")&&premises.includes("(h2 : t 2 = 7+9*b)"));
  check("no caller width lower bound or actual age/ancestor",!/\((hU|hT|hW|hk|hAge)\s*:/.test(premises)&&!premises.includes("Canonical")&&!premises.includes("orbit")&&types.no_caller_width_lower_bound&&types.no_actual_orbit_or_ancestor_premise);
  check("growth-width equality derived from actual hWidth",s.includes("have hUT : U+1 = T := by\n    simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hWidth"));
  check("target outputs arise from exact full edge",s.includes("(hEdge 0 (by omega)).trans h0")&&s.includes("(hEdge 1 (by omega)).trans h1")&&s.includes("(hEdge 2 (by omega)).trans h2"));
  const supplierName="growing_outer_ten_second_le_nine",sh=header(supplier,supplierName);
  check("reused existing public full5 bound",sh===api.reused_public_supplier.full_header&&eq(names(sh.slice(0,sh.indexOf(" :\n    nextColumns"))),input.expected_reused_supplier_arguments)&&input.expected_reused_supplier_arguments.length===5);
  check("public second-column bound invoked exactly once",count(s,"    growing_outer_ten_second_le_nine u U hu hG hOut0")===1&&api.proof_scope.public_supplier_calls===1);
  check("actual239 source and accepted key pinned",spec.original_eighteen_source_blobs[api.reused_public_supplier.module]===pins.accepted_supplier&&spec.all_parent_keys[api.reused_public_supplier.module]===api.reused_public_supplier.accepted_key&&api.reused_public_supplier.accepted_key==="ad477591c45d3bb3e094606c42869bc642cac3eaa9895ada865d65e0f0483d61");
  check("no current object read or fabricated ledger insertion",api.reused_public_supplier.current_product_read===false&&api.reused_public_supplier.current_ledger_insertion===false);
  check("public outer identity exact",foundation.includes("theorem next_column_overflow_outer (q : Nat → Nat) (L : Nat)\n    (hL : 0 < L) (hc : carry q L = 1) :\n    nextColumns q L 0 + 10 * carry q 1 = q 0 + 1 := by")&&s.includes("next_column_overflow_outer u U hUpos hG"));
  check("actual low1 bounded before outer Omega",s.indexOf("have hl1Bound : carry u 1 ≤ 1")<s.indexOf("have hu0 : u 0 = 9 := by omega")&&s.includes("have hl1 : carry u 1 = 0 := by omega"));
  check("actual reflected1 equation and bound normalized",s.includes("have hBack0 : 1 = (u 0 + carry u (U-1)) / 10")&&s.includes("rw [hu0] at hBack0")&&s.includes("have hr1 : carry u (U-1) = 1 := by omega"));
  check("source width1 excluded before interior1",s.includes("by_cases hOne : U = 1")&&s.includes("have hTopOne : carry u 1 = 1")&&s.indexOf("have hU2 : 2 ≤ U")<s.indexOf("have hStep1 :="));
  check("a=0 from reused second bound",s.includes("have hSecondBound :=\n    growing_outer_ten_second_le_nine")&&s.includes("have ha0 : a = 0 := by omega")&&s.includes("simpa only [ha0, Nat.mul_zero, Nat.add_zero] using hOut1"));
  check("public growing interior identity exact",foundation.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i + 1)) =\n      q i + q (i - 1) + carry q i + carry q (L - i) := by"));
  check("interior1 concrete forward/high indices",s.includes("change nextColumns u U 1 + 10 * (carry u 2 + carry u (U-1+1)) =")&&s.includes("have hIndexTop : U-1+1 = U := by omega")&&s.includes("rw [hOut1Four, hIndexTop, hG, hu0, hl1, hr1] at hStep1"));
  check("backward1 actual cut U-2 normalized",s.includes("have hIndex2 : U-1-1 = U-2 := by omega")&&s.includes("rw [hIndex2, hr1] at hBack1")&&s.includes("have hr2Bound : carry u (U-2) ≤ 1"));
  check("input1=14 and actual low2=1",s.includes("have hu1 : u 1 = 14 := by omega")&&s.includes("have hl2 : carry u 2 = 1 := by\n    change (u 1 + carry u 1) / 10 = 1\n    rw [hu1, hl1]"));
  check("no redundant decide after ground quotient rewrite",!s.includes("decide")&&!s.includes("native_decide"));
  check("source width2 excluded by same-row symmetry",s.includes("by_cases hTwo : U = 2")&&s.includes("simpa only [Nat.sub_zero] using hu.2.2.2.1 0 hUpos")&&s.includes("have hImpossible : (9 : Nat) = 14"));
  check("input2 and its bound occur only after U>=3",s.indexOf("have hU3 : 3 ≤ U")<s.indexOf("have hOut2 :")&&s.indexOf("have hU3 : 3 ≤ U")<s.indexOf("have hu2Bound :"));
  check("actual low3 and reflected3 bounds explicit",s.includes("have hl3Bound : carry u 3 ≤ 1")&&s.includes("have hr3Bound : carry u (U-3) ≤ 1"));
  check("actual low3 recurrence normalized with low2",s.includes("have hLow3 : carry u 3 = (u 2 + 1) / 10 := by\n    change (u 2 + carry u 2) / 10 = (u 2 + 1) / 10\n    rw [hl2]"));
  check("backward2 actual cut U-3 normalized",s.includes("change carry u (U-2) = (u 2 + carry u (U-1-2)) / 10 at hBack2")&&s.includes("have hIndex3 : U-1-2 = U-3 := by omega")&&s.includes("rw [hIndex3] at hBack2"));
  check("interior2 exact3 and preceding high-cut atoms",s.includes("change nextColumns u U 2 + 10 * (carry u 3 + carry u (U-2+1)) =")&&s.includes("have hIndexPrevious : U-2+1 = U-1 := by omega")&&s.includes("rw [hOut2, hIndexPrevious, hu1, hl2, hr1] at hStep2"));
  check("b=0 uses only the two actual low3 bit cases",s.includes("have hCases : carry u 3 = 0 ∨ carry u 3 = 1 := by omega")&&count(s,"at hStep2 hLow3")===2&&s.includes("have hb0 : b = 0 := by"));
  check("third source keeps actual reflected2 correlation",s.includes("u 2 = 2+9*carry u (U-2) ∧ carry u 3 = carry u (U-2)")&&s.includes("have hCases : carry u (U-2) = 0 ∨ carry u (U-2) = 1 := by omega")&&count(s,"at hStep2 hBack2")===2);
  check("port witness is the actual carry not an arbitrary guess",s.includes("carry u (U-2), hr2Bound, hThird.1, ?_, ?_")&&api.conclusions.actual_port==="r = carry u (U-2)");
  check("full actual low/high arrays retained",h.includes("[carry u 0, carry u 1, carry u 2, carry u 3] = [0, 0, 1, r]")&&h.includes("[carry u U, carry u (U-1), carry u (U-2)] = [1, 1, r]")&&s.includes("simp only [hl0, hl1, hl2, hThird.2]")&&s.includes("simp only [hG, hr1]"));
  check("all claimed widths and input/family facts returned",s.includes("refine ⟨hU3, by omega, ha0, hb0, hu0, hu1,")&&types.outer_nonexistential_fact_count===6&&types.port_fact_count===4);
  check("narrow three-coefficient scope does not assume later columns",!premises.includes("t 3")&&!premises.includes("t 4")&&api.conclusions.necessary_only&&api.conclusions.realizability_claim===false);
  const recordKeys=["source","accepted_supplier","foundation"];
  check("minimal three-source import closure",api.source_import_closure.length===3&&eq(api.source_import_closure.map(x=>x.source),recordKeys.map(k=>pins[k])));
  for(let i=0;i<3;i++)check("exact declared imports "+recordKeys[i],eq(imports(R[recordKeys[i]].content),api.source_import_closure[i].imports));
  check("bounded duplicate check and partial reuse recorded",api.held_supplier_check.exact_combined_supplier_found===false&&api.held_supplier_check.exhaustive_repository_absence_claim===false&&["accepted_supplier","foundation","held_outer_ten","held_clock"].every(k=>!R[k].content.includes("theorem "+endpoint)));
  check("root diagnostic not promoted to a formal theorem",api.proof_scope.diagnostic_used_as_proof===false&&api.proof_scope.diagnostic_reexecuted===false&&api.proof_scope.new_candidate_enumeration===0);
  let n=0;const selected=["source","api","types","audit"];
  for(let i=0;i<4;i++){const f=inverse.files[i];let forward=f.before;for(const st of f.stages){if(forward.slice(st.position,st.position+st.remove.length)!==st.remove)throw new Error("forward span");forward=forward.slice(0,st.position)+st.insert+forward.slice(st.position+st.remove.length);n++;}let backward=f.after;for(const st of [...f.stages].reverse()){if(backward.slice(st.position,st.position+st.insert.length)!==st.insert)throw new Error("inverse span");backward=backward.slice(0,st.position)+st.remove+backward.slice(st.position+st.insert.length);}check("full creation/inverse "+selected[i],f.before===""&&forward===f.after&&backward===f.before&&f.after===R[selected[i]].content&&id(f.before).computed_git_blob===f.before_git_blob&&id(f.after).computed_git_blob===f.after_git_blob);}
  check("four files four stages four positions",inverse.file_count===4&&inverse.stage_count===4&&inverse.position_count===4&&n===4);
  check("all current authority fields null",["native","base","run","accepted_key"].every(k=>api[k]===null)&&types.native===null&&inverse.native===null);
  check("zero runtime/provider/ref/census/frozen-scope changes",Object.values(input.operations).every(x=>x===0)&&eq(api.operations,input.operations)&&inverse.parent_module_mutations===0&&inverse.provider_acquisitions===0&&inverse.ref_changes===0);
  return {schema:"p196-growing1047-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,source:pins.source,full_arguments:15,actual_physical_edge:true,reused_public_supplier:api.reused_public_supplier.endpoint,source_closure_count:3,complete_files:4,complete_stages:4,operations:input.operations,native:null};
}

