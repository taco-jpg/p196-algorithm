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


function verifyPrecedingDataDiagnostic(input) {
  const U=P196RawDataBytes, checks=[];
  const identity=t=>U.rawIdentity(U.utf8Encode(t));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,detail)=>{if(!ok)throw new Error(name+": "+JSON.stringify(detail));checks.push({name,status:"PASS",detail:detail??null});};
  const records=input.records;
  const expected={
    original:"0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b",
    geometry:"ea4012b96675e27403b6cdb61553cc9f2f7bcc42",
    baseline:"acb0108522ebaf3535c37e67cfef29a1b4128aa7",
    candidate:"830e546be17afc4e0dc810fffdbba554b4f5e333",
    stage241:"4ec2458ed262c0190eda3329b1fd75d19639f67f",
    evidence249:"7c9851c53742940313ce55d0271d5f1586d89fae",
    report249:"ccd65b4a2cfd7399453ba5cc4c2ffa1f1e86074e",
    manifest249:"8ec9cce292676b208604e3c319c159922154756e",
    inverse:"572ebf08c591f1fb12051734be19bed6da606a88",
    selection:"b623118abb3402cf6bfca57705a675f86bf3bcb4",
    statement:"ebb166739f0a3e5deb5c76f58c80d22a41254871",
    contract:"c09216b1f33b3a67ae54da9aabd6af0485c20d78"
  };
  check("input_schema",input.schema==="p196-fiverow-preceding-data-author-input-v1");
  for(const [name,sha] of Object.entries(expected)){
    const r=records[name],actual=identity(r.content);
    check("exact_blob_"+name,r.git_blob===sha&&actual.computed_git_blob===sha&&actual.bytes===r.bytes&&actual.sha256===r.sha256,{git_blob:sha,bytes:actual.bytes});
  }
  const orig=records.original.content,geometry=records.geometry.content,base=records.baseline.content,cur=records.candidate.content;
  const evidence=JSON.parse(records.evidence249.content),report=JSON.parse(records.report249.content),parentManifest=JSON.parse(records.manifest249.content);
  const inv=JSON.parse(records.inverse.content),sel=JSON.parse(records.selection.content),contract=JSON.parse(records.contract.content);
  const declCache=new Map();
  const decls=t=>{if(declCache.has(t))return declCache.get(t);const value=[...t.matchAll(/^(?:(private|protected|noncomputable)\s+)?(def|abbrev|theorem|lemma|instance|inductive|structure)\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({modifier:m[1]??null,kind:m[2],name:m[3],offset:m.index}));declCache.set(t,value);return value;};
  const declText=(t,name)=>{
    const dd=decls(t),i=dd.findIndex(x=>x.name===name);if(i<0)throw Error("missing declaration "+name);
    return t.slice(dd[i].offset,i+1<dd.length?dd[i+1].offset:t.length).split(/\n(?:\/--|\/-!|#check|#print|end\b|namespace\b)/)[0].trimEnd()+"\n";
  };
  const count=(t,needle)=>t.split(needle).length-1;
  check("actual249_two_successful_cases",evidence.cases.length===2&&evidence.cases.every(c=>c.returncode===0)&&report.cases.length===2&&report.cases.every(c=>c.returncode===0&&c.lean_exit_zero&&!c.wall_timeout));
  check("actual249_source_bindings",evidence.cases[0].source.computed_git_blob===expected.baseline&&evidence.cases[1].source.computed_git_blob==="2cae396564280dd4db310df50b2361b55e9dfa47");
  check("actual249_not_a_full_certificate_acceptance",evidence.eager_repair_established===false&&evidence.full_certificate_accepted===false&&evidence.new_accepted_P196_endpoints===0&&report.theorem_acceptance===false&&report.global_p196_acceptance===false);
  check("actual249_safe_cleanup",report.cases.every(c=>c.cleanup.parent_reaped&&c.cleanup.group_absent&&!c.cleanup.residual_group_after_leader_exit&&!c.exception&&c.unexpected_output_paths.length===0));
  check("actual249_no_source_mutation",report.cases.every(c=>same(c.source_before,c.source_after)));
  check("actual249_recorded_axioms",same(evidence.observed_axioms,["propext","Quot.sound"]));
  check("actual249_recorded_resource_limits",report.cases.every(c=>c.limits.cpu_seconds===70&&c.limits.wall_seconds===90&&c.limits.virtual_memory_bytes===8589934592&&c.limits.threads_argument==="-j1"&&c.limits.stack_changed===false&&same(c.limits.stack_soft_hard,[16777216,-1])));
  const errs=[...records.stage241.content.matchAll(/^error: .*ZeroGapNineFifteenFiveRowCertificates\.lean:(\d+):(\d+): (.*)$/gm)];
  check("actual241_first_saved_failure",errs.length>0&&errs[0][1]==="35032"&&errs[0][2]==="105"&&errs[0][3].includes("the elaborator is able to reduce")&&errs[0][3].includes("kernel is not able to"));
  check("actual241_earlier_endpoint_messages",["prefix_one_ok","prefix_two_ok","prefix_three_ok","enter_nine_ok","nine_closed_ok","tail_1_ok"].every(n=>records.stage241.content.indexOf("."+n+" :")>=0&&records.stage241.content.indexOf("."+n+" :")<errs[0].index));
  check("actual241_saved_cli_no_explicit_kernel_override",contract.actual241_cli_trace.includes("-R ./././.")&&contract.actual241_cli_trace.includes("--json")&&!/ -D/.test(contract.actual241_cli_trace));
  const start=orig.indexOf("private def cut1_root"),end=orig.indexOf("private theorem prefix_one_");
  const oldStart=base.indexOf("private def afterTail2_rootLLLLLLL"),oldEnd=base.indexOf("private theorem tail_2_afterTail1_rootLRLLRLLRL_ok");
  const originalData=orig.slice(start,end),oldData=base.slice(oldStart,oldEnd);
  check("source_interval_bounds",start>=0&&end>start&&oldStart>=0&&oldEnd>oldStart&&start===sel.selection.original_character_start&&end===sel.selection.original_character_end&&oldStart===sel.selection.baseline_character_start&&oldEnd===sel.selection.baseline_character_end);
  check("literal_data_block_identity",same(identity(originalData),sel.selection.inserted_identity)&&same(identity(oldData),sel.selection.removed_identity));
  const dataDecls=decls(originalData),baseDataDecls=decls(oldData);
  check("all_original_data_is_definitions",dataDecls.length===2958&&dataDecls.every(x=>x.kind==="def"));
  check("original_private_data_count",dataDecls.filter(x=>x.modifier==="private").length===2947);
  check("original_public_alias_count",dataDecls.filter(x=>!x.modifier).length===11);
  check("original_public_alias_names",same(dataDecls.filter(x=>!x.modifier).map(x=>x.name),["cut1","cut2","cut3","cut4","stableNine","afterTail1","afterTail2","afterTail3","afterTail4","afterTail5","afterTail6"]));
  check("baseline_subset_count",baseDataDecls.length===257&&baseDataDecls.every(x=>dataDecls.some(y=>x.name===y.name)));
  check("complete_ordered_selection_map",same(dataDecls.map(x=>x.name),sel.ordered_data_names)&&new Set(sel.ordered_data_names).size===2958);
  let topological=true;const seen=new Set();
  for(let i=0;i<dataDecls.length;i++){
    const d=dataDecls[i],body=originalData.slice(d.offset,i+1<dataDecls.length?dataDecls[i+1].offset:originalData.length).split(":=")[1]?.split(/\n#check/)[0]??"";
    for(const m of body.matchAll(/\b(?:cut[1-4]|stableNine|afterTail[1-6])(?:_root[LR]*)?\b/g))if(!seen.has(m[0]))topological=false;
    seen.add(d.name);
  }
  check("data_references_precede_uses",topological);
  check("only_saved_original_data_inserted",cur===base.slice(0,oldStart)+originalData+base.slice(oldEnd));
  check("prefix_engine_and_numerical_geometry_unchanged",cur.slice(0,oldStart)===base.slice(0,oldStart));
  check("whole_private_proof_public_alias_suffix_unchanged",cur.slice(oldStart+originalData.length)===base.slice(oldEnd));
  check("original_engine_literal",base.slice(base.indexOf("inductive StateTree"),oldStart)===orig.slice(orig.indexOf("inductive StateTree"),start));
  const numericNames=["FiveState","fiveQ","fiveA","fiveB","fiveP","nextFive","ValidFiveCell","validFiveCellDecidable","CenterCompatible","centerCompatibleDecidable"];
  check("ten_geometry_declarations_literal",numericNames.every(n=>declText(geometry,n)===declText(cur,n)),numericNames);
  check("geometry_original_imports_retained_as_qualification",geometry.startsWith("import P196.Foundations.LychrelDigitSums\nimport P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne\n")&&contract.imported_geometry_environment_preserved===false);
  const privateName="tail_2_afterTail1_rootLRLLRLLRL_ok";
  check("failed_private_theorem_literal",declText(orig,privateName)===declText(base,privateName)&&declText(base,privateName)===declText(cur,privateName));
  check("failed_source_tree_literal",declText(orig,"afterTail1_rootLRLLRLLRL")===declText(base,"afterTail1_rootLRLLRLLRL")&&declText(base,"afterTail1_rootLRLLRLLRL")===declText(cur,"afterTail1_rootLRLLRLLRL"));
  const tail2Names=dataDecls.filter(x=>/^afterTail2(?:_root[LR]*)?$/.test(x.name)).map(x=>x.name);
  check("entire_afterTail2_target_unchanged",tail2Names.length===256&&tail2Names.every(n=>declText(orig,n)===declText(base,n)&&declText(base,n)===declText(cur,n)));
  check("same_four_cell_checks",count(declText(cur,privateName),"by apply cellCheck_from_columns afterTail2 17 keepAll")===4&&count(declText(cur,privateName),"decide +kernel")===4);
  check("public_closed_alias_identical",declText(base,"diagnostic_complete_first_failing_node")===declText(cur,"diagnostic_complete_first_failing_node"));
  const stmtStart=cur.indexOf("theorem diagnostic_complete_first_failing_node :"),stmtEnd=cur.indexOf(" := by",stmtStart);
  check("full_closed_public_statement",cur.slice(stmtStart,stmtEnd)+"\n"===records.statement.content&&sel.full_public_statement+"\n"===records.statement.content&&sel.explicit_argument_count===0);
  check("same_axiom_print",cur.endsWith("#print axioms diagnostic_complete_first_failing_node\nend P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates\n"));
  const oldFail=orig.indexOf("private theorem "+privateName);
  const preceding=decls(orig.slice(end,oldFail)).filter(x=>x.kind==="theorem");
  check("no_earlier_certificate_proof_replay",preceding.length===2317&&preceding.every(x=>!decls(cur).some(y=>y.name===x.name)));
  check("six_theorems_only",same(decls(cur).filter(x=>x.kind==="theorem").map(x=>x.name),["allStates_of_contains","checked_transfer","allStates_node_intro","cellCheck_from_columns",privateName,"diagnostic_complete_first_failing_node"]));
  check("original_pre_failure_declaration_count",decls(orig.slice(0,oldFail)).length===5292);
  check("candidate_declaration_count",decls(cur).length===2987);
  check("end_of_original_data_marker",originalData.endsWith("#check afterTail6\n\n")&&count(cur,"#check afterTail6")===1);
  check("single_std_import",same([...cur.matchAll(/^import (.*)$/gm)].map(m=>m[1]),["Std"]));
  check("exact_source_options",same(cur.match(/^set_option .+$/gm),base.match(/^set_option .+$/gm))&&same(orig.match(/^set_option .+$/gm),cur.match(/^set_option .+$/gm).slice(2)));
  check("no_new_source_escape",!/\b(?:sorry|admit|axiom|unsafe|elab|native_decide)\b|#eval|#reduce/.test(cur));
  check("eager_key_algorithm_not_added",!cur.includes("containsKey")&&!cur.includes("eagerKey")&&declText(cur,"contains")===declText(orig,"contains")&&declText(cur,"stateKey")===declText(orig,"stateKey"));
  check("bounded_source_size",records.candidate.bytes===915899&&records.candidate.bytes<8388608);
  check("one_inverse_pair_one_stage_one_position",inv.pairs.length===1&&inv.stage_count===1&&inv.position_count===1&&inv.pairs[0].stages.length===1);
  const pair=inv.pairs[0],stage=pair.stages[0];
  check("inverse_full_file_literals",pair.baseline_text===base&&pair.selected_text===cur);
  check("inverse_source_intervals",stage.character_offset===oldStart&&stage.from===oldData&&stage.to===originalData&&stage.source_selection.character_start===start&&stage.source_selection.character_end===end);
  check("inverse_unique_literal_position",count(base,stage.from)===1&&count(cur,stage.to)===1);
  check("whole_forward_exact",base.replace(stage.from,stage.to)===cur&&inv.whole_forward_exact===true);
  check("whole_inverse_exact",cur.replace(stage.to,stage.from)===base&&inv.whole_inverse_exact===true);
  check("inverse_binding_identities",pair.baseline_source.git_blob===expected.baseline&&pair.selected_source.git_blob===expected.candidate&&same(stage.from_identity,identity(oldData))&&same(stage.to_identity,identity(originalData)));
  check("one_case_not_an_eager_pair",contract.case_count===1&&contract.eager_case_included===false);
  check("same_bounded_limits",contract.limits.source_cpu_seconds===parentManifest.limits.source_cpu_seconds&&contract.limits.source_wall_seconds===parentManifest.limits.source_wall_seconds&&contract.limits.virtual_memory_bytes===parentManifest.limits.virtual_memory_bytes&&contract.limits.cleanup_wall_seconds===parentManifest.limits.cleanup_wall_seconds&&contract.limits.threads===1&&contract.limits.stack==="UNCHANGED_DEFAULT");
  check("exact_module_relative_path",contract.module_relative_path===parentManifest.module_relative_path);
  check("no_output_or_override_flags",same(contract.proposed_command,["elan","run","leanprover/lean4:v4.19.0","lean","-j1","--root=<owned-case-directory>","<owned-case-directory>/P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.lean"])&&contract.output_objects_requested===false&&contract.unsupported_flags.length===0);
  check("runtime_authority_remains_null",contract.activation===null&&contract.native_receipt===null&&contract.status==="SOURCE_ONLY_UNCOMPILED");
  check("no_requested_provider_or_old_proof_work",contract.provider_requests===0&&contract.accepted_proof_replays===0&&contract.prior_certificate_proofs_executed===0&&contract.imported_object_requests.length===0&&contract.graph_enumerations===0);
  check("original_public_project_results_unchanged",contract.public_project_theorem_changed===false&&sel.public_project_result_not_claimed===true);
  check("explicit_inference_boundary",contract.inference_boundary.includes("not establish full-module compilation")&&contract.inference_boundary.includes("Earlier certificate proof computations")&&contract.inference_boundary.includes("actual imported Geometry environment"));
  return {schema:"p196-fiverow-preceding-data-author-checks-v1",status:"SOURCE_ONLY_ALL_CHECKS_PASSED",check_count:checks.length,checks,source:identity(cur),source_pairs:1,source_stages:1,source_positions:1,data_definitions:2958,earlier_certificate_proofs_omitted:2317,lean_execution:false,python_execution:false,provider_acquisition:false,ref_mutation:false,graph_enumeration:false,full_certificate_acceptance:false};
}
