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


function reviewFullDataDiagnosticHost(I) {
  const U=P196RawDataBytes, checks=[];
  const id=s=>U.rawIdentity(U.utf8Encode(s));
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const check=(name,ok,detail)=>{if(!ok)throw Error(name+": "+JSON.stringify(detail));checks.push({name,status:"PASS",detail:detail??null});};
  const files=I.files, c=files.controller,w=files.workflow,m=JSON.parse(files.manifest),a=JSON.parse(files.activation),j=JSON.parse(files.inverse);
  const expectedPins={
    controller:"3cf9f6392f34509295ae7b07f5d04f762f222a12",manifest:"eccc8e822eea4f6000325fd952c3725de65aca13",
    workflow:"5a985d8f4a4f805a199cc64fa1840cc9cd69a78d",activation:"144ee364011375b40e81231c683d3efb17b716fe",
    inverse:"d93750a6775861a4b80c67a35656ded670429b52",author_verifier:"603d45759044654d005ba03ce16c7da48b2c0aae",
    author_input:"1c1556a4a86ea71b5b22557205c778179df1f2dd",author_result:"633c5ca66a5681d75340013ed2583f4442dec6b5"
  };
  for(const [key,sha] of Object.entries(expectedPins))check("exact_fetched_"+key,id(files[key]).computed_git_blob===sha);
  const f=Object.fromEntries(j.files.map(x=>[x.path,x]));
  const oldPins={"diagnose.py":"e5c24cd10422f77edeeb47627b1fc95c410508a9","workflow.yml":"c954e1c663d1e4a71f4b030d8c111f3fb1654985","manifest.json":"8ec9cce292676b208604e3c319c159922154756e","activation.json":"d828354404089bb3982a949bbc26974bc1a6cc54"};
  const newBodies={"diagnose.py":c,"workflow.yml":w,"manifest.json":files.manifest,"activation.json":files.activation};
  for(const [path,sha] of Object.entries(oldPins)){
    check("authenticated_baseline_"+path,id(f[path].before).computed_git_blob===sha);
    check("selected_inverse_body_"+path,f[path].after===newBodies[path]);
  }
  check("four_complete_host_pairs",j.files.length===4);
  let stages=0,positions=0;
  for(const path of ["diagnose.py","workflow.yml"]){
    let t=f[path].before;
    for(const st of f[path].stages){
      const ps=st.positions??[st.position];stages++;positions+=ps.length;
      for(let n=ps.length-1;n>=0;n--){const p=ps[n];if(t.slice(p,p+st.before.length)!==st.before)throw Error("forward "+path+" "+st.label);t=t.slice(0,p)+st.after+t.slice(p+st.before.length);}
    }
    check("whole_forward_"+path,t===f[path].after);
    for(const st of [...f[path].stages].reverse()){
      const ps=st.positions??[st.position];
      for(let n=ps.length-1;n>=0;n--){const p=ps[n]+n*(st.after.length-st.before.length);if(t.slice(p,p+st.after.length)!==st.after)throw Error("inverse "+path+" "+st.label);t=t.slice(0,p)+st.before+t.slice(p+st.after.length);}
    }
    check("whole_inverse_"+path,t===f[path].before);
  }
  check("exact_eight_positioned_stages",stages===8&&positions===19,{stages,positions});
  const parsedExpected=JSON.parse(c.slice(c.indexOf("EXPECTED = ")+11,c.indexOf("\nPACKET = ")).replace(/\bFalse\b/g,"false").replace(/\bTrue\b/g,"true"));
  const noController={...m};delete noController.controller_source_git_blob;
  check("complete_runtime_manifest_equality",same(parsedExpected,noController)&&m.controller_source_git_blob===expectedPins.controller);
  check("manifest_derived_only_by_bounded_fields",Object.keys(m).length===16&&same(Object.keys(m),Object.keys(JSON.parse(f["manifest.json"].before))));
  const pm=JSON.parse(f["manifest.json"].before);
  const stableManifestFields=["schema","branch","toolchain","compiler_version","limits","project_acceptance","parent_artifacts","accepted_proof_replays","output_objects_requested","module_relative_path"];
  check("all_ten_inherited_manifest_fields_literal",stableManifestFields.every(k=>same(m[k],pm[k])));
  check("single_source_and_complete_identity",m.sources.length===1&&same(m.sources[0],{name:"baseline",path:"Baseline.lean.txt",bytes:915899,computed_git_blob:"830e546be17afc4e0dc810fffdbba554b4f5e333",sha256:"bb1a1e26e3de3e8d293e2d5c3edd70c4f254538ad9ac5cc397601cc934162eca"}));
  check("source_bytes_match_author_input",same(id(I.author_input.source),{bytes:915899,computed_git_blob:"830e546be17afc4e0dc810fffdbba554b4f5e333",sha256:"bb1a1e26e3de3e8d293e2d5c3edd70c4f254538ad9ac5cc397601cc934162eca"}));
  check("one_case_only_no_eager_source",c.includes('assert len(report["cases"]) == 1')&&!c.includes('"name": "eager"')&&!w.includes("EagerKey")&&!m.raw_export.files.includes("eager.log"));
  check("same_canonical_module_path",m.module_relative_path==="P196/Actual196NongrowthAdjacency/ZeroGapNineFifteenFiveRowCertificates.lean");
  function fn(t,n){const p=t.indexOf("\ndef "+n+"("),q=t.indexOf("\ndef ",p+1);if(p<0)throw Error("missing function "+n);return t.slice(p,q<0?t.indexOf('\nif __name__',p):q);}
  const helpers=["record_bytes","file_record","save_report","group_exists","interrupt","observe","export_raw_files"];
  for(const n of helpers)check("unchanged_prior_reviewed_helper_"+n,fn(c,n)===fn(f["diagnose.py"].before,n));
  const expectedMain=fn(f["diagnose.py"].before,"main").replace('assert len(report["cases"]) == 2','assert len(report["cases"]) == 1').replace("Both source process outcomes are recorded, including nonzero exits and wall timeouts. ","The source process outcome is recorded, including a nonzero exit or wall timeout. ");
  check("main_only_count_and_interpretation_change",fn(c,"main")===expectedMain);
  check("exact_lean_version_before_source_case",c.includes('assert (OUTPUT / "version.log").read_text().strip() == EXPECTED["compiler_version"]')&&c.indexOf('assert (OUTPUT / "version.log")')<c.indexOf("for row, case_dir, local in sources:"));
  check("source_hashes_checked_before_writing_case",c.includes('assert record_bytes(raw) == {key: row[key] for key in ("bytes", "sha256", "computed_git_blob")}')&&c.indexOf("assert record_bytes(raw) ==")<c.indexOf("local.write_bytes(raw)"));
  check("std_import_guard",c.includes('== ["Std"]')&&same([...I.author_input.source.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),["Std"]));
  check("source_copy_canonical_directory",c.includes('case_dir = OUTPUT / row["name"]')&&c.includes("assert not case_dir.exists()")&&c.includes('local = case_dir / EXPECTED["module_relative_path"]'));
  check("exact_single_thread_command",c.includes('["elan", "run", EXPECTED["toolchain"], "lean", "-j1", "--root=" + str(case_dir), str(local)]')&&c.includes('env["LEAN_NUM_THREADS"] = "1"'));
  check("no_explicit_object_output_arguments",!c.includes('"lake"')&&!c.includes('"build"')&&!c.includes('"--run"')&&!c.includes('"-o"')&&!c.includes('"-i"')&&!c.includes('"-c"'));
  const obs=fn(c,"observe");
  check("inherited_environment_paths_removed",obs.includes('for name in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")')&&obs.includes("env.pop(name, None)"));
  check("cpu_and_memory_enforced_in_child",obs.includes("resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds))")&&obs.includes('memory = EXPECTED["limits"]["virtual_memory_bytes"]')&&obs.includes("resource.setrlimit(resource.RLIMIT_AS, (memory, memory))"));
  check("default_stack_observed_not_reconfigured",obs.includes("resource.getrlimit(resource.RLIMIT_STACK)")&&!c.includes("setrlimit(resource.RLIMIT_STACK"));
  check("owned_group_started",obs.includes("start_new_session=True")&&obs.includes("preexec_fn=limits"));
  check("wall_deadline_and_actual_timeout_retained",obs.includes("process.wait(timeout=max(0.0, start + wall_seconds - time.monotonic()))")&&obs.includes("except subprocess.TimeoutExpired:\n                timed_out = True"));
  check("cleanup_covers_normal_exit_and_exceptions",obs.includes("except BaseException as error:")&&obs.includes("finally:")&&obs.includes("residual = leader_finished and group_exists(process.pid)")&&obs.includes("if group_exists(process.pid):"));
  check("owned_group_killed_and_reaped",obs.includes("os.killpg(process.pid, signal.SIGKILL)")&&obs.includes("process.wait(timeout=max(0.01, deadline - time.monotonic()))")&&obs.includes('"parent_reaped": process.poll() is not None')&&obs.includes('"group_absent": not group_exists(process.pid)'));
  check("flush_and_fsync_before_log_hash",obs.indexOf("log.flush()")<obs.indexOf('"log": file_record(path)')&&obs.indexOf("os.fsync(log.fileno())")<obs.indexOf('"log": file_record(path)'));
  check("original_returncode_signal_and_exception_recorded",obs.includes('"returncode": process.returncode if process else None')&&obs.includes('result["termination_signal"] = -result["returncode"]')&&obs.includes('"exception": exception'));
  check("interrupt_uses_same_owned_group",fn(c,"interrupt").includes("os.killpg(ACTIVE.pid, signal.SIGKILL)")&&c.includes("signal.signal(signal.SIGTERM, interrupt)")&&c.includes("signal.signal(signal.SIGINT, interrupt)"));
  check("case_cleanup_required_before_collection_complete",c.includes('assert observation["cleanup"]["parent_reaped"] and observation["cleanup"]["group_absent"]')&&c.indexOf('assert observation["cleanup"]["parent_reaped"]')<c.indexOf('report["collection_complete"] = True'));
  check("nonzero_case_exit_remains_an_observation",c.includes('observation["lean_exit_zero"] = observation["returncode"] == 0')&&!c.includes('assert observation["returncode"] == 0')&&c.includes('observation["theorem_acceptance"] = False'));
  check("failure_observation_saved_before_failure_checks",c.indexOf('report["cases"].append(observation)')<c.indexOf('assert observation["source_after"]')&&c.includes('"status": "INITIALIZING", "collection_complete": False'));
  check("output_objects_detected_and_retained",c.includes('observation["unexpected_output_paths"] = sorted(')&&c.includes('assert observation["unexpected_output_paths"] == []')&&!c.includes(".unlink(")&&!c.includes("rmtree("));
  check("atomic_report_and_final_exception_record",fn(c,"save_report").includes('staging.replace(OUTPUT / "report.json")')&&c.includes('report["status"] = "DIAGNOSTIC_INCOMPLETE"')&&c.includes('finally:\n        save_report(report)'));
  check("collection_not_P196_acceptance",c.includes('"theorem_acceptance": False, "global_p196_acceptance": False')&&c.includes("Collection completion is not theorem acceptance, P196 acceptance, or a causal diagnosis."));
  check("four_bounded_raw_outputs",same(m.raw_export.files,["report.json","version.log","baseline.log","toolchain-install.log"])&&m.raw_export.chunk_bytes===49152&&m.raw_export.max_file_bytes===8388608&&m.raw_export.oversize==="ARTIFACT_ONLY");
  const exp=fn(c,"export_raw_files");
  check("lossless_raw_export",exp.includes('with path.open("rb") as stream:')&&exp.includes("raw = stream.read(49152)")&&exp.includes("encoded = base64.b64encode(raw)")&&exp.includes('"json_reserialized": False'));
  check("raw_and_transport_identities_with_offsets",exp.includes('"ordinal": ordinal, "offset": offset, "raw": record_bytes(raw)')&&exp.includes('"transport": record_bytes(encoded)')&&exp.includes('assert offset == identity["bytes"] and stream.read(1) == b""'));
  check("unavailable_or_oversize_honest",exp.includes('"status": "UNAVAILABLE_NOT_CREATED"')&&exp.includes('"status": "ARTIFACT_ONLY", "identity": identity')&&exp.includes('"complete_artifact_retained": True'));
  check("activation_inactive_and_manifest_pinned",same(Object.keys(a),["schema","enabled","manifest_git_blob","base_commit","request_id"])&&a.enabled===false&&a.base_commit===null&&a.request_id===null&&a.manifest_git_blob===expectedPins.manifest);
  const expectedActivation={...JSON.parse(f["activation.json"].before),manifest_git_blob:expectedPins.manifest};
  check("activation_only_manifest_pin_changed",same(a,expectedActivation));
  check("workflow_own_branch_only_activation_trigger",w.includes("branches: [research/serotine90-zero-gap-predecessor-20261224]")&&w.includes("paths:\n      - "+m.packet+"/activation.json\npermissions:")&&!w.includes("workflow_dispatch")&&!w.includes("schedule:"));
  check("first_attempt_non_canceling",w.includes("if: github.run_attempt == 1")&&w.includes('assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"')&&w.includes("cancel-in-progress: false"));
  check("read_only_workflow_permission",w.includes("permissions:\n  contents: read\n")&&!w.includes("contents: write"));
  check("depth_two_sparse_covers_all_current_reads",w.includes("fetch-depth: 2")&&w.includes("sparse-checkout-cone-mode: false")&&w.includes("/AGENTS.md")&&w.includes("**/AGENTS.md")&&w.includes("/"+m.workflow_path)&&w.includes("/"+m.packet+"/"));
  check("preflight_exact_three_source_pins",["diagnose.py","manifest.json","Baseline.lean.txt"].every((p,i)=>w.includes('"'+p+'": "'+[expectedPins.controller,expectedPins.manifest,"830e546be17afc4e0dc810fffdbba554b4f5e333"][i]+'"')));
  check("preflight_rejects_symlink_escape",w.includes("assert path.is_file() and not path.is_symlink()")&&w.includes("assert path.resolve(strict=True).relative_to(packet).as_posix() == name"));
  check("preflight_saves_source_bytes",w.includes('(output / "inputs" / name).write_bytes(raw)')&&w.includes('ast.parse(raw.decode("utf-8"), filename=name)'));
  check("activation_exact_parent_and_owned_ref",w.includes('assert head == os.environ["GITHUB_SHA"] and parent == activation["base_commit"]')&&w.includes('assert os.environ["GITHUB_REF"] == "refs/heads/research/serotine90-zero-gap-predecessor-20261224"'));
  check("only_activation_and_workflow_may_change",w.includes("assert activation_path in changed and changed <= {activation_path, workflow_path}"));
  check("controller_revalidates_activation_and_manifest",c.includes('assert manifest == EXPECTED')&&c.includes('assert file_record(Path(__file__).resolve(strict=True))["computed_git_blob"] == controller_pin')&&c.includes('assert activation["base_commit"] == os.environ["DIAGNOSTIC_BASE_COMMIT"]'));
  check("outer_240_and_eight_gib_enforced",w.includes("ulimit -v 8388608")&&w.includes("timeout --kill-after=10s 240 python3 -B "+m.packet+"/diagnose.py"));
  check("full_logs_uploaded_even_after_failure",w.includes("if: always()\n        uses: actions/upload-artifact@v4")&&w.includes("include-hidden-files: true")&&w.includes("if-no-files-found: error")&&w.includes("retention-days: 30"));
  check("toolchain_installer_log_retained",w.includes('} 2>&1 | tee "$output/toolchain-install.log"')&&w.includes("elan\" toolchain install leanprover/lean4:v4.19.0"));
  check("no_parent_artifact_or_accepted_proof_work",same(m.parent_artifacts,[])&&m.accepted_proof_replays===0&&m.project_acceptance===false&&m.output_objects_requested===false&&!w.includes("download-artifact")&&!c.includes("original239"));
  const ai=JSON.parse(files.author_input);
  check("full_author_input_matches_frozen_inputs",same(ai,I.author_input)&&same(ai.inverse,j)&&ai.source===I.author_input.source);
  const ar=Function(files.author_verifier+";return verifyFullDataDiagnosticHost;")()(ai);
  check("author73_byte_exact_reproduction",ar.passed===73&&JSON.stringify(ar,null,2)+"\n"===files.author_result);
  check("review_boundary_not_own_source_peer",I.review_scope==="ROOT_HOST_DELTA_ONLY; SOURCE830E_AUTHORED_BY_REVIEWER"&&I.actions.lean===0&&I.actions.python===0&&I.actions.provider===0&&I.actions.ref===0);
  return {schema:"p196-full-data-diagnostic-host-independent-checks-v1",status:"INDEPENDENT_SOURCE_REVIEW_PASS",passed:checks.length,checks,author_reproduced:73,host_file_pairs:4,positioned_stages:stages,positioned_positions:positions,unchanged_process_export_helpers:7,cases:1,raw_files:4,source_identity:id(ai.source),limits:m.limits,review_scope:I.review_scope,native_executed:false,python_executed:false,provider_acquired:false,refs_changed:false,global_theorem_acceptance:false};
}
