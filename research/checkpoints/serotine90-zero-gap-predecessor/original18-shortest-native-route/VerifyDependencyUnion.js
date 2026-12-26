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

function verifyOriginal18DependencyUnion(input) {
 const U=P196RawDataBytes, checks=[];
 const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const same=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const R=input.raw_by_role,M=input.manifest,ident=s=>U.rawIdentity(U.utf8Encode(s));
 for(const r of M.records){const s=R[r.role];if(typeof s!=="string")throw Error("Missing exact input "+r.role);const a=ident(s);check("input identity "+r.role,a.bytes===r.bytes&&a.computed_git_blob===r.git_blob&&a.sha256===r.sha256);}
 check("18 exact input roles",M.records.length===18&&new Set(M.records.map(x=>x.role)).size===18);
 const P=JSON.parse(R.parent_input),C=JSON.parse(R.selected_closure);
 const L=new Function(P.parser.raw+";return {maskComments,declaration,normalized,parseExpression};")();
 check("embedded parser identity",ident(P.parser.raw).computed_git_blob===P.parser.git_blob);
 const root=C.root,parent="P196.Actual196NongrowthAdjacency.ZeroGapOriginal88RetainedDonorFifthZero";
 const B={...P.source_closure_bodies,[root]:R.selected_source,
 "P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineCorridorFirstDeparture":R.generic_departure,
 "P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture":R.actual_departure};
 const nodes=new Map(C.nodes.map(n=>[n.module,n]));
 check("25 exact project nodes",C.nodes.length===25&&nodes.size===25&&Object.keys(B).length===25);
 check("selected e725 source",nodes.get(root).git_blob==="e725e8b9a0f19376ba57db2c086706f04b4d803c");
 check("historical c356 preserved",ident(R.historical_source).computed_git_blob==="c356d906d9bc7c753ada8b7dbd1b4b30cadc01f3");
 check("one documentation correction",R.historical_source.split("(t-18)-1/-2/-3").length===2&&R.historical_source.replace("(t-18)-1/-2/-3","(t-18)-1, (t-18)-2, and (t-18)-3")===R.selected_source);
 check("all namespace and proof bytes unchanged",R.historical_source.slice(R.historical_source.indexOf("namespace "))===R.selected_source.slice(R.selected_source.indexOf("namespace ")));
 const HC=JSON.parse(R.historical_closure);Object.assign(HC.nodes.find(n=>n.module===root),{git_blob:nodes.get(root).git_blob,bytes:nodes.get(root).bytes,sha256:nodes.get(root).sha256});
 check("closure changes only new source identity",same(HC,C));
 const edges=[],external=new Set();
 for(const n of C.nodes){const s=B[n.module],a=ident(s);check("source identity "+n.module,a.bytes===n.bytes&&a.computed_git_blob===n.git_blob&&a.sha256===n.sha256);
 const masked=L.maskComments(s),im=[...masked.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
 check("literal imports "+n.module,same(im,n.imports));for(const dep of im){if(nodes.has(dep))edges.push({from:n.module,to:dep});else external.add(dep);}
 check("canonical path "+n.module,n.canonical_path==="lean/"+n.module.replaceAll(".","/")+".lean");}
 check("37 source-derived edges",edges.length===37&&same(edges,C.edges));check("Std only external",same([...external],["Std"]));
 const visited=new Set(),active=new Set();function visit(m){if(visited.has(m))return;if(active.has(m))throw Error("Import cycle "+m);active.add(m);for(const dep of nodes.get(m).imports)if(nodes.has(dep))visit(dep);active.delete(m);visited.add(m);}
 visit(parent);visit(root);check("both-root union exactly25",visited.size===25);
 check("topological order exact node set",C.topological_order.length===25&&new Set(C.topological_order).size===25&&C.topological_order.every(x=>nodes.has(x)));
 for(const e of edges)check("topological "+e.from+" -> "+e.to,C.topological_order.indexOf(e.to)<C.topological_order.indexOf(e.from));
 const marker="_DATA = json.loads(r'''",s=R.next9_constants,start=s.indexOf(marker),end=s.indexOf("''')",start);
 if(start<0||end<0)throw Error("Missing literal constants data");const T=JSON.parse(s.slice(start+marker.length,end));
 const F=JSON.parse(R.bound291_spec),A=U.parseLosslessJSON(R.actual291_acceptance).value,I=U.parseLosslessJSON(R.actual291_intake).value;
 const keys={...A.retained_accepted_keys,...A.accepted_module_keys},admitted=new Set(T.EXPECTED_PARENT_MODULES),next=new Set(T.APPLICATION_MODULES);
 check("291 source and base",A.source_commit===F.parent.source_commit&&A.base_commit===F.parent.base_commit);
 check("actual291 scoped acceptance",A.status==="TWENTYTWO_FIRST_AND_TWENTYFOUR_FULL_STATEMENTS_ACCEPTED"&&Object.keys(A.retained_accepted_keys).length===15&&Object.keys(A.accepted_module_keys).length===22);
 check("37 object keys",admitted.size===37&&Object.keys(keys).length===37&&same(keys,F.measured_parent_authority.accepted_module_keys));
 check("genuine current15176 ledger identity unchanged",same(A.current_ledger,F.measured_parent_authority.ledger_record)&&A.current_ledger.bytes===15176&&A.foundation_key_present_in_current_ledger===false);
 const products=m=>{const s=m.replaceAll(".","/");return [".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(x=>"lean/.lake/build/lib/lean/"+s+x).concat([".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+s+x));};
 const accepted=[],missing=[],nextUsed=[];
 for(const n of C.nodes){if(admitted.has(n.module)){const src=I.protected_sources.files[n.canonical_path],ps=products(n.module);
 check("accepted source "+n.module,T.EXPECTED_PARENT_SOURCE_PINS[n.module].git_blob===n.git_blob&&src?.computed_git_blob===n.git_blob&&src?.sha256===n.sha256);
 check("accepted key "+n.module,typeof keys[n.module]==="string"&&/^[a-f0-9]{64}$/.test(keys[n.module]));
 for(const p of ps){const a=A.all259_product_fingerprints[p],f=F.measured_parent_authority.accepted_product_records[p];check("accepted product "+p,!!a&&!!f&&a.bytes===f.bytes&&a.sha256===f.sha256);}
 accepted.push({module:n.module,source:n.git_blob,key:keys[n.module],product_paths:ps});}else missing.push(n);if(next.has(n.module))nextUsed.push(n.module);}
 check("15 retained dependency modules /105 products",accepted.length===15&&accepted.reduce((a,x)=>a+x.product_paths.length,0)===105);
 check("no next9 dependency",next.size===9&&nextUsed.length===0);
 check("10 objects outside current37 and planned46",missing.length===10&&missing.every(n=>!next.has(n.module)));
 check("f2aad selected and babc excluded",C.selected_definition.git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&C.excluded_variant==="babc3348d95c38e983c948a7913ece850b6a7bda"&&!C.nodes.some(n=>n.git_blob===C.excluded_variant));

 const D=JSON.parse(R.supplier_reply),DF=Object.fromEntries(D.files.map(f=>[f.path,f]));
 check("27 unique saved supplier members",D.files.length===27&&Object.keys(DF).length===27);
 check("supplier recovery is data-only",D.native_calls===0&&D.replay_reruns===0&&D.provider_original_intake===0);
 for(const f of D.files){const bytes=f.encoding==="base64"?U.decodeCanonicalBase64(f.content.replace(/\n/g,"")):U.utf8Encode(f.content),x=U.rawIdentity(bytes);
 check("embedded supplier identity "+f.path,x.bytes===f.bytes&&x.sha256===f.sha256&&x.computed_git_blob===f.git_blob);}
 const CM=JSON.parse(DF["CUSTODY_MATRIX.json"].content),ledger=JSON.parse(DF["historical/A6/kernel-replay-ok.json"].content),
 a6=JSON.parse(DF["historical/A6/manifest.json"].content),o83=JSON.parse(DF["historical/ORIGINAL83_METADATA_LOCATOR.json"].content);
 check("A6 exact genuine ledger6981",Object.keys(ledger).length===6981&&DF["historical/A6/kernel-replay-ok.json"].git_blob==="8ef0b335dbd307345bfcb5d1b78dad88d8f2b775");
 const historical=[];
 for(const suffix of ["PrefixInverse","ActualPrefix","PalindromeBridge"]){
 const module="P196.Agent104P620Witness."+suffix,cm=CM.modules.find(x=>x.module===module),h=cm.historical, n=nodes.get(module), mr=a6.modules.find(x=>x.module===module),o=o83.records[module],fl=h.files;
 check("historical source "+module,cm.source.git_blob===n.git_blob&&cm.source.bytes===n.bytes&&cm.source.sha256===n.sha256);
 check("genuine separate key "+module,ledger[module]===h.ledger_key&&mr.computed_kernel_key===h.ledger_key&&o.original_record.accepted_row.accepted_kernel_key_provenance===h.ledger_key);
 check("A6 unselected-cache status "+module,mr.verification_status==="present_unselected_cache_object"&&mr.selected_by_report===false&&mr.current_gate_kernel_acceptance===false&&h.new_acceptance_claim===false);
 check("original83 inherited-source/object match "+module,o.source.sha256===n.sha256&&o.object.sha256===fl[".olean"].expected_descriptor.sha256&&o.object.bytes===fl[".olean"].expected_descriptor.bytes&&o.new_admission===false);
 for(const ext of [".olean",".trace"]){const q=fl[ext];if(q.actual_custody){const f=DF[q.actual_custody.packet_member];check("held exact historical leaf "+module+ext,!!f&&f.bytes===q.expected_descriptor.bytes&&f.sha256===q.expected_descriptor.sha256&&f.git_blob===q.actual_custody.git_blob);}
 else check("explicit missing historical leaf "+module+ext,suffix==="PalindromeBridge"&&!DF["historical/products/"+suffix+ext]);}
 for(const ext of [".olean.hash",".ilean",".ilean.hash",".c",".c.hash"])check("unfabricated missing companion "+module+ext,fl[ext].actual_custody===null&&fl[ext].expected_descriptor===null);
 if(cm.fresh_attempt1){check("separate fresh epoch "+module,cm.fresh_attempt1.products[".olean"].sha256!==fl[".olean"].expected_descriptor.sha256&&cm.fresh_attempt1.original_full_audit===null&&cm.fresh_attempt1.products[".olean"].payload_in_this_packet===false);}
 check("no old raw replay claim "+module,h.raw_supplier_compile_log===null&&h.raw_supplier_replay_log===null);
 historical.push({module,source:n.git_blob,canonical_source_path:n.canonical_path,classification:"INHERITED_ACCEPTED_OBJECT_METADATA_A6_UNSELECTED_CACHE",genuine_separate_ledger:{git_blob:DF["historical/A6/kernel-replay-ok.json"].git_blob,key:h.ledger_key},object_expected:fl[".olean"].expected_descriptor,object_custody:fl[".olean"].actual_custody,trace_expected:fl[".trace"].expected_descriptor,trace_custody:fl[".trace"].actual_custody,other_lake_companions:null,current_ledger_membership:null,no_fresh_mathematical_credit:true});
 }
 const S=JSON.parse(R.tenfour_acceptance),tm="P196.Actual196NongrowthAdjacency.TenFourSurvivingParentIncomingProfile",
 tn=nodes.get(tm),ss=S.frozen_scope.targets.find(x=>x.module===tm),sa=S.root_original_transcript_review.accepted.find(x=>x.module===tm),
 stages=S.root_original_transcript_review.stages.filter(x=>x.module===tm);
 check("TenFour accepted exact source",ss.source_git_blob===tn.git_blob&&ss.source_bytes===tn.bytes&&ss.source_sha256===tn.sha256&&sa.source_sha256===tn.sha256&&sa.status==="STANDALONE_ACCEPTED_MODULE");
 check("TenFour actual success identity",S.native_conclusion==="success"&&S.identity.run_id===51920114136&&S.identity.job_id===160525129956&&S.identity.run_attempt===1);
 check("TenFour compile replay full audit",same(stages.map(x=>x.kind),["compile","replay","audit"])&&stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.timed_out&&!x.interrupted));
 for(const st of stages){check("TenFour same output object "+st.kind,same(st.object_hashes_after[tm],sa.object));if(st.kind!=="compile")check("TenFour same input object "+st.kind,same(st.object_hashes_before[tm],sa.object));
 const fd=st.direct_dependency_bindings["P196.Foundations.LychrelDigitSums"],actual=F.measured_parent_authority.accepted_product_records["lean/.lake/build/lib/lean/P196/Foundations/LychrelDigitSums.olean"];
 check("TenFour actual291 Foundation object "+st.kind,fd.bytes===actual.bytes&&fd.sha256===actual.sha256);}
 check("TenFour no synthesized trace key ledger",sa.trace===null&&sa.canonical_replay_key===null&&sa.ledger_written===false&&S.canonical_ledger_written===false&&S.canonical_verifier_invoked===false);
 check("TenFour object still unacquired",S.raw_object_archive_intake==="PENDING_NOT_INFERRED_FROM_NATIVE_RECEIPT");
 historical.push({module:tm,source:tn.git_blob,canonical_source_path:tn.canonical_path,classification:"HISTORICAL_STANDALONE_ACCEPTED_MODULE_RAW_OBJECT_NOT_HELD",accepted_record:ident(R.tenfour_acceptance),accepted_run:S.identity,object_expected:sa.object,object_custody:null,trace_expected:null,trace_custody:null,genuine_separate_ledger:null,canonical_replay_key:null,other_lake_companions:null,no_fresh_mathematical_credit:true});
 const hset=new Set(historical.map(x=>x.module)),fresh=C.topological_order.filter(m=>missing.some(n=>n.module===m)&&!hset.has(m));
 check("four historical and six source-only modules",historical.length===4&&fresh.length===6&&missing.length===historical.length+fresh.length);
 const expectedFresh=["P196Research82.Source35OriginalRowIdentification","P196Research82.Source35RetainedDonorFifth","P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeSevenSevenImpossible","P196.Actual196NongrowthAdjacency.ZeroGapActualSource35FourteenParentFifthExclusion",parent,root];
 check("six exact topological fresh targets",same(fresh,expectedFresh));
 const TP=JSON.parse(R.transport_packet),TF=Object.fromEntries(TP.files.map(f=>[f.path,f])),FC=JSON.parse(R.fifth_context_input);
 const auditByModule={
 [fresh[0]]:TF["dependency_audit/Source35OriginalRowIdentification.full2.lean"],
 [fresh[1]]:TF["audit/Source35RetainedDonorFifth.expanded_full17.lean"],
 [fresh[2]]:FC.files.generic_audit,[fresh[3]]:FC.files.actual_audit,
 [parent]:P.files.audit,[root]:{content:R.selected_audit,...(()=>{const a=ident(R.selected_audit);return {git_blob:a.computed_git_blob,bytes:a.bytes,sha256:a.sha256};})()}
 };
 for(const m of fresh){const a=auditByModule[m],id=ident(a.content);check("whole selected audit "+m,id.computed_git_blob===a.git_blob&&id.bytes===a.bytes&&id.sha256===a.sha256);}
 check("selected root author source and audit",JSON.parse(R.selected_author_index).source.git_blob===nodes.get(root).git_blob&&JSON.parse(R.selected_author_index).audit.git_blob===auditByModule[root].git_blob);
 const expanded=TF["bindings/DONOR38_EXPANDED_BODY.lean.txt"].content.trim(),
 def=L.declaration(B[fresh[0]],"DonorNongrowingRows","def");
 check("expanded audit donor is exact selected f2aad definition",L.normalized(L.maskComments(def.proof).replace(/^\s*:=/,""))===L.normalized(expanded));
 const endpointRows=[],sourceRows=[];
 for(const m of fresh){
 const names=[...L.maskComments(B[m]).matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)].map(x=>x[1]),aud=auditByModule[m];
 let ai=0;const aa=aud.content.replace(/^example(?=\s)/gm,()=>("theorem __audit"+ai++));
 check("full audit example count "+m,ai===names.length);
 const moduleEndpoints=[];
 for(let k=0;k<names.length;k++){
 const name=names[k],d=L.declaration(B[m],name),ad=L.declaration(aa,"__audit"+k);
 let expected=d.header.replace(new RegExp("^theorem\\s+"+name),"theorem __audit"+k);
 if(m===fresh[1])expected=expected.split("DonorNongrowingRows T L q z dy dx a u v w H").join("(\n"+expanded+"\n)");
 check("complete imported header "+m+"."+name,L.normalized(expected)===L.normalized(ad.header));
 check("all explicit caller arguments "+m+"."+name,same(d.arguments.map(x=>x.name),ad.arguments.map(x=>x.name)));
 const app=ad.proof.match(/exact\s+@?([A-Za-z0-9_.]+)\s+([\s\S]*?)(?:\n\s*#print|$)/);
 check("direct full imported application "+m+"."+name,!!app&&(app[1]===name||app[1]===m+"."+name)&&L.normalized(app[2])===d.arguments.map(x=>x.name).join(" "));
 check("source axioms print "+m+"."+name,new RegExp("^#print axioms (?:[A-Za-z0-9_.]+\\.)?"+name+"\\s*$","m").test(B[m]));
 const row={module:m,name,endpoint:m+"."+name,explicit_arguments:d.arguments.length,arguments:d.arguments,full_header:d.header,result:d.result,audit_git_blob:aud.git_blob,audit_header:ad.header,audit_application:app?app[1]+" "+L.normalized(app[2]):null,audit_kind:m===fresh[1]?"FULL17_EXACT_DEFINITION_EXPANSION":"LITERAL_FULL_PUBLIC_STATEMENT"};
 endpointRows.push(row);moduleEndpoints.push(row.endpoint);
 }
 const n=nodes.get(m);sourceRows.push({module:m,canonical_path:n.canonical_path,git_blob:n.git_blob,bytes:n.bytes,sha256:n.sha256,imports:n.imports,endpoints:moduleEndpoints,audit:{git_blob:aud.git_blob,bytes:aud.bytes,sha256:aud.sha256},status:"SOURCE_ONLY_NATIVE_PENDING"});
 }
 check("eight full endpoints and110 arguments",endpointRows.length===8&&endpointRows.reduce((n,e)=>n+e.explicit_arguments,0)===110&&same(endpointRows.map(e=>e.explicit_arguments),[7,17,17,14,9,10,18,18]));
 const er=endpointRows.slice(-2);check("unchanged two full18 callers",same(er[0].arguments,er[1].arguments));
 check("u0 remains guarded conclusion",er.every(e=>e.result.includes("(u17c = 0 →")&&!e.arguments.some(a=>a.type==="u17c = 0")));
 check("selected lake_lib unchanged",R.lakefile==='name = "p196"\nversion = "1.0.0"\ndefaultTargets = ["P196"]\n\n[[lean_lib]]\nname = "P196"\nglobs = ["P196.+"]\n');
 const outside=fresh.filter(m=>!m.startsWith("P196."));
 check("two P196Research82 modules outside lake_lib glob",same(outside,fresh.slice(0,2)));
 const missingObjects=historical.filter(h=>h.object_custody===null);
 check("two missing historical olean bodies",same(missingObjects.map(h=>h.module),["P196.Agent104P620Witness.PalindromeBridge",tm]));
 const heldCompanions=historical.reduce((n,h)=>n+(h.object_custody?1:0)+(h.trace_custody?1:0),0);
 check("28 historical Lake leaves four held24 missing",historical.length*7===28&&heldCompanions===4&&28-heldCompanions===24);
 const failed=checks.filter(c=>!c.pass);
 return {schema:"p196-original18-sixth-dependency-union-assessment-v1",status:failed.length?"FAIL_SOURCE_DATA_CHECK":"PASS_SOURCE_DATA_ONLY_NATIVE_UNBOUND",checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,scope:{project_modules:25,project_import_edges:37,retained291_modules:15,retained291_products:105,historical_suppliers:4,source_only_modules:6,full_endpoints:8,explicit_arguments:110,next9_dependency_modules:0,missing_historical_objects:2},selected_definition:C.selected_definition,excluded_variant:C.excluded_variant,topological_order:C.topological_order,edges,source_only_targets:sourceRows,retained_dependencies:accepted,historical_suppliers:historical,full_endpoint_contracts:endpointRows,documentation_overlay:{before:ident(R.historical_source),after:ident(R.selected_source),old:"(t-18)-1/-2/-3",replacement:"(t-18)-1, (t-18)-2, and (t-18)-3",proof_bytes_unchanged:true,audit_unchanged:true},shortest_route:{kind:"STANDALONE_EXACT_MODULE_PATHS_WITH_HISTORICAL_INPUTS",required_missing_objects:missingObjects,modules_outside_lake_glob:outside,source_builds:6,new_same_object_replays:6,full_imported_audits:8,explicit_arguments:110,old_mathematical_credit:0,old_builds:0,old_replays:0,ledger_union_permitted:false,missing_lake_companions_fabricated:false,alternative_rebuild:"Any unavoidable established-supplier rebuild needs a separately authorized infrastructure classification, exact-source custody and explicit fresh object identity. It is not fresh mathematical credit."},qualifications:["This is source/import/API and held-custody assessment, not independent reproof or native acceptance.","A6 ledger membership, original83 inherited acceptance and A6 unselected-cache status are distinct.","Historical TenFour trace and canonical key were never produced by that standalone gate and remain null.","Current actual291 ledger is preserved whole; no A6 or historical key union is authorized.","Two missing historical objects block an executable import context until exact usable bytes and provenance arrive.","Root alone binds any current carrier, base, runtime and provider authorities."],current:{source_commit:null,base_commit:null,run_id:null,job_id:null,artifact:null,native_acceptance:null},operations:{native:false,provider:false,ref:false,proof_reexecution:false}};
}
