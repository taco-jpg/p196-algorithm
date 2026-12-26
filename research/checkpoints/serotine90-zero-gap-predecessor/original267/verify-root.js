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

function verifyOriginal267(p) {
const U=P196RawDataBytes, checks=[], test=(name,ok,observed)=>checks.push({name,pass:!!ok,observed}), eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), id=s=>U.rawIdentity(U.utf8Encode(s));
const source="33095983e81afc144fb31f8e02edbfb55d9c4154",base="0ae5394ebd99878477ce01c37553e74c34880e78",tree="69f0675e73ff23be61718168df6ae96f53a579a3";
for(const [k,sha] of Object.entries({log:"6bd2240bbad7cc5b8c2d248cfed1bda1b2ab61ba",provider:"7615bdf66802721c9f40bcf59aa19048ef7bbafd",reservation:"d325c538ee3f50d7653dc1b38cfcffec106ee006",manifest:"27bdcb15fac69d437472f5e2bd9a62c706112aa2",entry:"e22773103521a56673ade25826dc0a6536b484f7"}))test("raw_"+k,id(p[k]).computed_git_blob===sha,id(p[k]));
const v=JSON.parse(p.provider),r=JSON.parse(p.reservation),m=JSON.parse(p.manifest),e=JSON.parse(p.entry),run=v.run,j=v.jobs.jobs[0],art=v.artifacts.artifacts;
test("run",run.id===51973228699&&run.head_sha===source&&run.run_attempt===1&&run.status==="completed"&&run.conclusion==="success",run.id);
test("job",v.jobs.jobs.length===1&&j.id===160692674355&&j.run_id===run.id&&j.head_sha===source&&j.status==="completed"&&j.conclusion==="success",j.id);
test("binding",v.source_commit===source&&v.base===base&&v.tree===tree&&r.source_commit===source&&r.base===base&&r.tree===tree&&m.base_commit===base,true);
test("reviewed_activation",r.prior_runs===0&&r.activation.length===8&&r.tree_checks.length===250&&r.tree_checks.every(x=>x.pass&&x.expected===x.actual)&&r.bound_manifest===id(p.manifest).computed_git_blob,r.tree_checks.length);
test("reviewed_scope",eq(e.targets,m.targets)&&eq(e.imported_audits,m.imported_audit_inputs)&&e.source_review_index==="b5cb60c87e1dfb44c66574ba4c39c2e394a7d680"&&r.root_reproduction==="3cd0df677b3e881095dafb302d0253fb293b1901",e.source_scope);
for(let n=1;n<=13;n++){const s=j.steps.find(x=>x.number===n);test("step_"+n,s?.status==="completed"&&s.conclusion==="success",s?.name);}
test("single_original_log",v.original_log_requests===1&&v.original_artifact_requests_by_root===0&&v.whole_archive_independently_acquired_by_root===false,1);
const lines=p.log.split("\n"),clean=lines.map(x=>x.replace(/^\d{4}-\d{2}-\d{2}T\S+\s/,"")),rec=[];
for(let i=0;i<clean.length;i++)if(clean[i].trimStart().startsWith("{")){try{rec.push({line:i+1,raw:clean[i],obj:JSON.parse(clean[i]),time:lines[i].split(" ")[0]});}catch{}}
test("eleven_stdout",rec.length===11,rec.length);
const steps=[6,7,8,10,10,10,10,10,10,11,12];
for(let i=0;i<rec.length;i++){const s=j.steps.find(x=>x.number===steps[i]),t=Date.parse(rec[i].time);test("stdout_step_"+i,Number.isFinite(t)&&t>=Date.parse(s.started_at)&&t<Date.parse(s.completed_at)+1000,{line:rec[i].line,step:steps[i]});test("stdout_bytes_"+i,id(rec[i].raw+"\n").computed_git_blob===p.stdout_bindings[i].git_blob,p.stdout_bindings[i].git_blob);}
const c=rec[0].obj,intake=rec[1].obj,restore=rec[2].obj,full=rec[8].obj,a=rec[9].obj,collect=rec[10].obj,modules=m.targets.map(x=>x.module),args=[13,9,10,17,10],allowed=["propext","Classical.choice","Quot.sound"];
test("strict_compiler",c.status==="EXACT_COMPILER_VERSION_PASSED"&&c.source_commit===source&&c.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&rec[0].line<rec[1].line,c.compiler_version);
test("once263_intake",intake.status==="COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED"&&intake.current_parent_acquisitions===1&&intake.old_provider_acquisitions===0&&intake.archive.bytes===2044551331&&intake.archive.sha256==="49a6371fe4b864dcec8b6e6526792b93f234397464492d63a940f7f971d9007d",intake.archive);
test("restore28",restore.status==="EXACT_ACCEPTED_FOUR_MODULES_28_PRODUCTS_READY"&&restore.retained_modules===4&&restore.retained_products===28&&restore.genuine_ledger_bytes===10474&&restore.foundation_ledger_key_present===false&&restore.fresh_builds_pending===5&&restore.first_replays_pending===5&&restore.full_endpoints_pending===5&&restore.explicit_arguments===59,restore);
const built=clean.filter(x=>/ Built P196\./.test(x)).map(x=>x.match(/ Built (P196\.[A-Za-z0-9_.]+)/)[1]).sort();
test("five_actual_builds",eq(built,[...modules].sort()),built);
test("five_first_replays",p.log.includes("[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check")&&p.log.includes("[kernel replay] 5/5 re-checked")&&p.log.includes("[kernel replay] 5 module(s) re-checked by lean4checker"),5);
test("canonical_complete",p.log.includes("ALL CHECKS PASSED (changed files only, against "+base+")")&&p.log.includes("[axioms] 5 endpoints checked"),base);
test("no_holes_or_errors",!p.log.includes("sorryAx")&&!/\berror:|\berror\[/i.test(clean.filter(x=>!x.includes("if-no-files-found:")).join("\n")),true);
for(let i=0;i<5;i++){const x=rec[i+3].obj,t=m.imported_audit_inputs[i],ep=t.endpoints[0];
test("full_audit_identity_"+i,x.module===t.module&&x.source_git_blob===t.git_blob&&x.source.computed_git_blob===t.git_blob&&x.source.bytes===t.bytes&&eq(x.endpoints,t.endpoints)&&eq(x.explicit_arguments,[args[i]]),x.module);
test("full_audit_return_"+i,x.returncode===0&&x.timeout===false&&x.cleanup.group_absent===true&&x.cleanup.output_pipe_complete===true&&x.cleanup.parent_reaped===true&&x.cleanup.term_sent===false&&x.cleanup.kill_sent===false&&x.elapsed_seconds<60,x.elapsed_seconds);
test("full_audit_command_"+i,eq(x.command.slice(0,3),["lake","env","lean"])&&x.command.length===4&&x.command[3].endsWith("/Audit"+i+".lean"),x.command);
test("full_type_"+i,t.full_example_headers.length===1&&t.full_example_headers[0].startsWith("example\n")&&a.full_arguments[ep]===args[i],args[i]);
test("axioms_"+i,Array.isArray(a.observed_axioms[ep])&&a.observed_axioms[ep].every(x=>allowed.includes(x)),a.observed_axioms[ep]);
test("actual_key_"+i,/^[0-9a-f]{64}$/.test(a.accepted_module_keys[modules[i]]),a.accepted_module_keys[modules[i]]);}
test("full_summary",full.status==="ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"&&full.examples===5&&full.files===5&&full.protected_products===63&&eq(full.explicit_arguments,args),full);
test("acceptance_identity",a.schema==="COMPACT_NATIVE5_ACCEPTANCE_V1"&&a.status==="FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED"&&a.source_commit===source&&a.base_commit===base,a.status);
test("acceptance_scope",eq(a.target_modules,modules)&&eq(a.endpoints,m.endpoints)&&Object.keys(a.accepted_module_keys).length===5&&Object.keys(a.full_arguments).length===5,a.endpoints);
test("no_old_reexecution",a.old_compilations===0&&a.old_replays===0&&a.old_original_provider_acquisitions===0&&a.synthetic_keys===0,{old_builds:a.old_compilations,old_replays:a.old_replays});
test("preserved_products",a.retained28_unchanged===true&&a.final63_unchanged===true&&a.current_parent_acquisitions===1,true);
test("genuine_ledger",a.genuine_current257_ledger_plus_five_actual_first_keys===true&&a.genuine_original257_ledger.computed_git_blob==="cc449b5bd54d248bc7df4c6f8381be1e27768321"&&a.genuine_original257_ledger.bytes===10474&&a.current_ledger.bytes===11217&&a.foundation_key_present===false,a.current_ledger);
test("retained_keys",eq(a.retained_native2_keys,e.ledger.actual_native2_keys_must_remain)&&eq(restore.retained_native2_keys,e.ledger.actual_native2_keys_must_remain),a.retained_native2_keys);
test("archive_identity_preserved",eq(a.archive,intake.archive),a.archive);
for(const k of ["acceptance","after","canonical_report","current_ledger","full_imported_audits","intake"])test("raw_receipt_"+k,Number.isSafeInteger(a[k].bytes)&&a[k].bytes>0&&/^[0-9a-f]{40}$/.test(a[k].computed_git_blob)&&/^[0-9a-f]{64}$/.test(a[k].sha256),a[k]);
test("collector",collect.acceptance_claimed===false&&collect.copied_files===531&&eq(collect.missing,[])&&eq(collect.custody_errors,[])&&eq(collect.unverified_diagnostic_files,{})&&collect.original263_complete_zip_retained===true&&collect.current_parent_acquisition_count_known===true&&collect.current_parent_acquisitions===1,collect);
test("artifact",art.length===1&&art[0].id===17922041228&&art[0].workflow_run.id===run.id&&art[0].workflow_run.head_sha===source&&art[0].expired===false&&art[0].size_in_bytes===2319119255&&art[0].digest==="sha256:b223f26d4f8bd881f06de58dc951aa29db336739b45a9849c6cc6505467fb9ad",art[0].id);
test("binding_receipt",collect.binding.bytes===160417&&collect.binding.computed_git_blob==="ce08ed0676191a9ded5baaf32201210c7e2598fa"&&collect.binding.sha256==="78dd50fb74e7b9db078956d2e7c45301e1f76284f48e8b95809a16e34bba8170",collect.binding);
const failed=checks.filter(x=>!x.pass);
return {schema:"p196-original267-root-acceptance-checks-v1",status:failed.length?"FAILED":"PASS_SCOPED_NATIVE_FIVE",check_count:checks.length,failed,checks,scope:{new_modules:5,first_replays:5,full_endpoints:5,explicit_arguments:59,old_products:28,final_products:63},accepted_source:source,accepted_base:base,run:run.id,job:j.id,raw_boundary:"Complete original job log, pinned source protocol, reservation, manifest and provider observation read. Full current raw receipt bodies, whole artifact and binding remain artifact-only; compact identities are not reconstructed as raw receipts.",p196:"UNRESOLVED"};
}

