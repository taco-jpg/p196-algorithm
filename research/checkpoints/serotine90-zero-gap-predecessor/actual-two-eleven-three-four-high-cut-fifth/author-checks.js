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


function verifyActual21134HighCutFifth(input) {
  const U=P196RawDataBytes,checks=[];
  const check=(name,ok,detail=null)=>{if(!ok)throw new Error("FAIL: "+name);checks.push({name,status:"PASS",detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const id=(s)=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count=(s,t)=>s.split(t).length-1;
  const imports=(s)=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  const options=(s)=>[...s.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]);
  const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<0)throw new Error("header missing");return s.slice(a,b);};
  const argNames=(s)=>[...s.matchAll(/\(([A-Za-z][A-Za-z0-9_ ]*)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));
  const norm=(s)=>s.replace(/\((columnSum [a-z] [A-Z])\)/g,"$1").replace(/\s+/g,"");
  const topCount=(s)=>{let d=0,n=1;for(const c of s){if(c==="("||c==="[")d++;else if(c===")"||c==="]")d--;else if(c==="∧"&&d===0)n++;if(d<0)throw new Error("unbalanced result");}if(d!==0)throw new Error("unbalanced result end");return n;};
  const pins={"source":"3753a046b6b026b2977f8872e71f89e8c2dc357c","api":"de74e41265d5f621237db7f3a7cd3c18735e4a5e","types":"fe00a1f8d0b8f6b224d71d2d1e8e9b975682ef8a","audit":"8e8e22215cbc0600cde5c2bd8c121532065cf735","inverse":"e2e7de5194c200bc7305b5a09a0f63131a625447","parent":"91c21b6357253517894d4d87632ff4f4421277b5","parent_api":"270f04d0fe0341cd0cbfb8d35ce6e93f1a1cdc10","parent_types":"99f0b84915d45b34133c031f693cfb0470af60c0","parent_audit":"423ca50f9118b935b942af16f01ec6e5c184f983","parent_peer":"0cb92fe9b76a6e26e831895f8bd0261a4cf62f62","parent_index":"d7bd030b889ee024748793aa8a9c3a53bdc4b928","generic_fifth":"87c5369a17899b931720095896f35c74d5315b80","generic_fifth_header":"d094c316ae9c8aa85d3b7f1429900c195c017b4d","generic_fifth_audit":"ed3c1af9da0c5330501a1b636fe4226c1aa4f01a","actual44dd":"44dd4841e51b088711318cb973336a81a4c92500","generic15e":"15e214da28e9a557f919cde2f104b6cb99f9d033","clock":"5207a3b59edc247497c92b80195729de356335ed","foundation":"8a865176625283648a8a20dd2411ed77670eb0a2","R134":"3f2d1a5bcb983d41515878edcabbe8a6255d7e7d","earlier_helper_donor":"210ae1c68db4f26908094d3a831105f7bab9fb85"};
  check("twenty exact source and metadata records",eq(Object.keys(input.records).sort(),Object.keys(pins).sort()));
  for(const [k,pin] of Object.entries(pins)){const r=input.records[k],z=id(r.content);check("raw identity "+k,r.git_blob===pin&&z.computed_git_blob===pin&&z.bytes===r.bytes&&z.sha256===r.sha256,{git_blob:pin,bytes:z.bytes});}
  const R=input.records,s=R.source.content,p=R.parent.content,f=R.foundation.content,audit=R.audit.content;
  const api=JSON.parse(R.api.content),types=JSON.parse(R.types.content),inv=JSON.parse(R.inverse.content),pa=JSON.parse(R.parent_api.content);
  const endpoint="actual196_two_eleven_three_four_high_cut_fifth_profile",parentEndpoint="actual196_two_eleven_three_four_high_cut_incoming_profile";
  const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCutFifthProfile";
  const h=header(s,endpoint),ph=header(p,parentEndpoint);
  const hp=h.slice(0,h.indexOf(" :\n    ∃")),php=ph.slice(0,ph.indexOf(" :\n    ∃"));
  check("unchanged full10 caller except endpoint name",hp===php.replace(parentEndpoint,endpoint)&&eq(argNames(hp),["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"]));
  check("full source API and type coincide",h===api.full_header&&h===types.full_public_header&&api.explicit_argument_count===10&&types.argument_count===10);
  check("trailing-space exact source/audit delimiters",h.endsWith(" ")&&count(s,h+":= by")===1&&count(s,h+" := by")===0&&count(audit,h.replace("theorem "+endpoint,"example")+":= by")===1&&api.proof_delimiter===":= by");
  check("full ten-argument imported application",audit.includes("  exact "+module+"."+endpoint+"\n    k d L hd hL h0 h1 h2 h3 hHigh")&&count(audit,"\nexample\n")===1);
  check("exact axiom-print declarations",s.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+module+"."+endpoint));
  check("two selected direct imports",eq(imports(s),[pa.module,"P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourHighCutFifthProfile"])&&eq(imports(audit),[module]));
  check("four options literal",eq(options(s),options(p))&&eq(options(audit),options(p))&&options(s).length===4);
  check("one new private width helper and one public theorem",count(s,"\nprivate theorem ")===1&&count(s,"\ntheorem ")===1&&count(s,input.private_width_helper)===1);
  check("no admitted proof or metaprogramming",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab)\b/.test(s));
  const pr=ph.slice(ph.indexOf("    ∃")).trimEnd(),nr=h.slice(h.indexOf("    ∃")).trimEnd();
  check("entire frozen91 result retained",nr.startsWith(pr+" ∧\n")&&api.parent_header_literal===ph);
  check("twenty-four parent and35 new outer facts",topCount(pr)===24&&topCount(nr)===35&&types.total_outer_result_conjuncts===35);
  check("original44dd22 facts remain within parent",pa.retained_parent_fact_count===22&&types.retained_original44dd_fact_count===22&&api.retained_original44dd_fact_count===22);
  check("same seven outer witnesses",eq(types.retained_outer_witnesses,["q","v","V","a","b","c","h"])&&eq(api.retained_outer_witnesses,types.retained_outer_witnesses));
  const oldReturn=p.match(/  exact ⟨([\s\S]*?)⟩\n\n#print axioms/);
  const actualObtain=s.match(/  obtain ⟨([\s\S]*?)⟩ :=\n    actual196_two_eleven_three_four_high_cut_incoming_profile/);
  const newReturn=s.match(/  exact ⟨([\s\S]*?)⟩\n\n#print axioms/);
  if(!oldReturn||!actualObtain||!newReturn)throw new Error("constructor extraction");
  const split=(x)=>x.split(",").map(z=>z.trim());
  check("all31 original parent bindings retained on obtain",eq(split(oldReturn[1]),input.expected_parent_bindings)&&eq(split(actualObtain[1]),input.expected_parent_bindings)&&input.expected_parent_bindings.length===31);
  check("same31 constructor fields plus11 exact additions",eq(split(newReturn[1]),[...input.expected_parent_bindings,...input.expected_added_bindings])&&split(newReturn[1]).length===42);
  check("parent invoked once with original10 arguments",count(s,"    "+parentEndpoint+"\n      k d L hd hL h0 h1 h2 h3 hHigh")===1);
  check("no replacement canonical rows or destructive clock obtain",!s.includes("canonical_exists")&&!s.includes("Classical.choose")&&!s.includes("rcases hclock")&&s.includes("  obtain ⟨"));
  const gh=R.generic_fifth_header.content.trimEnd();
  check("exact generic full17 header in source and audit",count(R.generic_fifth.content,gh+" := by")===1&&count(R.generic_fifth_audit.content,gh.replace(/^theorem \S+/,"example")+" := by")===1);
  check("generic17 caller exact",eq(argNames(gh.slice(0,gh.indexOf(" :\n    q 4"))),["v","q","t","V","Q","hv","hq","ht","hVQ","hvq","hW","hqt","h0","h1","h2","h3","hhigh"]));
  check("generic source only imports15e",eq(imports(R.generic_fifth.content),["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenThreeFourIncomingProfile"]));
  check("same supplied target and17 application positions",s.includes("    two_incoming_two_eleven_three_four_high_cut_fifth_profile\n      (columnSum v V) (columnSum q L) (columnSum d L) V L\n      hvAdm hqAdm hTarget hvQ hvq hRoom hTargetJoin h0 h1 h2 h3 hTargetHigh")&&eq(api.generic_supplier.arguments,input.expected_generic17_arguments)&&input.expected_generic17_arguments.length===17);
  check("actual target admissibility from canonical d",s.includes("(NormalizationBridge.canonical_admissible (orbit 196 k) d L hd)")&&s.includes("simpa only [hQL] using\n      (NormalizationBridge.canonical_admissible"));
  check("same-target full join transported by exact width",s.includes("∀ i, i < nextWidth (columnSum q L) L →\n        nextColumns (columnSum q L) L i = columnSum d L i")&&s.includes("exact hqd i (by omega)"));
  check("actual high cut transported without new premise",s.includes("carry (columnSum d L) (nextWidth (columnSum q L) L-4) = 1")&&s.includes("simpa only [hQL] using hHigh"));
  check("six-column generic guard derived internally",s.includes("have hRoom : 6 ≤ nextWidth (columnSum q L) L := by omega")&&api.same_target_transport.replacement_row===false);
  const gResult=gh.slice(gh.indexOf(" :\n    q 4")+3).trim();
  const specialized=gResult.replace(/\b(v|q|t|Q)\b/g,x=>({v:"(columnSum v V)",q:"(columnSum q L)",t:"(columnSum d L)",Q:"L"})[x]);
  const aResult=api.fifth_scalar_facts.join(" ∧ ")+" ∧ "+api.fifth_correlated_port;
  check("all generic fifth facts specialized literally",api.fifth_scalar_facts.length===8&&norm(specialized)===norm(aResult));
  const appended=" ∧ "+api.fifth_scalar_facts.join(" ∧ ")+" ∧ ("+api.fifth_correlated_port+") ∧ 12 ≤ L ∧ 17 ≤ k";
  check("exact parent result plus fifth facts and bounds",norm(nr)===norm(pr+appended));
  check("correlated port remains an internal existential",types.nested_port_witness==="e"&&types.nested_port_fact_count===4&&nr.includes("(∃ e : Nat, e ≤ 1")&&!hp.includes("(e :"));
  check("no new scalar enumeration or clock proof",input.operations.new_scalar_enumeration===0&&!s.includes("fin_cases")&&s.includes("two_incoming_two_eleven_three_four_high_cut_fifth_profile"));
  check("same v width helper called with exact five facts",s.includes("paired_fifth_high_cut_width v V hV8 hv3 hv4 hvLow5 hvHigh5")&&s.includes("have hV8 : 8 ≤ V := by omega"));
  check("explicit exhaustive short-width cases",input.private_width_helper.includes("have hcases : V = 8 ∨ V = 9 ∨ V = 10 := by omega")&&input.private_width_helper.includes("by_cases hwide : 11 ≤ V"));
  check("accepted symmetry interface",f.includes("theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L) :\n    columnSum d L i = columnSum d L (L - 1 - i) := by"));
  check("width8 mirror equates4 and9",8-1-3===4&&input.private_width_helper.includes("columnSum_symmetric v V 3 (by omega)")&&input.private_width_helper.includes("have hImpossible : (4 : Nat) = 9"));
  check("accepted odd-center interface",f.includes("theorem odd_center_input (d : Nat → Nat) (k : Nat) :\n    columnSum d (2 * k + 1) k = 2 * d k := by"));
  check("width9 center is even",2*4+1===9&&9%2===1&&input.private_width_helper.includes("simpa only [h9] using odd_center_input v 4")&&input.private_width_helper.includes("columnSum v V 4 = 2 * v 4"));
  check("width10 same carry cut contradicts",10-5===5&&input.private_width_helper.includes("have hIndex : V-5 = 5 := by omega")&&input.private_width_helper.includes("simpa only [hIndex, hLow] using hHigh"));
  check("width and age use derived rather than caller bounds",s.includes("have hL12 : 12 ≤ L := by omega")&&s.includes("have hk17 : 17 ≤ k := by omega")&&!/\((hk|hAge)\s*:/.test(hp));
  check("accepted actual196 quantitative width supplier",f.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by")&&s.includes("DecimalWidthGrowth.numeric196_width_bounds k"));
  check("literal same-target width transport296",input.literal_same_target_width_transport.length===296&&count(s,input.literal_same_target_width_transport)===1&&count(p,input.literal_same_target_width_transport)===1&&2*12-7===17);
  check("canonical admissibility exact accepted type",f.includes("theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : Admissible L (columnSum d L) := by"));
  const closureKey=["source","parent","actual44dd","generic15e","clock","foundation","generic_fifth"];
  check("seven-source closed graph",api.source_import_closure.length===7&&eq(api.source_import_closure.map(x=>x.source),closureKey.map(k=>pins[k])));
  for(let i=0;i<7;i++)check("exact imports "+closureKey[i],eq(imports(R[closureKey[i]].content),api.source_import_closure[i].imports));
  check("parent independent72 exact source/interface",JSON.parse(R.parent_peer.content).source===pins.parent&&api.parent_independent72===pins.parent_peer&&api.parent_full10_audit===pins.parent_audit&&api.parent_full10_type===pins.parent_types);
  check("generic fifth native authority remains pending",api.generic_supplier.status==="UNCOMPILED_SOURCE_ONLY"&&api.generic_supplier.independent_peer===null);
  check("limited corollary observation is qualified",input.held_corollary_check.exhaustive_repository_absence_claim===false&&input.held_corollary_check.exact_corollary_found===false);
  const apply=(body,st,reverse=false)=>{const remove=reverse?st.insert:st.remove,insert=reverse?st.remove:st.insert;if(body.slice(st.position,st.position+remove.length)!==remove)throw new Error("stage mismatch");return body.slice(0,st.position)+insert+body.slice(st.position+remove.length);};
  const selected=["source","api","types","audit"];let stages=0;
  for(let i=0;i<4;i++){const file=inv.files[i];let x=file.before;for(const st of file.stages){x=apply(x,st);stages++;}let y=file.after;for(const st of [...file.stages].reverse())y=apply(y,st,true);check("complete creation/inverse "+selected[i],file.before===""&&x===file.after&&y===file.before&&file.after===R[selected[i]].content&&id(file.before).computed_git_blob===file.before_git_blob&&id(file.after).computed_git_blob===file.after_git_blob);}
  let hh=inv.public_header.before;for(const [i,st] of inv.public_header.stages.entries()){check("complete header stage "+i,hh===st.before&&apply(hh,st)===st.after&&apply(st.after,st,true)===st.before);hh=st.after;}
  check("four creations and two header stages",inv.file_count===4&&stages===4&&inv.file_stage_count===4&&inv.header_stage_count===2&&inv.total_stages===6&&inv.public_header.before===ph&&hh===h&&inv.public_header.after===h);
  check("copied width block and new helper retained in inverse",inv.literal_parent_width_transport===input.literal_same_target_width_transport&&inv.new_private_width_helper===input.private_width_helper);
  check("source-only null native/base/key and zero operations",["native","base","run","accepted_key"].every(k=>api[k]===null)&&types.native===null&&inv.native===null&&Object.values(input.operations).every(x=>x===0));
  return {schema:"p196-actual21134-high-cut-fifth-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,source:pins.source,full_arguments:10,outer_witnesses:7,retained_parent_facts:24,total_outer_conjuncts:35,nested_port_facts:4,width_bound:12,age_bound:17,complete_files:4,header_stages:2,operations:input.operations,native:null};
}

