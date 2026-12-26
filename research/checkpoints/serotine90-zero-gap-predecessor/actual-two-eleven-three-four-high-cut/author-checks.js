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


function verifyActual21134HighCut(input) {
  const U=P196RawDataBytes, checks=[];
  const check=(name,ok,detail=null)=>{if(!ok)throw new Error("FAIL: "+name);checks.push({name,status:"PASS",detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=(s)=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const count=(s,needle)=>s.split(needle).length-1;
  const imports=(s)=>[...s.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]);
  const options=(s)=>[...s.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]);
  const header=(s,name)=>{const start=s.indexOf("theorem "+name);if(start<0)throw new Error("missing theorem "+name);const end=s.indexOf(":= by",start);if(end<0)throw new Error("missing proof delimiter "+name);return s.slice(start,end);};
  const binders=(h)=>[...h.slice(0,h.indexOf(" :\n    ∃")).matchAll(/\(([A-Za-z0-9_]+)\s*:/g)].map(x=>x[1]);
  const pins={
    source:"91c21b6357253517894d4d87632ff4f4421277b5",
    api:"270f04d0fe0341cd0cbfb8d35ce6e93f1a1cdc10",
    types:"99f0b84915d45b34133c031f693cfb0470af60c0",
    audit:"423ca50f9118b935b942af16f01ec6e5c184f983",
    inverse:"cceb4b5833abb4b2d8cf694d1c875eae0fa20a3c",
    parent:"44dd4841e51b088711318cb973336a81a4c92500",
    parent_peer:"970706039473d67026b905c6d5c31e30d6711a98",
    parent_audit:"f51618e84c2fa049044368fc567fa49d90d8ba58",
    generic:"15e214da28e9a557f919cde2f104b6cb99f9d033",
    generic_peer:"214f7ebe92c18d58377a693188b68efc07dd539a",
    clock:"5207a3b59edc247497c92b80195729de356335ed",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    R134:"3f2d1a5bcb983d41515878edcabbe8a6255d7e7d",
    earlier_helper_donor:"210ae1c68db4f26908094d3a831105f7bab9fb85"
  };
  check("fourteen exact literal records",eq(Object.keys(input.records).sort(),Object.keys(pins).sort()));
  for(const [name,pin] of Object.entries(pins)){
    const r=input.records[name],id=identity(r.content);
    check("exact raw identity: "+name,r.git_blob===pin&&id.computed_git_blob===pin&&id.bytes===r.bytes&&id.sha256===r.sha256,{git_blob:pin,bytes:id.bytes});
  }
  const R=input.records,s=R.source.content,p=R.parent.content,audit=R.audit.content,f=R.foundation.content;
  const api=JSON.parse(R.api.content),types=JSON.parse(R.types.content),inv=JSON.parse(R.inverse.content);
  const endpoint="actual196_two_eleven_three_four_high_cut_incoming_profile";
  const parentEndpoint="actual196_two_eleven_three_four_incoming_profile";
  const module="P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourHighCut";
  const h=header(s,endpoint),ph=header(p,parentEndpoint);
  const expectedArgs=["k","d","L","hd","hL","h0","h1","h2","h3","hHigh"];
  check("exact full10 declaration binders",eq(binders(h),expectedArgs));
  check("exact full9 parent binders",eq(binders(ph),expectedArgs.slice(0,9)));
  check("source API and complete public type agree",h===api.full_header&&h===types.full_public_header&&eq(api.explicit_arguments,expectedArgs)&&api.explicit_argument_count===10&&types.argument_count===10);
  check("explicit trailing-space boundary",h.endsWith(" ")&&input.boundary.header_trailing_space===true&&input.boundary.source_delimiter===":= by"&&count(s,h+":= by")===1&&count(s,h+" := by")===0);
  const auditHeader=h.replace("theorem "+endpoint,"example");
  check("full imported example literal boundary",count(audit,auditHeader+":= by")===1&&input.boundary.audit_delimiter===":= by"&&count(audit,auditHeader+" := by")===0);
  check("full imported example explicit ten arguments",audit.includes("  exact "+module+"."+endpoint+"\n    "+expectedArgs.join(" "))&&count(audit,"\nexample\n")===1);
  check("exact source and audit axiom prints",s.includes("#print axioms "+endpoint)&&audit.includes("#print axioms "+module+"."+endpoint));
  check("sole actual-parent import",eq(imports(s),["P196.Actual196NongrowthAdjacency.ZeroGapActualTwoElevenThreeFourIncomingProfile"]));
  check("audit imports the selected new module",eq(imports(audit),[module]));
  check("four parent options retained",eq(options(s),options(p))&&eq(options(s),options(audit))&&options(s).length===4);
  check("one public theorem and no generic helper",count(s,"\ntheorem ")===1&&!/^private (theorem|def) /m.test(s)&&!/^def /m.test(s));
  check("no admitted proof or meta command",!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab)\b/.test(s));
  const newPrem=h.slice(0,h.indexOf(" :\n    ∃")),oldPrem=ph.slice(0,ph.indexOf(" :\n    ∃"));
  check("only new caller premise is target high carry",newPrem===oldPrem.replace(parentEndpoint,endpoint)+"\n    (hHigh : carry (columnSum d L) (L-4) = 1)");
  check("no caller-age or extra representative premise",!/\((hk|q|v|V|hq|hv)\s*:/.test(newPrem)&&newPrem.includes("(hd : Canonical (orbit 196 k) d L)"));
  const oldResult=ph.slice(ph.indexOf("    ∃")).trimEnd(),newResult=h.slice(h.indexOf("    ∃")).trimEnd();
  check("entire parent result literal prefix",newResult===oldResult+" ∧\n      9 ≤ L ∧ 11 ≤ k");
  check("seven witnesses and22 old facts retained",eq(api.retained_witnesses,["q","v","V","a","b","c","h"])&&api.retained_parent_fact_count===22&&api.retained_fact_binding_order.length===22&&count(oldResult," ∧")===21&&count(newResult," ∧")===23);
  check("two appended bounds and24 total conjuncts",eq(api.additional_conclusions,["9 ≤ L","11 ≤ k"])&&api.total_conjuncts===24&&types.total_result_conjuncts===24);
  const obt=s.match(/  obtain ⟨([\s\S]*?)⟩ :=\n    actual196_two_eleven_three_four_incoming_profile\n      k d L hd hL h0 h1 h2 h3/);
  const ret=s.match(/  exact ⟨([\s\S]*?)⟩\n\n#print axioms/);
  if(!obt||!ret)throw new Error("parent application or constructor missing");
  const obtained=obt[1].split(",").map(x=>x.trim()),returned=ret[1].split(",").map(x=>x.trim());
  check("exact original29 obtain bindings",eq(obtained,input.expected_parent_bindings)&&obtained.length===29);
  check("exact same29 returned then two bounds",eq(returned,[...input.expected_parent_bindings,...input.expected_additional_bindings])&&returned.length===31);
  check("single complete parent invocation",count(s,"    "+parentEndpoint+"\n      k d L hd hL h0 h1 h2 h3")===1);
  check("no canonical row reconstruction",!s.includes("canonical_exists")&&!s.includes("Classical.choose")&&api.canonical_rows_replaced===false);
  check("public Foundation carry recurrence",f.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  const cuts=[0];for(let i=0;i<input.fixed_carry_input.length;i++){cuts.push(Math.floor((input.fixed_carry_input[i]+cuts[i])/10));check("fixed supplied-prefix carry cell "+i,cuts[i+1]===input.expected_fixed_cuts[i+1],{coefficient:input.fixed_carry_input[i],incoming:cuts[i],outgoing:cuts[i+1]});}
  check("exact four-cell input and complete five cuts",eq(input.fixed_carry_input,[2,11,3,4])&&eq(cuts,[0,0,1,0,0])&&eq(api.fixed_carry_computation.cuts,cuts));
  check("ordinary exact low-cut calculation",s.includes("have hLow4 : carry (columnSum d L) 4 = 0 := by\n    simp only [carry, h0, h1, h2, h3] <;> rfl"));
  check("width-eight boundary identified on same target",s.includes("have hIndex : L-4 = 4 := by omega")&&s.includes("simpa only [hIndex] using hLow4")&&8-4===4);
  check("explicit width dichotomy and contradiction",s.includes("by_cases hwide : 9 ≤ L")&&s.includes("have hZeroAtHigh : carry (columnSum d L) (L-4) = 0 := by")&&api.sole_additional_premise==="carry (columnSum d L) (L-4) = 1");
  check("accepted width-bound supplier full type",f.includes("theorem numeric196_width_bounds (K : Nat) :\n    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧\n      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by"));
  check("accepted canonical width uniqueness full type",f.includes("theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)\n    (hc : Canonical n d L) : decimalLength n = L := by"));
  check("same-d width transport literal from parent",input.literal_same_target_width_transport.length===296&&count(s,input.literal_same_target_width_transport)===1&&count(p,input.literal_same_target_width_transport)===1);
  check("same actual time width call then derived age",s.includes("DecimalWidthGrowth.numeric196_width_bounds k")&&s.includes("have hk11 : 11 ≤ k := by omega")&&2*9-7===11);
  check("R134 inlet source has precise branch",R.R134.content.includes("(r = 9 ∧ z = 4 ∧ h = 1)")&&R.R134.content.includes("(columnSum a W) 2, (columnSum a W) 3] = [2, 11, 3, z]"));
  check("R134 is connection only and not imported",api.inherited_R134_connection.source===R.R134.git_blob&&api.inherited_R134_connection.imported_here===false&&api.inherited_R134_connection.native_authority_claim===false&&!imports(s).some(x=>x.includes("FiveTwoSeven")));
  check("bounded held-source duplicate observation",eq(input.limited_duplicate_scope,["parent","generic","foundation","earlier_helper_donor","R134"])&&input.limited_duplicate_scope.every(k=>!R[k].content.includes("theorem "+endpoint))&&api.held_source_duplicate_check.exhaustive_repository_absence_claim===false);
  check("new math scope correctly labeled",api.new_generic_scalar_or_clock_lemmas===0&&!Object.prototype.hasOwnProperty.call(api,"new_scalar_or_clock_proofs")&&api.fixed_carry_computation.candidate_enumeration===0);
  check("five-node source import closure exact",api.source_import_closure.length===5&&eq(api.source_import_closure.map(x=>x.source),[pins.source,pins.parent,pins.generic,pins.clock,pins.foundation]));
  const closureKeys=["source","parent","generic","clock","foundation"];
  for(let i=0;i<5;i++)check("actual imports match closure: "+closureKeys[i],eq(imports(R[closureKeys[i]].content),api.source_import_closure[i].imports));
  const parentPeer=JSON.parse(R.parent_peer.content),genericPeer=JSON.parse(R.generic_peer.content);
  check("unchanged parent full9 source/audit review",parentPeer.selected_source===pins.parent&&api.parent_full9_audit===pins.parent_audit&&api.parent_peer77===pins.parent_peer&&ph===api.parent_header_literal&&R.parent_audit.content.includes(ph.replace("theorem "+parentEndpoint,"example")+":= by"));
  check("generic remains source-reviewed native-pending",genericPeer.source===pins.generic&&genericPeer.native.status==="UNCOMPILED_SOURCE_ONLY"&&genericPeer.native.run===null&&genericPeer.native.accepted_keys===null);
  check("Clock and Foundation accepted sources distinguished",api.source_import_closure[3].status==="PREVIOUSLY_ACCEPTED_NATIVE239"&&api.source_import_closure[4].status==="PREVIOUSLY_ACCEPTED"&&api.source_import_closure[3].accepted_key==="6e6e2836c59bbdb843e6f3efbded3e21941f7a037fb953e5f9c504350b76c5d9"&&api.source_import_closure[4].accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7");
  check("four complete creation records",inv.file_count===4&&inv.files.length===4&&inv.files.every(x=>x.before===""));
  const selectedFiles=[R.source,R.api,R.types,R.audit];
  let fileStages=0;
  const apply=(body,stage,reverse)=>{const remove=reverse?stage.insert:stage.remove,insert=reverse?stage.remove:stage.insert;if(!Number.isSafeInteger(stage.position)||stage.position<0||body.slice(stage.position,stage.position+remove.length)!==remove)throw new Error("invalid literal stage "+stage.label);return body.slice(0,stage.position)+insert+body.slice(stage.position+remove.length);};
  for(let i=0;i<inv.files.length;i++){
    const file=inv.files[i];let forward=file.before;for(const stage of file.stages){forward=apply(forward,stage,false);fileStages++;}
    let reverse=file.after;for(const stage of [...file.stages].reverse())reverse=apply(reverse,stage,true);
    check("complete file forward/inverse "+i,forward===file.after&&reverse===file.before&&file.after===selectedFiles[i].content&&identity(file.before).computed_git_blob===file.before_git_blob&&identity(file.after).computed_git_blob===file.after_git_blob,{path:file.path,stages:file.stages.length});
  }
  let hh=inv.public_header.before;for(const [i,stage] of inv.public_header.stages.entries()){check("header stage "+i,hh===stage.before&&apply(hh,stage,false)===stage.after&&apply(stage.after,stage,true)===stage.before);hh=stage.after;}
  check("three full-header stages exact endpoints",inv.public_header.before===ph&&hh===h&&inv.public_header.after===h&&inv.public_header.stages.length===3);
  check("five file and three header stages",fileStages===5&&inv.file_stage_count===5&&inv.header_stage_count===3&&inv.total_stages===8);
  check("metadata-only wording correction exact",inv.metadata_correction.after===R.api.content&&identity(inv.metadata_correction.before).computed_git_blob==="086b158711318214dc3fda81055320e5a4230866"&&inv.metadata_correction.after_git_blob===pins.api&&JSON.parse(inv.metadata_correction.before).new_scalar_or_clock_proofs===0);
  check("source-only no activation authority",["native","base","run","accepted_key"].every(k=>api[k]===null)&&types.native===null&&inv.native===null);
  check("all prohibited operation counters zero",Object.values(input.operations).every(x=>x===0)&&inv.provider_acquisitions===0&&inv.ref_changes===0);
  check("frozen parent retained and no mutation",inv.parent_source_unchanged===pins.parent&&inv.original_parent_result_preserved===true&&api.parent_source===pins.parent);
  return {schema:"p196-actual21134-high-cut-author-checks-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,source:pins.source,full_arguments:10,retained_witnesses:7,retained_parent_facts:22,total_result_conjuncts:24,source_delimiter:":= by",header_trailing_space:true,fixed_cuts:cuts,file_stages:fileStages,header_stages:3,operations:input.operations,native:null};
}

