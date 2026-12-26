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

function verifyForwardRestriction(input) {
  const U=P196RawDataBytes, checks=[];
  function check(name,pass,detail) { if(!pass) throw Error(name+": "+JSON.stringify(detail)); checks.push({name,pass:true}); }
  function id(s){return U.rawIdentity(U.utf8Encode(s));}
  function parseHeader(s,name,kind="theorem"){
    const start=s.indexOf(kind+" "+name),end=s.indexOf(" := by\n",start);
    if(start<0||end<0)throw Error("Missing full header "+name);
    const h=s.slice(start,end);let pos=(kind+" "+name).length;const names=[],binders=[];
    while(pos<h.length){while(/\s/.test(h[pos]||""))pos++;if(h[pos]!=="(")break;
      let depth=0,k=pos;
      do{if(h[k]==="(")depth++;if(h[k]===")")depth--;k++;if(k>h.length)throw Error("Binder balance");}while(depth);
      const body=h.slice(pos+1,k-1),colon=body.indexOf(":");if(colon<0)throw Error("Binder type");
      const ns=body.slice(0,colon).trim().split(/\s+/);names.push(...ns);binders.push(h.slice(pos,k));pos=k;
    }
    while(/\s/.test(h[pos]||""))pos++;
    if(h[pos]!==":")throw Error("Missing result separator");
    return {header:h,names,binders,result:h.slice(pos+1)};
  }
  const files=input.files,api=JSON.parse(files["PublicAPI.json"]),cl=JSON.parse(files["SourceClosure.json"]);
  const g=files["ZeroGapSource35FirstDepartureRestriction.lean.txt"],a=files["ZeroGapActualSource35FirstDepartureRestriction.lean.txt"];
  const ga=files["ImportedGenericAudit.lean.txt"],aa=files["ImportedActualAudit.lean.txt"];
  check("exact selected generic",id(g).computed_git_blob==="00b8a5a9717558a1328628f48ded922fe4ca86e8");
  check("exact selected actual",id(a).computed_git_blob==="bd61465447976ca08b85d59c4fddc560e0a98f8f");
  const gh=parseHeader(g,api.generic.theorem),ah=parseHeader(a,api.actual.theorem);
  check("generic full30",gh.names.length===30&&api.generic.explicit_arguments===30);
  check("actual full13",ah.names.length===13&&api.actual.explicit_arguments===13);
  check("generic complete header",gh.header===api.generic.full_header);
  check("actual complete header",ah.header===api.actual.full_header);
  check("profile definition exact",g.includes(api.generic.profile_definition));
  check("generic audit complete full type",ga.includes(gh.header.replace("theorem "+api.generic.theorem,"example")));
  check("actual audit complete full type",aa.includes(ah.header.replace("theorem "+api.actual.theorem,"example")));
  check("generic full application",ga.includes("v q p d r V W i hv hq hp hd hr hvG hqNG hpNG hdNG hWidth\n    hvq hqp hpd hdr hRoom hState hProfile hi5 hdLow3 hdHigh3 hrHigh3 hNines"));
  check("actual full application",aa.includes("k d W hd hW h0 h1 h2 h3 r hr hr2 hrHigh3"));
  for(const [name,body] of Object.entries(files).filter(([name])=>name.endsWith(".lean.txt"))){
    check(name+" explicit implicit policy",body.includes("set_option autoImplicit false"));
    check(name+" unchanged heartbeat bound",body.includes("set_option maxHeartbeats 4000000"));
    check(name+" no proof bypass",!(/\b(?:sorry|admit|native_decide|unsafe)\b|^\s*(?:axiom|constant)\s/m.test(body)));
  }
  check("generic no unimported Clock namespace",!ga.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"));
  check("actual profile namespaces",aa.includes("open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock")&&aa.includes("open P196.Actual196NongrowthAdjacency.ZeroGapSource35FirstDepartureRestriction"));
  check("generic exactly one public theorem",(g.match(/^theorem /gm)||[]).length===1);
  check("actual exactly one public theorem",(a.match(/^theorem /gm)||[]).length===1);
  const ph=parseHeader(input.parent.actual_source,"actual196_five_two_seven_nine_first_departure");
  check("old nine callers retained",JSON.stringify(ah.names.slice(0,9))===JSON.stringify(ph.names)&&ph.names.length===9);
  check("old typed caller groups retained",JSON.stringify(ah.binders.slice(0,ph.binders.length))===JSON.stringify(ph.binders));
  check("exact four new forward callers",JSON.stringify(ah.names.slice(9))===JSON.stringify(["r","hr","hr2","hrHigh3"]));
  const suffix=" ∧\n        ForwardFifteenDepartureProfile (columnSum v V) (columnSum q W)\n          (columnSum p W) (columnSum d W) (columnSum r W) W i";
  check("whole old65-fact result retained",ah.result===ph.result+suffix);
  const oldTuple=input.inverse.actual_parent_tuple,newTuple=input.inverse.actual_new_tuple;
  check("old76 tuple components",oldTuple.slice(1,-1).split(",").length===76);
  check("new77 tuple components",newTuple.slice(1,-1).split(",").length===77);
  check("exact tuple extension",newTuple===oldTuple.slice(0,-1)+", hForwardProfile⟩");
  check("actual same tuple obtained",a.includes("obtain "+oldTuple+" :="));
  check("actual same tuple returned",a.includes("exact "+newTuple));
  check("old parent tuple body",input.parent.actual_source.includes("exact "+oldTuple));
  check("complete inverse headers",input.inverse.actual_parent_header===ph.header&&input.inverse.actual_new_header===ah.header);
  check("seven complete creations",input.inverse.creations.length===7&&Object.keys(files).length===7);
  for(const c of input.inverse.creations){check("whole creation "+c.filename,c.before===null&&c.after===files[c.filename]);}
  check("no canonical mutation",input.inverse.canonical_source_paths_written.length===0);
  check("no runtime action",input.inverse.runtime_actions.length===0);
  check("closed18 source graph",cl.module_count===18&&cl.topological.length===18&&Object.keys(input.sources).length===18);
  const seen=new Set();
  for(const n of cl.topological){
    const body=input.sources[n.module];check("whole source "+n.module,typeof body==="string");
    const got=id(body);check("source identity "+n.module,got.bytes===n.bytes&&got.computed_git_blob===n.computed_git_blob&&got.sha256===n.sha256);
    const imports=[...body.matchAll(/^import (P196[^\s]+)$/gm)].map(x=>x[1]);
    check("exact imports "+n.module,JSON.stringify(imports)===JSON.stringify(n.imports));
    check("topological imports "+n.module,imports.every(x=>seen.has(x)));
    seen.add(n.module);
  }
  check("generic selected in closure",input.sources[api.generic.module]===g);
  check("actual selected in closure",input.sources[api.actual.module]===a);
  check("exact old parent source",id(input.parent.actual_source).computed_git_blob==="643057d6a4f06490c09a3438864e093ece3d9320");
  check("same first-departure parent",input.sources["P196.Actual196NongrowthAdjacency.ZeroGapActualFiveTwoSevenNineFirstDeparture"]===input.parent.actual_source);
  check("same sixteen supplier",id(input.sources["P196.Actual196NongrowthAdjacency.ZeroGapSixteenDepartureNextTargetLow"]).computed_git_blob==="50aea3e723c81869faf7758b1f6447c1acac1270");
  check("no source35 imported selector",cl.topological.every(x=>!x.module.includes("Source35")||[api.generic.module,api.actual.module].includes(x.module)));
  check("source35 supplied time",ah.header.includes("(hr : Canonical (orbit 196 (k+1)) r W)"));
  check("source35 supplied next column",ah.header.includes("(hr2 : columnSum r W 2 = 15)"));
  check("source35 supplied reflected port",ah.header.includes("(hrHigh3 : carry (columnSum r W) (W-3) = 1)"));
  check("numeric SAME output uniqueness",a.includes("canonical_next_no_overflow (orbit 196 k) d W hd hdNG")&&a.includes("value_injective (output (columnSum d W)) r W"));
  check("exact orbit successor",a.includes("have hTime : step (orbit 196 k) = orbit 196 (k+1) := rfl"));
  check("actual complete forward join",a.includes("have hdr : ∀ j, j < W →")&&a.includes("nextColumns (columnSum d W) W j = columnSum r W j"));
  check("actual reflected3 derived",a.includes("have hdHigh3 : carry (columnSum d W) (W-3) = 1 := by omega")&&a.includes("rw [hdr 2 (by omega), hr2, hdLow3, h2, hdLow2, hReflect2] at hForward2"));
  check("finite corridor induction",g.includes("have hRun : ∀ n, 3+n ≤ i →")&&g.includes("induction n with"));
  check("same physical d lower and reflected ports",g.includes("forward_nine_ports d r W i hd hr hdNG hdr")&&g.includes("obtain ⟨hDLowI, hDHighI, hRHighI⟩"));
  check("fourteen no independent bits",g.includes("have hAlphaZero : carry q (W-(i+1)) = 0")&&g.includes("have hBetaOne : carry p (W-(i+1)) = 1"));
  check("sixteen exact supplier applied",g.includes("sixteen_departure_target_nine_next_low v q p d V W i")&&g.includes("hStateOriginal hProfileOriginal hSixteen hNine"));
  check("sixteen next range physical",g.includes("folded_carry_transition d W (i+1) hjW hd.2.2.2.1"));
  check("seventeen actual following row contradiction",g.includes("have hNotSeventeen : v i ≠ 17")&&g.includes("have hRLower : 9 ≤ r i"));
  check("actual delta not fixed",api.generic.profile_definition.includes("let δ := carry d (W-(i+1))")&&api.generic.profile_definition.includes("r i = 8+4*α+2*β+δ"));
  check("exact remaining values",api.generic.profile_definition.includes("(v i = 14 ∨ v i = 18)"));
  const bounds=[["fifteen maximum d",2+2+1,5],["sixteen maximum d",6+2+1,9],
    ["seventeen maximum d",10+2+1,13],["seventeen maximum r",2*13+1-20,7],
    ["eighteen minimum d",14,14],["eighteen maximum d",14+2+1,17],
    ["eighteen maximum r",8+4+2+1,15],["nine forward emission",18+1-10,9],
    ["reflected carry lower bound",Math.floor(9/10),0]];
  for(const [name,actual,expected]of bounds)check("fixed affine bound: "+name,actual===expected);
  check("status no native admission",api.status==="SOURCE_ONLY_NATIVE_PENDING"&&cl.native===null);
  return {schema:"p196-source35-forward-departure-author-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    checks_passed:checks.length,checks,selected:{generic:id(g),actual:id(a)},full_arguments:[30,13],
    closure_nodes:18,old_facts:65,old_tuple_components:76,new_tuple_components:77,
    result:{possible_first_v:[14,18],excluded:[15,16,17],actual_delta_fixed:false,matching_forward_row_required:true},
    qualifications:{lean_compiled:false,independent_peer:false,global_selector:false,branch_occurrence:false,scalar_census:false,source35_imported:false,old_proof_reexecution:0}};
}
