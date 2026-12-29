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

function run(input) {
  function stripComments(s) {
    let out="", i=0, block=0, line=false;
    while (i<s.length) {
      if (line) { if(s[i]==="\n"){line=false;out+="\n";} else out+=" "; i++; continue; }
      if (block) { if(s.slice(i,i+2)==="/-"){block++;out+="  ";i+=2;} else if(s.slice(i,i+2)==="-/"){block--;out+="  ";i+=2;} else {out+=s[i]==="\n"?"\n":" ";i++;} continue; }
      if(s.slice(i,i+2)==="/-"){block=1;out+="  ";i+=2;continue;}
      if(s.slice(i,i+2)==="--"){line=true;out+="  ";i+=2;continue;}
      out+=s[i++];
    }
    if(block)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"");
  function colonAt(s,start) {
    const pairs={"(":")","[":"]","{":"}"}, stack=[];
    for(let i=start;i<s.length;i++){
      const c=s[i];if(pairs[c])stack.push(pairs[c]);else if([")","]","}"].includes(c)){if(stack.pop()!==c)throw Error("Unbalanced binders");}
      else if(c===":"&&stack.length===0)return i;
    } throw Error("Missing top-level result colon");
  }
  function names(header){
    const groups=[];let i=0;
    while(i<header.length){
      if(/\s/.test(header[i])){i++;continue;}
      if(header[i]!=="(")throw Error("Unexpected explicit header token");
      const start=++i;let depth=1;
      while(i<header.length&&depth){if(header[i]==="(")depth++;if(header[i]===")")depth--;i++;}
      if(depth)throw Error("Unclosed binder");
      const inner=header.slice(start,i-1), colon=inner.indexOf(":");
      if(colon<0)throw Error("Untyped binder");
      groups.push(...inner.slice(0,colon).trim().split(/\s+/));
    } return groups;
  }
  function theorem(body,name){
    const s=stripComments(body), re=new RegExp("\\btheorem\\s+"+name+"\\b","g"), ms=[...s.matchAll(re)];
    if(ms.length!==1)throw Error("Expected unique theorem "+name);
    const start=ms[0].index+ms[0][0].length, colon=colonAt(s,start), end=s.indexOf(" := by",colon);
    if(end<0)throw Error("Missing theorem proof delimiter "+name);
    const print=s.indexOf("\n#print axioms",end);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),proof:s.slice(end+6,print<0?s.length:print),names:names(s.slice(start,colon))};
  }
  function audit(body,name){
    const s=stripComments(body), m=/\bexample\b/.exec(s);if(!m)throw Error("Missing audit example");
    const start=m.index+m[0].length,colon=colonAt(s,start),marker=" :=\n  "+name,end=s.indexOf(marker,colon);
    if(end<0)throw Error("Missing terminal audit application "+name);
    return {header:s.slice(start,colon).trim(),result:s.slice(colon+1,end).trim(),application:s.slice(end+4,s.indexOf("\n#print",end)).trim(),names:names(s.slice(start,colon))};
  }
  function balancedAt(s,start){
    if(s[start]!=="(")throw Error("Expected parenthesized result");
    let depth=0;
    for(let i=start;i<s.length;i++){if(s[i]==="(")depth++;if(s[i]===")"&&--depth===0)return {inner:s.slice(start+1,i),end:i+1};}
    throw Error("Unbalanced result");
  }
  function outerConjunction(s){
    const a=balancedAt(s,0),tail=s.slice(a.end).trim();if(!tail.startsWith("∧"))throw Error("Missing outer conjunction");
    const btxt=tail.slice(1).trim(),b=balancedAt(btxt,0);if(b.end!==btxt.length)throw Error("Trailing result after outer conjunction");
    return [a.inner,b.inner];
  }

 const checks=[],need=(p,m)=>{if(!p)throw Error(m);};
 function check(id,f){try{checks.push({id,pass:true,detail:f()});}catch(e){checks.push({id,pass:false,error:String(e.message||e)});}}
 const body=r=>{const x=input.records.find(x=>x.role===r);need(x,"Missing "+r);return x.body;};
 const source=body("new_source"),clean=stripComments(source),aud=stripComments(body("new_audit"));
 function decl(name,text=source){const p=theorem(text,name),s=stripComments(text),i=s.indexOf(" := by",s.indexOf("theorem "+name))+6,rest=s.slice(i),m=/\n(?:private theorem|theorem|#print|end)\b/.exec(rest);p.proof=m?rest.slice(0,m.index):rest;return p;}
 const labels=["S","Q","U","V","R","G","E","B","D","P"];
 function rev(n){return BigInt(n.toString().split("").reverse().join(""));}
 function numeric(n){const digits=n.toString().split("").reverse().map(Number),w=digits.length,q=digits.map((d,i)=>d+digits[w-1-i]),c=[0];for(const a of q)c.push(Math.floor((a+c[c.length-1])/10));return{n,w,q,c,next:n+rev(n),r9:Number(n%9n),r11:Number(n%11n),r99:Number(n%99n),pal:n===rev(n)};}
 const data=labels.map(label=>{const d=new RegExp("abbrev d"+label+" : Nat → Nat := digitsOf (\\d+)").exec(clean),q=new RegExp("abbrev q"+label+" : Nat → Nat := columnSum d"+label+" (\\d+)").exec(clean);need(d&&q,"Missing definition "+label);const r=numeric(BigInt(d[1]));need(r.w===Number(q[1]),"Wrong width "+label);r.label=label;return r;});
 const byLabel=Object.fromEntries(data.map(r=>[r.label,r])),conj=a=>norm(a.join(" ∧ "));
 check("01_exact_raw_custody",()=>{input.records.forEach(r=>{const p=P196RawDataBytes.rawIdentity(P196RawDataBytes.utf8Encode(r.body));need(p.computed_git_blob===r.git_blob&&p.sha256===r.sha256&&p.bytes===r.bytes,"Raw identity "+r.role);});need(input.records.length===6,"Provider count");return{bodies:6,all_exact:true};});
 check("02_imports_fourteen_headers_and_full_audits",()=>{const imports=[...clean.matchAll(/^import (.+)$/gm)].map(m=>m[1]);need(JSON.stringify(imports)===JSON.stringify(["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]),"Imports");const names=[...clean.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]);need(JSON.stringify(names)===JSON.stringify(input.expected_public),"Theorem names");const xs=[...aud.matchAll(/^example\s*:\s*([\s\S]*?) :=\s*\n\s*(\w+)\s*(?=\n|$)/gm)];need(xs.length===14,"Audit count");xs.forEach((m,i)=>{need(m[2]===names[i],"Audit endpoint");const p=decl(names[i]);need(p.names.length===0&&norm(m[1])===norm(p.result),"Audit statement "+names[i]);});return{public:14,audits:14,caller_premises:0};});
 check("03_ten_canonical_rows_and_nine_numeric_steps",()=>{need(data[0].n===10024700000000000000000000599474n,"Seed");for(let i=0;i<9;i++)need(data[i].next===data[i+1].n,"Edge "+i);need(norm(decl("canonical_rows").result)===conj(data.map(r=>"Canonical "+r.n+" d"+r.label+" "+r.w)),"Canonical statements");need(norm(decl("numeric_steps").result)===conj(data.slice(0,9).map(r=>"step "+r.n+" = "+r.next)),"Step statements");need((decl("canonical_rows").proof.match(/refine ⟨by decide, \?_, by decide, by decide⟩/g)||[]).length===10,"Canonical proof count");return{widths:data.map(r=>r.w),edges:9};});
 check("04_every_folded_row_and_carry",()=>{const expected=data.flatMap(r=>["List.ofFn (fun i : Fin "+r.w+" => q"+r.label+" i.val) = ["+r.q.join(", ")+"]","List.ofFn (fun i : Fin "+(r.w+1)+" => carry q"+r.label+" i.val) = ["+r.c.join(", ")+"]"]);need(norm(decl("folded_rows_and_carries").result)===conj(expected),"Vectors");return{column_values:data.reduce((s,r)=>s+r.w,0),carry_values:data.reduce((s,r)=>s+r.w+1,0)};});
 check("05_all_nine_active_maps",()=>{const expected=data.slice(0,9).map((r,i)=>"(∀ i, i < "+data[i+1].w+" → nextColumns q"+r.label+" "+r.w+" i = q"+data[i+1].label+" i)");need(norm(decl("complete_transition_maps").result)===conj(expected),"Map statements");for(let i=0;i<9;i++){const r=data[i],ds=r.q.map((a,j)=>(a+r.c[j])%10);if(r.c[r.w])ds.push(r.c[r.w]);need(ds.map((a,j)=>a+ds[ds.length-1-j]).join()===data[i+1].q.join(),"Word/integer disagreement "+i);}return{complete_maps:9,dynamics_agree:true};});
 check("06_clock_and_all_local_ports",()=>{const expected=data.map(r=>"(carry q"+r.label+" "+r.w+" = "+r.c[r.w]+" ∧ nextWidth q"+r.label+" "+r.w+" = "+String(r.next).length+")");need(norm(decl("growth_bits").result)===conj(expected),"Growth statements");const ports=decl("local000_and_terminal_ports").result.split("∧").map(x=>x.trim());for(const s of ports){let m;if((m=/^q([SQUVRGEBDP]) (\d+) = (\d+)$/.exec(s)))need(byLabel[m[1]].q[+m[2]]===+m[3],"Port "+s);else if((m=/^carry q([SQUVRGEBDP]) (\d+) = (\d+)$/.exec(s)))need(byLabel[m[1]].c[+m[2]]===+m[3],"Carry "+s);else if((m=/^(\d+) ≤ q([SQUVRGEBDP]) (\d+)$/.exec(s)))need(+m[1]<=byLabel[m[2]].q[+m[3]],"Lower "+s);else if((m=/^q([SQUVRGEBDP]) (\d+) ≤ (\d+)$/.exec(s)))need(byLabel[m[1]].q[+m[2]]<=+m[3],"Upper "+s);else throw Error("Unparsed port "+s);}need(data.slice(0,8).map(r=>r.c[r.w]).join("")==="01000100","Clock");return{ports:ports.length,clock:"01000100",U3:13,G_prefix:[10,9,9],D2:0,D_carry:0};});
 check("07_full_exact_iterate_maps",()=>{const maps=[{a:2,b:5,k:3},{a:5,b:7,k:2},{a:5,b:8,k:3},{a:0,b:8,k:8},{a:0,b:9,k:9}],expected=maps.map(({a,b,k})=>"((iterPairs q"+labels[a]+" "+data[a].w+" "+k+").1 = "+data[b].w+" ∧ (∀ i, i < "+data[b].w+" → (iterPairs q"+labels[a]+" "+data[a].w+" "+k+").2 i = q"+labels[b]+" i))");need(norm(decl("complete_iterate_maps").result)===conj(expected),"Iterate contracts");const p=decl("complete_iterate_maps").proof;for(const {a,b,k} of maps)need(p.includes("exact_iterate_map "+data[a].n+" "+data[b].n+" d"+labels[a]+" d"+labels[b]+" "+data[a].w+" "+data[b].w+" "+k),"Wrong iterate application");const h=decl("exact_iterate_map").proof;need(h.includes("iterPairs_representation n a (columnSum a L) L k")&&h.includes("rw [hnum] at he")&&h.includes("m e b (iterPairs (columnSum a L) L k).1 W he hb"),"Exact map helper");return{complete_iterates:5,horizons:[3,2,3,8,9]};});
 check("08_complete_raw_terminal_contract",()=>{need(decl("physical_terminal100_nine_third_exclusions",body("raw_terminal")).names.length===9,"Raw API");need(decl("actual196_terminal100_nine_third_exclusions",body("actual_terminal")).names.length===12,"Actual API");const expected="Admissible 33 qG ∧ 3 ≤ 33 ∧ qG 0 = 10 ∧ qG 1 = 9 ∧ qG 2 = 9 ∧ carry qG 33 = 1 ∧ carry (nextColumns qG 33) 34 = 0 ∧ carry (nextColumns (nextColumns qG 33) 34) 34 = 0 ∧ nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 = 0 ∧ nextColumns (nextColumns (nextColumns qG 33) 34) 34 2 ≤ 9";need(norm(decl("raw_terminal100_conditions").result)===norm(expected),"Raw contract");const p=decl("raw_terminal100_conditions").proof;for(const s of ["hMaps.2.2.2.2.2.1","complete_iterate_maps.2.1.2","complete_iterate_maps.2.2.1.2","hD.symm ▸"])need(p.includes(s),"Raw transfer "+s);need(data[5].c[33]===1&&data[6].c[34]===0&&data[7].c[34]===0&&data[8].q[2]===0,"Raw numeric conditions");return{raw_full_inputs:9,actual_full_inputs:12,same_G_E_B_D:true};});
 check("09_all_terminal_coefficients_and_badword",()=>{const expected="(∀ i, i < 34 → qD i ≤ 6) ∧ (∀ i, i < 34 → qD i ≤ 9) ∧ BadWord 34 qD ∧ (∀ i, i < 34 → (iterPairs qG 33 3).2 i ≤ 9)";need(norm(decl("all_terminal_columns_low").result)===norm(expected),"Full low contract");need(data[8].q.length===34&&data[8].q.every(a=>a<=6),"Terminal low false");const p=decl("all_terminal_columns_low").proof;need(p.includes("∀ j : Fin 34, qD j.val ≤ 6")&&p.includes("Or.inl h9")&&p.includes("complete_iterate_maps.2.2.1.2 i hi"),"Low proof scope");return{all_columns:34,maximum:Math.max(...data[8].q),BadWord_branch:"all coefficients <=9"};});
 check("10_universal_later_nongrowth",()=>{const expected="∀ s, 0 < s → s ≤ 3 → ∀ (f : Nat → Nat) (K : Nat), Canonical (orbit "+data[5].n+" s) f K → carry (columnSum f K) K = 0";need(norm(decl("literal_later_nongrowth").result)===norm(expected),"Later field");const p=decl("literal_later_nongrowth").proof;for(let j=0;j<3;j++){const r=data[6+j];need(p.includes("orbit "+data[5].n+" "+(j+1)+" = "+r.n),"Literal time");need(p.includes("canonical_carry_matches "+r.n+" f d"+r.label+" K 34"),"Canonical transfer");need(r.c[34]===0,"Later carry");}return{all_canonical:true,times:[1,2,3],terminal_included:true};});
 check("11_modular_phases_and_numeric_width_bounds",()=>{const expected=data.map((r,i)=>"("+r.n+" % 9 = "+r.r9+" ∧ "+r.n+" % 11 = 0 ∧ "+r.n+" % 99 = "+r.r99+" ∧ "+(108+i)+" + 11 ≤ 4 * "+r.w+" ∧ 2 * "+r.w+" ≤ "+(108+i)+" + 7)");need(norm(decl("arithmetic_profile_ages108_117").result)===conj(expected),"Arithmetic profile");let phase=196%9;const phases=[];for(let t=0;t<=117;t++){if(t>=108)phases.push(phase);phase=2*phase%9;}data.forEach((r,i)=>need(r.r9===phases[i]&&r.r11===0&&108+i+11<=4*r.w&&2*r.w<=108+i+7,"Arithmetic fact "+i));for(const mod of [9,99]){need(norm(decl("matching_mod"+mod+"_ages108_117").result)===conj(data.map((r,i)=>r.n+" % "+mod+" = orbit 196 "+(108+i)+" % "+mod)),"Matching residue statement "+mod);}const p=decl("matching_mod99_ages108_117").proof;for(let t=108;t<=117;t++)need(p.includes("AstraModular.orbit_mod11_eq_zero_of_six_le 196 "+t),"Missing actual div11 age"+t);return{ages:[108,117],mod9:phases,mod99:data.map(r=>r.r99),all_width_bounds:true};});
 check("12_first_palindrome_exactly_nine",()=>{need(data.slice(0,9).every(r=>!r.pal)&&data[9].pal,"First palindrome numeric mismatch");const expected="(∀ k, k ≤ 8 → ¬ Palindrome (orbit "+data[0].n+" k)) ∧ Palindrome (orbit "+data[0].n+" 9) ∧ orbit "+data[0].n+" 8 = "+data[8].n+" ∧ orbit "+data[0].n+" 9 = "+data[9].n;need(norm(decl("first_palindrome_at_nine").result)===norm(expected),"First palindrome statement");need(decl("first_palindrome_at_nine").proof.includes("∀ j : Fin 9, ¬ Palindrome (orbit "+data[0].n+" j.val)"),"Finite proof bound");return{nonpalindrome_indices:[0,8],first_palindrome:9,terminal:String(data[8].n),palindrome:String(data[9].n)};});
 check("13_provider_arity_namespace_and_reuse",()=>{const f=body("foundation"),p=body("prefix"),calls=[["carry_congr_upto",f,["q","r","L","h"]],["iterPairs_representation",f,["n","d","q","L","k","hcan","hrep"]],["canonical_columns_agree",p,["n","d","e","L","W","hd","he"]],["canonical_admissible",f,["n","d","L","hc"]],["step_mod9",f,["n"]],["orbit_mod11_eq_zero_of_six_le",f,["n","k","hn","hk"]]];for(const [name,text,names] of calls)need(JSON.stringify(decl(name,text).names)===JSON.stringify(names),"API binders "+name);need(norm(decl("carry_congr_upto",f).result)===norm("∀ i, i ≤ L → carry q i = carry r i"),"Carry returned binders");const ci=f.indexOf("theorem carry_congr_upto"),mi=f.indexOf("theorem orbit_mod11_eq_zero_of_six_le");need(f.lastIndexOf("namespace FoldedDecimal",ci)>f.lastIndexOf("end FoldedDecimal",ci),"Carry namespace");need(f.lastIndexOf("namespace AstraModular",mi)>f.lastIndexOf("end AstraModular",mi),"Mod11 namespace");need(!clean.includes("NormalizationBridge.carry_congr_upto"),"Wrong carry qualification");return{carry_total_inputs:6,iterPairs:7,canonical_agreement:7,admissibility:4,mod9:1,mod11:4};});
 check("14_safety_scope_and_native_status",()=>{need(!/\b(sorry|admit|native_decide|unsafe)\b|^\s*(axiom|constant)\s/gm.test(clean),"Forbidden source token");const publicOmega=input.expected_public.reduce((n,name)=>n+(decl(name).proof.match(/\bomega\b/g)||[]).length,0);need(publicOmega===0,"Public omega");need((clean.match(/\bomega\b/g)||[]).length===2,"Private solver count");need((clean.match(/^#print axioms /gm)||[]).length===14&&(aud.match(/^#print axioms /gm)||[]).length===14,"Axiom audit coverage");need(!/Canonical\s*\(orbit\s+196/.test(clean),"Actual196 membership");need(input.native_invocations===0,"Native status");return{public_omega:0,private_omega:2,source_axiom_prints:14,audit_axiom_prints:14,native:0,actual196_membership:false};});
 return{schema:"p196.source-comparison-result.v1",task:input.task,status:checks.every(x=>x.pass)?"ALL_STATIC_CHECKS_PASS":"STATIC_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,source:input.source,audit:input.audit,comparison_runs:1,native_invocations:0,qualification:"Exact-integer and source comparison only; no Lean compile, replay, or kernel audit."};
}
