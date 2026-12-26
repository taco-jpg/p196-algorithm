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

function verifyOriginal279(input) {
  const U=P196RawDataBytes, checks=[];
  const add=(name,ok)=>{checks.push({name,pass:!!ok});};
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  const sorted=x=>[...x].sort(), keys=x=>Object.keys(x);
  const identity=s=>U.rawIdentity(U.utf8Encode(s,33554432));
  const records=[]; for (const line of input.log.split("\n")) { const n=line.indexOf("{");if(n<0)continue;try{records.push(JSON.parse(line.slice(n)));}catch{} }
  const compact=records.find(x=>x.schema==="COMPACT_EXACT_NINE_ACCEPTANCE_V1");
  const collector=records.find(x=>x.binding&&x.copied_files);
  add("whole original log identity",identity(input.log).computed_git_blob==="bab827bf6cf2e1f5b7cca8d998c309807a6a76d8");
  add("source and sole parent",input.commit.sha===input.expected.source&&input.commit.parents.length===1&&input.commit.parents[0].sha===input.expected.base&&input.commit.tree.sha===input.expected.tree);
  add("actual run source and attempt",input.run.id===51988282296&&input.run.head_sha===input.expected.source&&input.run.run_attempt===1&&input.run.status==="completed"&&input.run.conclusion==="success");
  const job=input.jobs.jobs.find(x=>x.id===160740341947);
  add("actual sole job terminal success",input.jobs.jobs.length===1&&job.status==="completed"&&job.conclusion==="success");
  for(let n=3;n<=13;n++)add("actual workflow stage "+n,job.steps.find(x=>x.number===n)?.conclusion==="success");
  const raw={}, rawids={};
  const chunks=records.filter(x=>x.schema==="p196-exact-nine-raw-current-chunk-v1");
  add("all33 current receipt chunks",chunks.length===33);
  for (const file of input.files) {
    const ps=chunks.filter(x=>x.path===file.path).sort((a,b)=>a.part_index-b.part_index);
    add(file.role+" complete chunk sequence",ps.length===ps[0].part_count&&ps.every((p,i)=>p.part_index===i&&eq(p.whole,ps[0].whole)&&p.raw_json_reserialized===false));
    const spec={path:file.path,...ps[0].whole,chunks:ps.map(p=>({...p.raw_part,raw_offset:p.offset,transport_encoding:"base64_text",transport_bytes:p.transport.bytes,transport_git_blob:p.transport.computed_git_blob,transport_sha256:p.transport.sha256}))};
    const assembled=U.assembleVerifiedFile(spec,ps.map(p=>p.data));
    const decoded=U.verifyUtf8RoundTrip(assembled.raw_bytes).text;
    add(file.role+" complete byte exact body",decoded===file.body&&identity(file.body).computed_git_blob===file.git_blob);
    raw[file.role]=U.parseLosslessJSON(decoded).value;
    rawids[file.role]=assembled.raw_identity;
  }
  add("exact four complete raw receipt roles",eq(sorted(keys(raw)),sorted(["canonical_report","full_acceptance","full_imported_audits","current_intake"])));
  const a=raw.full_acceptance,c=raw.canonical_report,u=raw.full_imported_audits,t=raw.current_intake;
  const m=JSON.parse(input.manifest);
  add("exact bound manifest",identity(input.manifest).computed_git_blob==="fca9216cfddc4add6f4b7003b85669dbf41d1ab3"&&m.base_commit===input.expected.base&&eq(a.manifest,identity(input.manifest))&&eq(t.manifest,identity(input.manifest)));
  for(const [name,o] of [["acceptance",a],["canonical",c],["audits",u],["intake",t]])add(name+" source",o.source_commit===input.expected.source);
  add("base consistent",a.base_commit===input.expected.base&&c.base===input.expected.base&&t.base_commit===input.expected.base);
  add("complete acceptance success",a.status==="FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED"&&compact.status===a.status);
  add("canonical success",c.status==="passed"&&c.errors.length===0);
  add("canonical rule success",c.phases.rules.status==="passed"&&c.phases.rules.errors.length===0);
  add("exact compiler",c.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"&&t.compiler_version_observation===c.compiler_version);
  const targetModules=m.targets.map(x=>x.module);
  add("exact five target sources",targetModules.length===5&&eq(a.target_modules,targetModules)&&eq(t.target_modules,targetModules)&&eq(sorted(c.requested_build_modules),sorted(targetModules)));
  add("only five fresh compilations",a.new_builds===5&&c.phases.build.selected_module_count===5&&c.phases.build.returncode===0&&c.phases.build.status==="passed");
  add("five first same-object replays",a.first_same_object_replays===5&&c.phases.kernel_replay.requested_replay_count===5&&c.phases.kernel_replay.module_count===5&&c.phases.kernel_replay.accepted_unchanged_count===0&&c.phases.kernel_replay.incomplete_count===0&&c.phases.kernel_replay.errors.length===0&&c.phases.kernel_replay.status==="passed");
  add("exact five original full endpoints",a.full_source_audits===5&&a.full_imported_examples===5&&u.full_example_count===5&&c.phases.axioms.endpoint_entries_checked===5&&a.explicit_arguments===53);
  add("new keys exact canonical values",eq(a.accepted_module_keys,c.phases.kernel_replay.accepted_module_keys)&&eq(a.accepted_module_keys,compact.accepted_module_keys)&&eq(sorted(keys(a.accepted_module_keys)),sorted(targetModules)));
  add("raw report identity",eq(a.canonical_report,rawids.canonical_report)&&eq(compact.canonical_report,rawids.canonical_report));
  add("raw acceptance identity",eq(compact.acceptance,rawids.full_acceptance));
  add("raw intake identity",eq(a.intake,rawids.current_intake)&&eq(compact.intake,rawids.current_intake));
  add("raw imported audit identity",eq(a.full_imported_audits,rawids.full_imported_audits)&&eq(compact.full_imported_audits,rawids.full_imported_audits));
  add("complete original full types",eq(a.complete_source_public_types,m.audit_public_types)&&eq(t.full_public_types,m.audit_public_types));
  add("complete result types",eq(a.public_result_types,m.audit_result_types)&&eq(t.full_result_types,m.audit_result_types));
  add("all53 argument counts",eq(a.explicit_endpoint_argument_counts,m.audit_explicit_argument_counts)&&eq(t.explicit_argument_counts,m.audit_explicit_argument_counts)&&Object.values(m.audit_explicit_argument_counts).reduce((s,x)=>s+x,0)===53);
  add("requested endpoint names",eq(a.full_source_endpoints.requested,m.endpoints)&&eq(t.requested_full_audits,m.endpoints)&&eq(c.endpoint_audits[m.registry_key].requested,m.endpoints));
  add("observed endpoint axioms match",eq(a.full_source_endpoints.observed_axioms,c.endpoint_audits[m.registry_key].observed_axioms)&&eq(compact.observed_axioms,a.full_source_endpoints.observed_axioms));
  for(const endpoint of m.endpoints)add(endpoint+" standard axioms only",a.full_source_endpoints.observed_axioms[endpoint].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)));
  for(const target of m.targets){
    const s=input.sources.find(x=>x.role==="source"&&x.meta.module===target.module);
    const id=identity(s.body);
    add(target.module+" exact source body",id.computed_git_blob===target.git_blob&&id.bytes===target.bytes&&a.target_source_blobs[target.module]===target.git_blob&&c.source_modules_sha256[target.module]===id.sha256);
    add(target.module+" new genuine measured key",/^[0-9a-f]{64}$/.test(a.accepted_module_keys[target.module])&&!Object.prototype.hasOwnProperty.call(a.retained_accepted_keys,target.module));
    for(const endpoint of m.source_audit_declarations[target.module])add(endpoint+" literal entire source header",s.body.includes(m.audit_public_types[endpoint]));
    const ar=u.results.find(x=>x.module===target.module), ai=m.imported_audit_inputs.find(x=>x.module===target.module);
    const ab=input.sources.find(x=>x.role==="audit"&&x.meta.module===target.module);
    add(target.module+" exact full audit body",identity(ab.body).computed_git_blob===ai.git_blob&&ar.source_git_blob===ai.git_blob&&ar.source.computed_git_blob===ai.git_blob&&ar.source.bytes===ai.bytes);
    add(target.module+" full audit exit and cleanup",ar.returncode===0&&ar.timeout===false&&ar.cleanup.parent_reaped===true&&ar.cleanup.group_absent===true&&ar.cleanup.output_pipe_complete===true);
    add(target.module+" full audit argument and endpoint lists",eq(ar.endpoints,ai.endpoints)&&eq(ar.explicit_arguments,ai.explicit_arguments));
    for(const h of ai.full_example_headers)add(target.module+" full example preserved "+h.length,ab.body.includes(h));
  }
  add("imported audit input map exact",eq(u.inputs,m.imported_audit_inputs));
  add("all imported audits passed",u.status==="ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"&&u.results.length===5);
  add("no prior compilation or kernel replay",a.old_source_compilations===0&&a.old_kernel_replays===0&&t.accepted_input_compilations===0&&t.accepted_input_replays===0&&u.accepted_input_compilations===0&&u.kernel_replay_invocations===0);
  add("single complete original273 intake",a.original273_acquisitions===1&&a.current_parent_acquisitions===1&&t.acquisition.original273_acquisitions===1&&collector.original273_acquisitions===1);
  add("no old original provider acquisition",a.original267_provider_acquisitions===0&&a.old_original_provider_acquisitions===0&&t.acquisition.original267_provider_acquisitions===0&&collector.original267_provider_acquisitions===0);
  add("no source overwrites or synthetic ledger",a.synthetic_ledger_entries===0&&t.ledger_entries_synthesized===0&&t.source_overwrites===0&&a.separate_capsule_acquisitions===0);
  add("ten retained modules70 products",t.retained_modules===10&&t.retained_products===70&&t.installed_files_including_ledger===71&&keys(t.installed_dependency_fingerprints).length===70);
  add("35 fresh products absent before build",t.fresh_products_absent.length===35&&keys(a.fresh_product_records).length===35);
  add("105 products complete union",keys(a.all105_product_fingerprints).length===105&&eq(sorted(keys(a.all105_product_fingerprints)),sorted([...keys(t.installed_dependency_fingerprints),...keys(a.fresh_product_records)])));
  for(const [path,fp] of Object.entries(t.installed_dependency_fingerprints))add(path+" preserved exact current bytes and stat",eq(fp,a.all105_product_fingerprints[path]));
  for(const [path,id] of Object.entries(a.fresh_product_records)){const fp=a.all105_product_fingerprints[path];add(path+" measured fresh bytes",fp.bytes===id.bytes&&fp.sha256===id.sha256);}
  add("all105 unchanged through full audits without rounded timestamps",eq(u.all105_product_fingerprints_before,u.all105_product_fingerprints_after)&&eq(a.all105_product_fingerprints,u.all105_product_fingerprints_after));
  add("full audit ledger unchanged",eq(u.ledger_before,u.ledger_after)&&eq(u.ledger_after,a.current_ledger));
  add("genuine267 ledger pinned",eq(a.genuine_original267_ledger,m.genuine_current267_baseline_ledger)&&eq(t.genuine_original267_ledger,a.genuine_original267_ledger)&&a.genuine_original267_ledger.bytes===11217);
  add("actual current ledger11937",a.current_ledger.bytes===11937&&a.current_ledger.computed_git_blob==="d1401645fbccca16fdcdcf471bc17ab906fa9c43"&&eq(a.current_ledger,compact.current_ledger));
  add("Foundation key absent",a.foundation_key_present_in_current_ledger===false&&t.foundation_key_present_in_genuine_ledger===false&&compact.foundation_key_present===false);
  add("retained keys exact",eq(a.retained_accepted_keys,m.retained_accepted_keys)&&eq(t.accepted_module_keys,a.retained_accepted_keys));
  add("original authority stable",eq(t.original_authority,a.original_authority));
  const five=a.original_authority.five_two;
  add("FiveTwoG historical existing key",five.key===five.original239_ledger_entry&&five.key===five.actual267_ledger_entry&&five.key==="41d57ce8255c39261f99f34ba46385c01299957dfe1880ed6883e6063a1ae020"&&five.new_original239_first_claimed===false);
  add("whole original retained with no custody gaps",collector.original273_complete_zip_retained===true&&collector.current_parent_acquisition_count_known===true&&collector.current_parent_acquisitions===1&&collector.custody_errors.length===0&&collector.missing.length===0&&collector.copied_files===255&&a.complete_parent_archive_present_and_authenticated===true);
  const artifact=input.artifacts.artifacts[0];
  add("current original provider metadata bound",input.artifacts.artifacts.length===1&&artifact.id===17928192626&&artifact.workflow_run.id===input.run.id&&artifact.workflow_run.head_sha===input.expected.source&&artifact.size_in_bytes===2357792789&&artifact.digest==="sha256:1ddb4e7c31b9b2bf93f059c052b8a9ecf2d904658b52f6793182e7d1b99a9e04"&&!artifact.expired);
  add("actual source repair provenance",input.source_reviews.repository_repair==="440448f6321fd20c7e96e93eeab4315109afcf45"&&input.source_reviews.independent==="506f58aded08057f3f18d76229576b2e8694590d"&&input.source_reviews.root_reproduction==="02c2392c349a3088e821aeb0000bbc02eb8caa7e");
  return {schema:"p196-original279-root-evidence-checks-v1",status:checks.every(x=>x.pass)?"PASS_SCOPED_FIVE_ENDPOINTS":"FAIL",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,new_endpoints:5,full_explicit_arguments:53,original_artifact_acquisitions_by_this_reviewer:0,log_acquisitions:1,raw_current_receipts_verified:4,p196:"UNRESOLVED"};
}
