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


function verifyModularFiveRow(input) {
  const U=P196RawDataBytes,checks=[];
  const ck=(name,ok,detail=null)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",detail});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const original=input.original.full_source,b=input.module_bundle,modules=b.modules;
  const originalId=identity(original);
  ck("Original241 complete source identity",same(originalId,input.original.identity)&&originalId.computed_git_blob==="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b");
  ck("Exact generator source identity",identity(input.generator.full_source).computed_git_blob==="526203685a034287802a897218060c97729e9840");
  ck("Fifty complete ordinary source modules",modules.length===50);
  ck("Original source proof interval",b.original_proof_interval[0]===876785&&b.original_proof_interval[1]===5678440);
  ck("No declared runtime success",input.status==="SOURCE_ONLY_NO_RUNTIME"&&input.forward_native_execution===false&&input.reverse_native_execution===false);
  const byModule=new Map(modules.map(m=>[m.module,m])),seenModules=new Set(),identities={};
  const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 64000000"];
  const external="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry";
  const proofNames=new Set(modules.flatMap(m=>m.proof_names));
  const recovered=[],proofByName=new Map();
  let restoredBase=null,restoredFinal=null,totalKernel=0,visibility=0;
  for(const m of modules){
    identities[m.module]=identity(m.source);
    ck(m.module+": exact UTF-8 identity",same(identities[m.module],m.identity));
    ck(m.module+": exact declared imports",same(m.source.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),m.imports));
    ck(m.module+": acyclic import order and single external supplier",m.imports.every(n=>n===external||seenModules.has(n)));
    ck(m.module+": four unchanged original options",same(m.source.split("\n").filter(l=>l.startsWith("set_option ")),options));
    ck(m.module+": source source-only and ordinary proof mechanisms",!/\b(?:sorry|admit|unsafe|elab|native_decide|run_tac)\b/.test(m.source));
    seenModules.add(m.module);
    totalKernel+=(m.source.match(/\bdecide \+kernel\b/g)||[]).length;
    if(m.role==="shared_original_data_and_engine"){
      ck("Shared data has the original Geometry import only",same(m.imports,[external])&&m.creation.original_range[0]===0&&m.creation.original_range[1]===b.original_proof_interval[0]);
      ck("Shared data closes exactly",m.source.endsWith(m.creation.appended));
      const selectedData=m.source.slice(0,-m.creation.appended.length);
      const edits=m.creation.prefix_replacements;
      ck("2948 ordinary source visibility changes in Data",edits.length===2948);
      const dataPieces=[];let dataCursor=0;
      for(let i=0;i<edits.length;i++){
        const e=edits[i],at=e.original_offset-8*i;
        if(e.from!=="private "||e.to!==""||!original.startsWith("private ",e.original_offset))throw Error("Data inverse edit");
        if(!selectedData.slice(at,at+e.name.length+8).startsWith("def "+e.name)&&!selectedData.slice(at,at+e.name.length+8).startsWith("theorem "+e.name))throw Error("Data inverse name");
        dataPieces.push(selectedData.slice(dataCursor,at),"private ");dataCursor=at;
      }
      dataPieces.push(selectedData.slice(dataCursor));const body=dataPieces.join("");
      ck("Complete Data prelude reconstructed literally",body===original.slice(0,b.original_proof_interval[0]));
      ck("cellCheckAt stays private and helper becomes public",m.source.includes("private def cellCheckAt ")&&m.source.includes("theorem cellCheck_from_columns")&&!m.source.includes("private theorem cellCheck_from_columns"));
      restoredBase=body;visibility+=edits.length;
    } else if(m.role==="original_public_facade"){
      ck("Facade exact current prefix",m.source.startsWith(m.creation.prefix));
      restoredFinal=m.source.slice(m.creation.prefix.length);
      ck("Both final public proofs and axiom print literal",restoredFinal===original.slice(b.original_proof_interval[1]));
      ck("Original public root module retained",m.module==="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates");
    } else {
      ck(m.module+": original proof-unit bound",m.proof_names.length<=128&&m.kernel_sites<=384);
      ck(m.module+": exact source prefix and suffix",m.source.startsWith(m.creation.prefix)&&m.source.endsWith(m.creation.suffix));
      const body=m.source.slice(m.creation.prefix.length,-m.creation.suffix.length);let offset=0;
      const local=new Set(m.proof_names),imports=new Set(m.imports.flatMap(n=>byModule.get(n)?.exports||[]));
      ck(m.module+": exact fragment order",same(m.creation.fragments.map(f=>f.name),m.proof_names));
      let dependencyOK=true,literalOK=true;
      for(const f of m.creation.fragments){
        const originalBody=original.slice(f.original_start,f.original_end);
        const length=originalBody.length-(f.exported?8:0),fragment=body.slice(offset,offset+length);
        if(fragment!==(f.exported?originalBody.slice(8):originalBody))literalOK=false;
        if(!originalBody.startsWith("private theorem "+f.name))literalOK=false;
        const proof=originalBody.slice(originalBody.indexOf(":=")+2);
        const deps=[...new Set((proof.match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]).filter(n=>proofNames.has(n)&&n!==f.name))];
        if(deps.some(n=>!local.has(n)&&!imports.has(n)))dependencyOK=false;
        const recoveredBody=(f.exported?"private ":"")+fragment;
        if(proofByName.has(f.name))throw Error("Duplicate original proof");
        proofByName.set(f.name,{module:m.module,body:recoveredBody,original_start:f.original_start,original_end:f.original_end,exported:f.exported});
        recovered.push({name:f.name,start:f.original_start,end:f.original_end,body:recoveredBody});
        offset+=length;if(f.exported)visibility++;
      }
      ck(m.module+": all proof bodies literal after visibility-only edits",literalOK&&offset===body.length);
      ck(m.module+": every proof reference is local or directly imported",dependencyOK);
      ck(m.module+": exact kernel tactic call count",(body.match(/\bdecide \+kernel\b/g)||[]).length===m.kernel_sites);
    }
  }
  ck("All3982 original private certificate proofs selected once",proofByName.size===3982&&recovered.length===3982);
  recovered.sort((a,b)=>a.start-b.start);
  let cursor=b.original_proof_interval[0];for(const r of recovered){if(r.start!==cursor)throw Error("Original proof gap/overlap");cursor=r.end;}
  ck("Complete consecutive original proof range",cursor===b.original_proof_interval[1]);
  const reconstructed=restoredBase+recovered.map(r=>r.body).join("")+restoredFinal;
  ck("Whole inverse recovers all original source bytes",reconstructed===original);
  ck("Exactly2996 visibility-prefix removals",visibility===2996);
  ck("All11826 original kernel tactics preserved",totalKernel===11826&&(original.match(/\bdecide \+kernel\b/g)||[]).length===11826);
  ck("Maximum127 original private proofs per proof unit",Math.max(...modules.map(m=>m.proof_names.length))===127);
  ck("Maximum380 kernel sites per proof unit",Math.max(...modules.map(m=>m.kernel_sites))===380);
  ck("Forty independent proof leaves import shared Data only",modules.filter(m=>m.role==="independent_certificate_subtree").length===40&&modules.filter(m=>m.role==="independent_certificate_subtree").every(m=>same(m.imports,[modules[0].module])));
  ck("Eight thin aggregators",modules.filter(m=>m.role==="thin_certificate_aggregation").length===8);
  const targetModule=modules.find(m=>m.proof_names.includes("tail_2_afterTail1_rootLRLLRLLRL_ok"));
  ck("Exact first-failure unit",targetModule.module.endsWith(".TailTwoPart02")&&targetModule.identity.computed_git_blob==="d566a5fe7f56cb63a43ed54eabb77aaf3d71cd51");
  ck("Only32 preceding certificate proofs in target unit",targetModule.proof_names.indexOf("tail_2_afterTail1_rootLRLLRLLRL_ok")===32&&targetModule.proof_names.length===115);
  const declRE=/^(private )?(inductive|structure|def|abbrev|theorem|instance)\s+([A-Za-z_][A-Za-z0-9_']*)\b/gm;
  const oldDecls=[...original.matchAll(declRE)].map(m=>({name:m[3],kind:m[2],private:!!m[1],offset:m.index}));
  const assignment=new Map();
  for(const m of modules)for(const x of m.source.matchAll(declRE)){if(assignment.has(x[3]))throw Error("Duplicate full declaration");assignment.set(x[3],{module:m.module,path:m.path,private:!!x[1],kind:x[2],source_offset:x.index,git_blob:m.identity.computed_git_blob});}
  ck("All6959 source declarations retained once",oldDecls.length===6959&&assignment.size===6959&&oldDecls.every(d=>assignment.has(d.name)));
  ck("Exactly3988 original and selected theorem headers",oldDecls.filter(d=>d.kind==="theorem").length===3988&&[...assignment.values()].filter(d=>d.kind==="theorem").length===3988);
  ck("3982 certificates plus one private engine theorem plus five public contracts",oldDecls.filter(d=>d.kind==="theorem"&&d.private).length===3983&&oldDecls.filter(d=>d.kind==="theorem"&&!d.private).length===5);
  const mapping=oldDecls.map(d=>{const a=assignment.get(d.name);if(a.kind!==d.kind)throw Error("Declaration kind changed");return{...d,selected:a,visibility_changed:d.private!==a.private};});
  const counts={all_original_declarations:oldDecls.length,all_selected_declarations:assignment.size,original_theorems:oldDecls.filter(d=>d.kind==="theorem").length,original_private_certificate_theorems:b.private_proof_count,original_shared_private_engine_theorems:1,original_public_theorems:5,visibility_changes:mapping.filter(d=>d.visibility_changed).length,original_data_declarations:2958};
  const mapdoc={schema:"p196-fiverow-complete-declaration-correspondence-v1",counts,source:input.original.git_blob,module_bundle:"80bf912c55aba7350c7e5f6446f2b8c7ee4184d7",declarations:mapping};
  ck("Complete declaration correspondence metadata exact",identity(JSON.stringify(mapdoc,null,2)+"\n").computed_git_blob==="d04b85e24ff179c66aa64a942d68ce42d8679217");
  const names=["allStates_of_contains","checked_transfer","allStates_node_intro","five_row_residual_finite_certificate","initial_cut_membership"];
  const args={allStates_of_contains:["t","f","s","ht","hs"],checked_transfer:["source","target","out","need","hcheck","s","x","rn","qn","an","bn","pn","hs","hv","hn"],allStates_node_intro:["f","pivot","left","right","hp","hl","hr"],five_row_residual_finite_certificate:[],initial_cut_membership:["s","hs"]};
  let audit="import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates\n\nopen P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry\nopen P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates\n\nset_option autoImplicit false\n\n";
  for(const name of names){const start=original.indexOf("theorem "+name),end=original.indexOf(":=",start),header=original.slice(start,end);const holders=modules.filter(m=>m.source.includes(header));ck("Unchanged complete public header: "+name,holders.length===1);audit+=header.replace("theorem "+name,"example")+" := by\n  exact P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates."+name+(args[name].length?" "+args[name].join(" "):"")+"\n\n";}
  ck("Five full imported examples,29 explicit arguments",Object.values(args).reduce((s,a)=>s+a.length,0)===29&&identity(audit).computed_git_blob==="c9303afb6fce964a64c0949e9e28095c8b01f51d");
  const generated=Function(input.generator.full_source+";return generateModularFiveRow;")()(original);
  for(const m of generated.modules)m.identity=identities[m.module];
  ck("Complete deterministic generator reproduction",same(generated,b));
  ck("Exact policy keeps original options and tactic bodies",b.policy.source_options_unchanged===true&&b.policy.no_tactic_body_change===true&&b.policy.no_eager_key_change===true);
  const completeInverseId=identity(JSON.stringify(input,null,2)+"\n");
  ck("Complete source inverse input identity",completeInverseId.computed_git_blob==="6e9bc2a2e69051d4be32a3ab7fab4243107bc348");
  return{schema:"p196-fiverow-modular-author-checks-v1",status:"SOURCE_CORRESPONDENCE_PASSED_NATIVE_UNCOMPILED",check_count:checks.length,source_modules:50,all_original_declarations:6959,original_theorem_headers:3988,private_certificate_proofs:3982,shared_private_engine_theorems:1,original_public_contracts:5,full_public_arguments:29,visibility_changes:2996,proof_body_changes:0,native:null,performance_claim:false,complete_inverse:completeInverseId,checks};
}
