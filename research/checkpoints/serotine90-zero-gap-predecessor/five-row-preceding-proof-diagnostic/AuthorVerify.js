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


function verifyFiveRowProofPrefix(input) {
  const U=P196RawDataBytes;
  const checks=[];
  const ck=(name,condition,detail=null)=>{if(!condition)throw Error(name);checks.push({name,status:"PASS",detail});};
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const sourceNames=["original","baseline","candidate","raw_build","whole_log","stream","actual253_report"];
  const ids={};
  for(const key of sourceNames){const row=input.sources[key];ids[key]=identity(row.content);ck("Exact saved identity: "+key,same(ids[key],row.identity));}
  const orig=input.sources.original.content,base=input.sources.baseline.content,cand=input.sources.candidate.content;
  const s=input.selection,beg=s.character_offsets.original_begin,end=s.character_offsets.original_end,at=s.character_offsets.candidate_insertion;
  const block=orig.slice(beg,end),prefix=base.slice(0,at),suffix=base.slice(at);
  const blockIdentity=identity(block);
  const lineStarts=[0]; for(let i=0;i<orig.length;i++)if(orig.charCodeAt(i)===10)lineStarts.push(i+1);
  const originalLine=offset=>{let lo=0,hi=lineStarts.length;while(lo+1<hi){const mid=(lo+hi)>>1;if(lineStarts[mid]<=offset)lo=mid;else hi=mid;}return lo+1;};
  ck("Pinned original source",ids.original.computed_git_blob==="0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b");
  ck("Pinned full-data baseline",ids.baseline.computed_git_blob==="830e546be17afc4e0dc810fffdbba554b4f5e333");
  ck("Pinned faithful proof prefix",ids.candidate.computed_git_blob==="af3c04ae7906eaf9147dc2200e28714779ee593f");
  ck("Exact selection offsets",beg===876785&&end===3642607&&at===878700);
  ck("Exact original insertion identity",same(blockIdentity,s.inserted_identity));
  ck("Whole forward insertion",prefix+block+suffix===cand);
  ck("Whole inverse deletion",cand.slice(0,at)+cand.slice(at+block.length)===base);
  ck("Unchanged original data prefix",cand.slice(0,at)===base.slice(0,at));
  ck("Unchanged failed target and diagnostic suffix",cand.slice(at+block.length)===base.slice(at));
  const th=[...block.matchAll(/^private theorem\s+(\S+)\s*/gm)].map(m=>({name:m[1],original_character_offset:beg+m.index,original_line:originalLine(beg+m.index)}));
  ck("Exactly 2317 preceding private theorem declarations",th.length===2317);
  ck("Complete declaration order and original locations",same(th,input.ordered.names_in_original_order));
  ck("No added public theorem declaration",!/^(?:theorem|def|abbrev|structure|inductive|instance)\s/m.test(block));
  ck("No other private declaration class",!/^(?:private )?(?:def|abbrev|structure|inductive|instance)\s/m.test(block));
  ck("Exact first preceding theorem",th[0].name==="prefix_one_cut1_root_ok");
  ck("Exact last preceding theorem",th[th.length-1].name==="tail_2_afterTail1_rootLRLLRLLL_ok");
  ck("All 6822 original kernel tactic sites retained",(block.match(/\bdecide \+kernel\b/g)||[]).length===6822);
  ck("Exactly 6821 all-goals calls",(block.match(/<;> decide \+kernel/g)||[]).length===6821);
  ck("Exactly one direct kernel call",(block.match(/:= by decide \+kernel/g)||[]).length===1);
  const markers=block.split("\n").filter(x=>x.startsWith("#check "));
  ck("All six original preceding check markers",same(markers,["#check prefix_one_ok","#check prefix_two_ok","#check prefix_three_ok","#check enter_nine_ok","#check nine_closed_ok","#check tail_1_ok"]));
  const targetName="private theorem tail_2_afterTail1_rootLRLLRLLRL_ok";
  ck("Selection ends exactly at target",orig.startsWith(targetName,end)&&base.startsWith(targetName,at)&&cand.startsWith(targetName,at+block.length));
  const origNext=orig.indexOf("\nprivate theorem ",end+targetName.length);
  const candDiag=cand.indexOf("\ntheorem diagnostic_complete_first_failing_node",at+block.length);
  ck("Target theorem proof remains literal",orig.slice(end,origNext).trimEnd()===cand.slice(at+block.length,candDiag).trimEnd());
  ck("Complete engine, data and proofs through target literal",orig.slice(orig.indexOf("inductive StateTree"),origNext).trimEnd()===cand.slice(cand.indexOf("inductive StateTree"),candDiag).trimEnd());
  const data=orig.slice(orig.indexOf("private def cut1_root"),beg);
  const dataDefs=[...data.matchAll(/^(private )?def\s+([^\s:]+)/gm)];
  ck("2958 original data definitions",dataDefs.length===2958);
  ck("2947 private data chunks",dataDefs.filter(m=>m[1]).length===2947);
  ck("11 public data aliases",dataDefs.filter(m=>!m[1]).length===11);
  ck("No altered source imports",same(cand.split("\n").filter(l=>l.startsWith("import ")),["import Std"]));
  const options=cand.split("\n").filter(l=>l.startsWith("set_option "));
  ck("All original diagnostic options unchanged",same(options,base.split("\n").filter(l=>l.startsWith("set_option ")))&&same(options,input.contract.exact_source_options));
  ck("No unapproved proof mechanisms added",!/\b(?:sorry|admit|axiom|unsafe|elab|native_decide|run_tac)\b/.test(block));
  const alias=cand.slice(candDiag+1,cand.indexOf("#print axioms diagnostic_complete_first_failing_node",candDiag));
  ck("Public alias identical",alias===base.slice(base.indexOf("theorem diagnostic_complete_first_failing_node"),base.indexOf("#print axioms diagnostic_complete_first_failing_node")));
  ck("Exact complete public diagnostic target",alias.includes("allStates (cellCheck afterTail2 17 keepAll) afterTail1_rootLRLLRLLRL = true := by\n  exact tail_2_afterTail1_rootLRLLRLLRL_ok"));
  const inverse={schema:"p196-fiverow-proof-prefix-exact-source-inverse-v1",encoding:"UTF-8",offset_unit:"JavaScript UTF-16 code units; all byte identities use UTF-8",original_selection:{source_git_blob:s.original_source,begin:beg,end:end,identity:blockIdentity},file:{from_git_blob:s.base_source,to_git_blob:s.source_identity.computed_git_blob,from_identity:ids.baseline,to_identity:ids.candidate,full_from:base,full_to:cand,stages:[{ordinal:1,kind:"exact_insertion",offset:at,from:"",to:block,inserted_identity:blockIdentity}]},stage_count:1,position_count:1,forward_exact:true,inverse_exact:true};
  ck("Complete inverse document identity",same(identity(JSON.stringify(inverse,null,2)+"\n"),input.inverse_identity));
  ck("Whole-source selection manifest identity",same(ids.candidate,s.source_identity));
  const logs=input.sources.whole_log.content.split("\n");
  const rows=logs.map((line,i)=>({line:i+1,raw:line})).filter(x=>x.raw.includes('"schema": "p196-owned-streamed-stage-v1"')).map(x=>{const p=x.raw.indexOf("{");return{line:x.line,timestamp:x.raw.slice(0,p).trim(),record:JSON.parse(x.raw.slice(p))};});
  ck("Exactly two actual stage summaries",rows.length===2);
  const rule=rows.find(x=>x.record.step.requested_module===null),run=rows.find(x=>x.record.step.requested_module!==null);
  ck("Original stage order preserved",rule.line===413&&run.line===414);
  ck("Exact saved build command",same(run.record.step.command,["lake","build","P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates"]));
  ck("Whole build interval is 819 seconds",(Date.parse(run.record.step.finished_utc)-Date.parse(run.record.step.started_utc))/1000===819);
  ck("Exact stage-level timestamps",run.record.step.started_utc==="2026-12-26T11:25:54Z"&&run.record.step.finished_utc==="2026-12-26T11:39:33Z");
  ck("Build raw hash bound by actual receipt",same(run.record.step.raw_log_identity,ids.raw_build));
  ck("Observed Lake return 1 and failed status",run.record.step.returncode===1&&run.record.step.status==="FAILED");
  const raw=input.sources.raw_build.content,rl=raw.split("\n"),first=rl.findIndex(x=>x.startsWith("error:"));
  ck("First printed failure raw line220",first===219);
  ck("Exact first source location",rl[first].includes(".lean:35032:105: tactic 'decide' failed. internal error:"));
  ck("Original failed source line retained",orig.split("\n")[35031]===input.timing.first_error.source_line_text);
  ck("Later Lean134 reported",rl.includes("error: Lean exited with code 134"));
  ck("Raw output has no timestamped lines",!rl.some(x=>/^\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}/.test(x)));
  ck("Earlier source check output is recorded",["prefix_one_ok","prefix_two_ok","prefix_three_ok","enter_nine_ok","nine_closed_ok","tail_1_ok"].every(n=>raw.includes("."+n+" :")));
  const stream=input.sources.stream.content;
  ck("Raw output redirected without per-line formatting",stream.includes('with path.open("xb", buffering=0) as output:')&&stream.includes("stdout=output,\n                                        stderr=subprocess.STDOUT, start_new_session=True)"));
  const start=stream.indexOf('"started_utc"'),spawn=stream.indexOf("proc = subprocess.Popen"),wait=stream.indexOf("code = proc.wait"),finish=stream.indexOf('step["finished_utc"]'),print=stream.indexOf('print(json.dumps({"schema": "p196-owned-streamed-stage-v1"');
  ck("Start precedes process and finish follows wait",start<spawn&&spawn<wait&&wait<finish);
  ck("Stage summary follows cleanup, finish and log hashing",stream.indexOf("group_survived = terminate",wait)<finish&&finish<stream.indexOf('step["raw_log_identity"] = identity(path)')&&stream.indexOf('step["raw_log_identity"] = identity(path)')<print);
  ck("Timing evidence retains first-failure uncertainty",input.timing.first_failure_timestamp===null&&input.timing.elapsed_before_first_failure_seconds===null&&input.timing.can_infer_prefix_completion_under_90_seconds===false);
  ck("No predicted prefix completion",input.contract.can_assert_completion_within_limits===false);
  ck("No activation or runtime result",input.contract.activation===null&&input.contract.run===null&&input.contract.native_receipt===null);
  ck("Unchanged source CPU and wall limits",input.contract.limits.source_cpu_seconds===70&&input.contract.limits.source_wall_seconds===90);
  ck("Unchanged memory, threads and default stack",input.contract.limits.virtual_memory_bytes===8589934592&&input.contract.limits.threads===1&&input.contract.limits.stack==="UNCHANGED_DEFAULT");
  ck("Single case without eager variant",input.contract.case_count===1&&input.contract.eager_case_included===false);
  ck("No accepted replay, graph census or provider acquisition",input.contract.accepted_proof_replays===0&&input.contract.graph_enumerations===0&&input.contract.provider_requests===0);
  ck("Imported Geometry is explicitly not reproduced",input.contract.actual_imported_geometry_environment_preserved===false);
  const r253=JSON.parse(input.sources.actual253_report.content),c253=r253.cases[0];
  ck("Actual253 has single completed observation",r253.collection_complete===true&&r253.cases.length===1);
  ck("Actual253 baseline source equals immediate baseline",c253.source_before.computed_git_blob===ids.baseline.computed_git_blob&&same(c253.source_after,c253.source_before));
  ck("Actual253 passed without output objects",c253.returncode===0&&c253.wall_timeout===false&&c253.unexpected_output_paths.length===0);
  ck("Actual253 owned process cleanup completed",c253.cleanup.group_absent===true&&c253.cleanup.parent_reaped===true);
  ck("Actual253 timing within unchanged source limit",c253.run_elapsed_seconds>23&&c253.run_elapsed_seconds<24&&c253.limits.cpu_seconds===70&&c253.limits.wall_seconds===90);
  ck("Actual253 does not accept global P196",r253.global_p196_acceptance===false&&r253.theorem_acceptance===false);
  return {schema:"p196-fiverow-proof-prefix-author-checks-v1",status:"SOURCE_CHECKS_PASSED_NO_NATIVE_EXECUTION",check_count:checks.length,source:ids.candidate,stage_count:1,position_count:1,prior_private_theorems:2317,prior_kernel_tactic_sites:6822,original_build_interval_seconds:819,first_failure_elapsed_seconds:null,prefix_runtime_result:null,checks};
}
