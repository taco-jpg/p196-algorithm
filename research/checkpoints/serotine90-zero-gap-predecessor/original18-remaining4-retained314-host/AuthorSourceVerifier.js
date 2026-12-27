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

function verifyRetained314TransportSource(input) {
  const U=P196RawDataBytes, checks=[];
  const canonical=v=>Array.isArray(v)?v.map(canonical):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])])):v;
  const eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
  const check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
  const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const projected=r=>({bytes:r.bytes,sha256:r.sha256,computed_git_blob:r.computed_git_blob||r.git_blob});
  check("input schema",input.schema==="p196-original18-retained314-focused-source-input-v1");
  const inv=input.inverse, rows=Object.fromEntries(inv.pairs.map(r=>[r.name,r]));
  check("six distinct complete derivation pairs",inv.file_pairs===6&&inv.pairs.length===6&&Object.keys(rows).length===6);
  let stageCount=0,positions=0;
  for(const r of inv.pairs) {
    check(r.name+" before exact",eq(id(r.before),r.before_identity));
    check(r.name+" after exact",eq(id(r.after),r.after_identity));
    let b=r.before;
    for(const st of r.stages) {
      check(r.name+" "+st.label+" input",eq(id(b),st.before));
      check(r.name+" "+st.label+" ordered positions",st.positions.every((p,i)=>Number.isInteger(p)&&p>=0&&(i===0||p>=st.positions[i-1]+st.old.length)));
      for(const p of [...st.positions].reverse()) {
        check(r.name+" "+st.label+" literal "+p,b.slice(p,p+st.old.length)===st.old);
        b=b.slice(0,p)+st.new+b.slice(p+st.old.length);
      }
      check(r.name+" "+st.label+" output",eq(id(b),st.after));
      stageCount++;positions+=st.positions.length;
    }
    check(r.name+" complete forward",b===r.after);
    for(const st of [...r.stages].reverse()) {
      const afterPositions=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
      for(const p of afterPositions.reverse()) {
        check(r.name+" inverse "+st.label+" literal "+p,b.slice(p,p+st.new.length)===st.new);
        b=b.slice(0,p)+st.old+b.slice(p+st.new.length);
      }
      check(r.name+" inverse "+st.label+" identity",eq(id(b),st.before));
    }
    check(r.name+" complete inverse",b===r.before);
    check(r.name+" separate new publication path",r.path!==r.before_path&&r.publication_action==="NEW_PATH_FROM_EXACT_IMMUTABLE_BASELINE");
  }
  check("exact14 stages22 positions",stageCount===14&&positions===22&&inv.stages===14&&inv.positions===22);
  check("four changed derivations and two literal copies",inv.changed_derivations===4&&inv.literal_copies===2&&inv.pairs.filter(r=>r.before!==r.after).length===4);
  const s=JSON.parse(rows.spec.after),old=JSON.parse(rows.spec.before),activation=JSON.parse(rows.activation.after);
  const host=rows.host.after,baseHost=rows.host.before,wf=rows.workflow.after;
  const inherited=Object.fromEntries(input.inherited.map(r=>[r.name,r]));
  check("eight inherited components",input.inherited.length===8&&Object.keys(inherited).length===8);
  for(const [k,pin] of Object.entries(s.frozen)) {
    const r=inherited[k];check(k+" exact inherited body",!!r&&eq(id(r.body),r.record)&&eq(r.record,projected(pin))&&r.path===pin.path);
  }
  for(const k of ["original302","original311","native_limits","runtime","current_job_metadata","frozen"])check(k+" literal authority/configuration",eq(s[k],old[k]));
  check("source selection bytes unchanged",rows.selected_source.before===rows.selected_source.after&&rows.selected_source.after_identity.computed_git_blob==="829795348d9a806c05d88c48f8745f137b978ae3");
  check("effective scope bytes unchanged",rows.effective_scope.before===rows.effective_scope.after&&rows.effective_scope.after_identity.computed_git_blob==="91664476534743807d20ef0f4ea3378332e1b5e3");
  check("native control literal8c802",inherited.continuation.record.computed_git_blob==="8c8026da52d4f5eba42ff9d2978989580b1b7a5c");
  check("native engine literalc7b3",inherited.standalone.record.computed_git_blob==="c7b3fb7c2c39b77bf8826d68fd4e8aa46ac2e29a");
  const nativeCounts={...s.counts};delete nativeCounts.old311_requests;
  check("same native4/5/69 stages15 through26",eq(nativeCounts,old.counts)&&s.counts.old311_requests===0&&s.counts.first_stage===15&&s.counts.last_stage===26&&s.counts.native_stages===12&&s.counts.fresh_modules===4&&s.counts.fresh_endpoints===5&&s.counts.fresh_arguments===69);
  for(const [k,v] of Object.entries(input.observed))if(v&&typeof v.body==="string")check("observed "+k+" immutable bytes",eq(id(v.body),v.record));
  const terminal=JSON.parse(input.observed.terminal.body),custody=JSON.parse(input.observed.custody_summary.body),b302=JSON.parse(input.observed.original302_binding.body),p=s.parent,q=s.original311,r=s.upload_recovery;
  check("actual314 failure before native",terminal.native_processes===0&&terminal.new_native_acceptance===false&&terminal.status==="TRANSPORT_FAILED_BEFORE_ANY_NEW_LEAN_PROCESS");
  for(const k of ["source_commit","base_commit","run_id","job_id","attempt"])check("actual314 "+k,p[k]===terminal[k]);
  check("actual314 exact artifact",eq(p.artifact,{id:terminal.artifact.id,bytes:terminal.artifact.bytes,sha256:terminal.artifact.sha256}));
  check("actual314 pinned binding",eq(projected(p.binding),custody.binding_record)&&eq(custody,terminal.custody));
  check("actual314 inventory29 and complete custody",p.regular_files===29&&p.payload_files===28&&custody.files===28&&custody.custody_errors===0&&custody.unverified_files===0&&custody.whole_current_carrier_verified===true);
  check("transport and native artifacts distinct",p.artifact.id===17948526424&&q.artifact.id===17947136707&&p.artifact.id!==q.artifact.id);
  check("scoped311 authority carried without314 acceptance",p.root_partial_admission===q.root_partial_admission&&p.root_partial_admission===input.parent_native_authority.root&&p.inherited_native_authority==="SCOPED311_ACCEPTANCE_ONLY_NO314_NATIVE_ACCEPTANCE"&&p.new_native_acceptance===false);
  check("source decision remains actual311 diagnostic",s.source_decision.diagnostic_review===q.root_diagnostic_review&&s.source_decision.source_review===old.source_decision.source_review&&eq(s.source_decision.selected_source,old.source_decision.selected_source));
  check("new314 terminal evidence separately pinned",eq(p.transport_terminal_observation,input.observed.terminal.record)&&eq(p.transport_custody_summary,input.observed.custody_summary.record)&&eq(p.raw_log,input.observed.original314_log.record));
  const expectedRecords={};
  expectedRecords[old.workflow.controller_path]=rows.host.before_identity;
  expectedRecords[old.workflow.spec_path]=rows.spec.before_identity;
  expectedRecords[old.workflow.inactive_path]=rows.workflow.before_identity;
  for(const rec of [...Object.values(old.frozen),old.effective_scope,{path:old.source_decision.path,...old.source_decision.selected_source}])expectedRecords[rec.path]=projected(rec);
  check("complete original314 thirteen source records",Object.keys(expectedRecords).length===13&&eq(p.reviewed_source_records,expectedRecords));
  check("original314 workflow and native counts exact",eq(p.workflow,old.workflow)&&eq(p.native_scope,old.counts)&&eq(p.failure,terminal.failure));
  check("fixed outer and inner uploader prefixes",r.outer314_prefix==="p196-original18-remaining4-host-evidence/"&&r.inner311_prefix==="p196-original18-remaining5-host-evidence/");
  check("physical versus logical311 counts",r.outer314_zip_regular_files===29&&r.inner311_zip_regular_files===406&&r.inner311_logical_regular_files===407&&q.regular_files===407);
  const prefix="original302-files/",hidden=r.omitted_member.slice(prefix.length),twin=r.visible_twin_member.slice(prefix.length);
  check("exact hidden name",r.omitted_member==="original302-files/host-source/.github__workflows__serotine90-original18-r95-child295.yml");
  check("exact visible twin",r.visible_twin_member==="original302-files/host-source/research__checkpoints__serotine90-zero-gap-predecessor__original18-r95-child295-actions-host__workflow.inactive.yml");
  check("actual302 binding authenticates both twins",eq(projected(b302.files[hidden]),projected(r.exact_identity))&&eq(projected(b302.files[twin]),projected(r.exact_identity)));
  check("5924 exact original workflow bytes",r.exact_identity.bytes===5924&&r.exact_identity.computed_git_blob==="78c4f09f62c8c05176b4ce0f360e59cdf0d35beb"&&r.exact_identity.sha256==="6fc2b81bf15a81a5c120dfa603ec345a511dd9899111d74ddb74879313462a56");
  const hiddenNames=Object.keys(b302.files).filter(n=>n.split("/").some(part=>part.startsWith(".")));
  check("only one hidden original302 payload",eq(hiddenNames,[hidden]));
  check("unchanged raw302 binding pointer",eq(projected(r.original302_binding),input.observed.original302_binding.record)&&eq(projected(s.original302.host_binding),input.observed.original302_binding.record));

  function block(text,name,indent=4) {
    const match=new RegExp("^"+" ".repeat(indent)+"def "+name+"\\(","m").exec(text);
    if(!match)throw Error("Missing function "+name);
    const rest=text.slice(match.index+1);
    const end=rest.search(indent===0?/^(?:def |class |if __name__)/m:/^(?:    def |def |class |if __name__)/m);
    return end<0?text.slice(match.index):text.slice(match.index,match.index+1+end);
  }
  for(const name of ["auth_headers","load_modules_and_scope","response_parent","acquire","zip_members","read_member","stream_member","materialize_runtime","execute_remaining","run"])
    check("literal inherited host method "+name,block(host,name)===block(baseHost,name));
  for(const name of ["require","identity","fingerprint","safe_relative","root_directory","safe_parents","file_record","new_bytes","json_bytes","new_json","read_json","expected_record","failure_record","git","current_environment","pin_shape","projected","exact_module"])
    check("literal safe helper "+name,block(host,name,0)===block(baseHost,name,0));
  for(const name of ["materialize_inputs","current_job"])
    check(name+" changes current receipt namespace only",block(host,name).replaceAll("p196-original18-retained314-remaining4-","p196-original18-retained311-remaining4-")===block(baseHost,name));
  check("source gate retains exact two-path activation semantics",block(host,"source_preflight",0).replaceAll("p196-original18-retained314-remaining4-","p196-original18-retained311-remaining4-").replaceAll("ROOT_BOUND_FOR_ONE_RETAINED314_CARRIER_AND_REMAINING4","ROOT_BOUND_FOR_ONE_RETAINED311_CARRIER_AND_REMAINING4")===block(baseHost,"source_preflight",0));
  const outer=block(host,"authenticate_parent_and_original"),inner=block(host,"authenticate_retained311"),normal=block(host,"normalized_upload_members"),binding=block(host,"actual_binding");
  const demands=[
    ["fixed-prefix projection",normal,'logical = name[len(prefix):]'],
    ["all entries under fixed prefix",normal,'require(not outside and len(physical) == regular_files,'],
    ["normalized path safety",normal,'safe_relative(logical)'],
    ["duplicate normalized names rejected",normal,'require(logical not in members,'],
    ["outer exact member closure",outer,'and set(members) == expected_names'],
    ["outer pinned binding read",outer,'self.read_member(archive, members[p["binding"]["member"]], p["binding"])'],
    ["outer native failure exact",outer,'and failed["failure"] == p["failure"]'],
    ["outer no native process",outer,'and failed["native_started"] is False and failed["native_failure"] is None'],
    ["outer current source map exact",outer,'and source["source_records"] == p["reviewed_source_records"]'],
    ["outer original numeric job",outer,'job["id"] == p["job_id"] and job["run_id"] == p["run_id"]'],
    ["all outer payload identities checked",outer,'record = self.stream_member(archive, info, expected, destination)'],
    ["nested archive static identity",outer,'and expected["sha256"] == q["artifact"]["sha256"]'],
    ["nested byte-record cross-join",outer,'projected(nested_record), "actual314 observed whole311 archive")'],
    ["nested311 is not copied",outer,'destination = None'],
    ["single nested read view",outer,'with archive.open(members[p["retained_original311_member"]], "r") as nested_stream:'],
    ["nested seek view bounded",outer,'TimedSeekReader(nested_stream, q["artifact"]["bytes"], self.remaining)'],
    ["whole314 inode fingerprint retained",outer,'require(fingerprint(path.lstat()) == whole_before, "Whole314 changed during nested authentication")'],
    ["known hidden omission only",inner,'and set(members) == expected_names - {omitted}'],
    ["twin must be physically present",inner,'and omitted not in members and twin in members'],
    ["both historical twin records pinned",inner,'for name in (omitted, twin):'],
    ["all carried311 payloads full byte authentication",inner,'rec = self.stream_member(archive, info, expected, destination)'],
    ["visible twin rehashed before restoration",inner,'twin_record, twin_raw = file_record(twin_path, recovery["exact_identity"]["bytes"],'],
    ["source bytes copied from carried twin only",inner,'twin_raw, self.out, readonly=True)'],
    ["restored source compared with original binding",inner,'expected_record(restored_record, projected(binding["files"][omitted]),'],
    ["historical302 physical closure unchanged",inner,'and len(mapped_originals) == 202'],
    ["separate restored-byte provenance",inner,'"restored_bytes_claimed_as_original311_zip_member": False'],
    ["historical bindings never rewritten",inner,'"historical_binding_bytes_modified": False'],
    ["all other omissions forbidden",inner,'"other_missing_members_allowed": []'],
    ["current314 and retained311 records distinct",inner,'"retained_whole311_archive_record": inner_record,'],
    ["current314 whole record honest",inner,'"whole_current314_carrier_record": self.archive_record,'],
    ["current native binding uses actual outer carrier",binding,'"artifact_id": art["id"], "bytes": art["bytes"], "sha256": art["sha256"]'],
    ["current native binding keeps native311 authority",binding,'"root_partial_admission": self.spec["original311"]["root_partial_admission"]'],
    ["current native binding carries separate314 qualification",binding,'"new314_native_acceptance": False']
  ];
  for(const [name,text,needle] of demands)check(name,text.includes(needle));
  check("restoration occurs after all carried311 bytes",inner.indexOf("twin_record, twin_raw")>inner.indexOf("for name, info in sorted(members.items()"));
  check("old historical302 native checks retained",inner.includes('expected_record(old_record, projected(original["host_binding"]), "exact original302 binding")')&&inner.includes('expected_record(projected(inherited[name]), projected(old_binding["files"][name]),'));
  check("raw bindings copied without serialization",outer.includes('new_bytes(view / p["binding"]["member"], raw, self.out, readonly=True)')&&inner.includes('new_bytes(view / p["binding"]["member"], raw, self.out, readonly=True)'));
  for(const [name,text,value] of [["outer p",outer,p],["outer q",outer,q],["inner p",inner,q],["recovery",inner,r]]) {
    const alias=name==="recovery"?"recovery":name.endsWith("q")?"q":"p";
    const accesses=[...text.matchAll(new RegExp("\\b"+alias+'\\["([^"]+)"\\]',"g"))].map(m=>m[1]);
    for(const key of [...new Set(accesses)])check(name+" field exists "+key,Object.prototype.hasOwnProperty.call(value,key));
  }
  const accesses=[...host.matchAll(/\bspec\["([^"]+)"\](?:\["([^"]+)"\])?/g)];
  for(const key of [...new Set(accesses.map(m=>JSON.stringify(m.slice(1))))]) {
    const path=JSON.parse(key);let value=s,ok=true;
    for(const part of path){if(part==null)continue;if(!value||!Object.prototype.hasOwnProperty.call(value,part)){ok=false;break;}value=value[part];}
    check("current spec access exists "+path.filter(Boolean).join("."),ok);
  }

  const oldVirtual=new Set([s.original302.retained_runtime_zip,s.original302.retained_original295_zip]);
  const logical302=[...Object.keys(b302.files),s.original302.host_binding.member].filter(n=>!oldVirtual.has(n)).sort();
  const carried302=logical302.filter(n=>n!==hidden);
  const sameSet=(a,b)=>a.length===b.length&&new Set(a).size===a.length&&a.every(n=>b.includes(n));
  const omissionContract=actual=>!actual.includes(hidden)&&actual.includes(twin)&&sameSet(actual,carried302);
  check("observed302 exact202 physical context",logical302.length===202&&carried302.length===201);
  check("actual source subset permits only known hidden absence",omissionContract(carried302));
  check("additional missing member rejected",!omissionContract(carried302.filter(n=>n!==twin)));
  check("unlisted extra member rejected",!omissionContract([...carried302,"unlisted.olean"]));
  check("hidden leaf must not be silently claimed as carried",!omissionContract([...carried302,hidden]));
  check("restored exact302 context",sameSet([...carried302,hidden],logical302));
  const prefixContract=(names,prefix)=>names.every(n=>n.startsWith(prefix)&&n.length>prefix.length&&!n.slice(prefix.length).split("/").some(part=>part==="."||part===".."));
  check("literal outer prefix accepted for known binding and nested ZIP",prefixContract([r.outer314_prefix+p.binding.member,r.outer314_prefix+p.retained_original311_member],r.outer314_prefix));
  check("bare basename is rejected",!prefixContract([p.binding.member],r.outer314_prefix));
  check("wrong fixed root is rejected",!prefixContract(["other/"+p.binding.member],r.outer314_prefix));
  check("suffix-only candidate is rejected",!prefixContract(["other/"+r.outer314_prefix+p.binding.member],r.outer314_prefix));
  check("parent traversal is rejected",!prefixContract([r.outer314_prefix+"../"+p.binding.member],r.outer314_prefix));
  check("new output is whole314 only",s.paths.archive==="original/original314.zip"&&s.paths.partial==="original/UNVERIFIED-original314.zip"&&s.paths.transport_directory==="retained314-files"&&s.paths.diagnostic_directory==="retained311-files");
  check("nested311 archive has no output copy",r.nested311_materialized_zip_copies===0&&s.custody.whole311_copy_materialized===false);
  check("old311 endpoint explicitly forbidden",s.forbidden_new_artifact_ids.includes(q.artifact.id)&&!s.forbidden_new_artifact_ids.includes(p.artifact.id));
  check("no accepted-prefix native rerun added",s.counts.current_retained_prefix_compiles===0&&s.counts.current_retained_prefix_replays===0&&s.counts.current_retained_prefix_audit_runs===0&&s.counts.ledger_entries_added===0);
  check("same native resource budget",eq(s.native_limits,old.native_limits)&&eq(s.limits,old.limits));
  check("current spec pin propagated",host.includes('SPEC_GIT = "'+rows.spec.after_identity.computed_git_blob+'"'));
  check("workflow host and spec pins exact",wf.includes(rows.host.after_identity.computed_git_blob)&&wf.includes(rows.spec.after_identity.computed_git_blob));
  check("workflow immutable source path",wf.includes(s.workflow.controller_path)&&wf.includes(s.workflow.spec_path));
  check("workflow own branch and path trigger",wf.includes("      - "+s.branch+"\n")&&wf.includes("      - "+s.workflow.active_path+"\n"));
  check("new workflow retains hidden sources",wf.includes("          include-hidden-files: true\n")&&r.new_upload_include_hidden_files===true);
  check("complete and fallback upload paths retained",wf.includes("$"+"{{ runner.temp }}/"+s.paths.output_directory)&&wf.includes("$"+"{{ runner.temp }}/"+s.paths.child_work_directory));
  check("finite unchanged workflow resources",wf.includes("timeout-minutes: 60")&&wf.includes("ulimit -v 8388608")&&wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes("compression-level: 0"));
  check("always collection and full upload",wf.includes("if: always()")&&wf.includes("remaining4_host.py collect")&&wf.includes("uses: actions/upload-artifact@v4"));
  check("no runtime install added",!wf.includes("elan")&&!wf.includes("curl")&&!wf.includes("wget"));
  const patterns=[...wf.matchAll(/^            (\/\S+)$/gm)].map(m=>m[1]);
  const currentPaths=[...new Set([...inv.pairs.map(x=>x.path),...input.inherited.map(x=>x.path),s.workflow.active_path])];
  check("exact15 current source/control paths",currentPaths.length===15&&patterns.length===6);
  for(const path of currentPaths)check("checkout covers "+path,patterns.some(pattern=>("/"+path).startsWith(pattern)));
  check("activation metadata ties current source",activation.controller_git_blob===rows.host.after_identity.computed_git_blob&&activation.spec_git_blob===rows.spec.after_identity.computed_git_blob&&activation.workflow_git_blob===rows.workflow.after_identity.computed_git_blob&&activation.parent_artifact_id===p.artifact.id);
  check("activation stays inactive and unbound",activation.state==="INACTIVE_SOURCE_ONLY"&&activation.base_commit===null&&activation.root_host_review===null&&activation.fresh_carrier_clearance===null);
  check("future execution remains unobserved",Object.values(s.future).every(x=>x===null)&&input.limitations.current_base===null&&input.limitations.current_run===null&&input.limitations.current_job===null);
  check("actual archive bindings still require live read",input.limitations.original314_binding_body==="ARTIFACT_ONLY_REQUIRE_LIVE_IDENTITY_CHECK"&&input.limitations.original311_binding_body==="ARTIFACT_ONLY_REQUIRE_LIVE_IDENTITY_CHECK");
  check("source-only execution qualification",input.limitations.python_ast_or_controller_execution===false&&input.limitations.new_original_requests===0&&input.limitations.native_processes===0&&input.limitations.current_native_acceptance===false);
  return {schema:"p196-original18-retained314-focused-source-checks-v1",status:"PASS_SOURCE_ONLY",pass_count:checks.length,
    selected_host:rows.host.after_identity,selected_spec:rows.spec.after_identity,
    source_pairs:6,derivation_stages:stageCount,positions,
    unchanged_native_scope:{modules:4,endpoints:5,arguments:69,stages:[15,26],retained_objects:21,final_objects:25},
    current_paths:currentPaths,sparse_patterns:patterns,
    no_python_ast_controller_native_or_original_acquisition:true,checks};
}
