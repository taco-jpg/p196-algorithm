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

const E = {
  "selected": {
    "source": "6d712fe9a494cf1abfe7fff765ea0a2f09a6e005",
    "audit": "fb3b900e905d634ca069bfc0bc3856efd1e5b170",
    "api": "52eb319dbff521dad735ea4f021f360187dae8eb",
    "types": "9231a5258d3303cdc71818ff950cc12e7bb4e1fa",
    "dag": "b49fe7c2d17529d24a1d54f6fd92b4d1e57435f7"
  },
  "foundation": "8a865176625283648a8a20dd2411ed77670eb0a2",
  "donor": "673f66619f52acd35fedf116da3c52bd00d17335",
  "supplied_diagnostic": "39cece54f6dc3c22c85246c0922e51a07a93db47",
  "supplied_enumerator": "4e3d2f3dc4efb0a1f83ec9cfd2132dc70dac2c68",
  "local_sanity": "5533522b9f52b43cd2e94a2dafea2c4af15657a5",
  "bounded_novelty": "24f3ccb9c347df8c90cfa1c534b3c40610cfd6f2",
  "byte_utility": "61094a018a439ca09337395e61977ffd1612c009",
  "inverse": "b2f7509b67e82a0ac9fc2e7d5d4beb7233e4f4ae"
};

function verifySixthOutputBound(I) {
  const U = P196RawDataBytes;
  const checks = [];
  const assert = (name, ok, detail = null) => {
    if (!ok) throw new Error(name + (detail === null ? "" : ": " + JSON.stringify(detail)));
    checks.push({name, pass: true, detail});
  };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const identity = s => U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const occurrences = (s,t) => s.split(t).length-1;
  const record = (r, pin, name) => {
    const actual = identity(r.body);
    assert(name+" exact Git identity", actual.computed_git_blob === pin);
    assert(name+" exact byte length", actual.bytes === r.bytes);
    assert(name+" exact SHA256", actual.sha256 === r.sha256);
    return actual;
  };
  assert("input schema", I.schema === "p196-one-five-ten-twelve-eleven-sixth-bound-author-input-v1");
  assert("selected five complete files", I.selected_files.length === 5);
  const F = {};
  for (const f of I.selected_files) {
    assert("unique selected file "+f.key, F[f.key] === undefined);
    record(f, E.selected[f.key], f.key);
    F[f.key] = f;
  }
  for (const key of ["foundation","donor","supplied_diagnostic","supplied_enumerator","local_sanity","bounded_novelty","byte_utility","inverse"]) record(I[key],E[key],key);
  const s=F.source.body, a=F.audit.body;
  const api=JSON.parse(F.api.body), types=JSON.parse(F.types.body), dag=JSON.parse(F.dag.body);
  const inv=JSON.parse(I.inverse.body);
  const module="P196.Actual196NongrowthAdjacency.ZeroGapOneFiveTenTwelveElevenSixthBound";
  const names=["one_five_ten_twelve_eleven_sixth_le_fifteen","one_five_ten_twelve_eleven_sixteen_false"];
  assert("module namespace", api.module === module && types.module === module);
  assert("full source identity in API", same(api.source,identity(s)));
  assert("full audit identity in API", same(api.audit,identity(a)));
  assert("full source identity in types", same(types.source,identity(s)));
  assert("full audit identity in types", same(types.audit,identity(a)));
  assert("source-only API", api.status === "SOURCE_ONLY_NATIVE_PENDING");
  assert("no native authority", same(api.native,{compiled:false,imported_audits_executed:false,axioms_observed:null,run:null,artifact:null}));
  assert("one module two endpoints nineteen arguments", same(api.counts,{modules:1,public_endpoints:2,explicit_arguments:19,private_helper_theorems:1,support_definitions:0}));
  assert("source only Foundation import", same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  assert("audit imports exact new module", same([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[module]));
  assert("source namespace opens once", occurrences(s,"namespace "+module+"\n") === 1);
  assert("source namespace closes once", occurrences(s,"end "+module+"\n") === 1);
  assert("audit namespace open", a.includes("open "+module+"\n"));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]) assert("source option "+option,s.includes(option+"\n"));
  const lexical = (body,label) => {
    let depth=0,line=false,string=false,escape=false,masked="",nested=0;
    for(let i=0;i<body.length;i++){
      const c=body[i],n=body[i+1];
      if(line){if(c==="\n")line=false;masked+=c==="\n"?"\n":" ";continue;}
      if(depth){
        if(c==="/"&&n==="-"){depth++;nested++;masked+="  ";i++;continue;}
        if(c==="-"&&n==="/"){depth--;masked+="  ";i++;continue;}
        masked+=c==="\n"?"\n":" ";continue;
      }
      if(string){
        masked+=c==="\n"?"\n":" ";
        if(escape){escape=false;continue;}
        if(c==="\\"){escape=true;continue;}
        if(c==='"')string=false;
        continue;
      }
      if(c==="-"&&n==="-"){line=true;masked+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth++;masked+="  ";i++;continue;}
      if(c==='"'){string=true;masked+=" ";continue;}
      if(c==="-"&&n==="/")throw new Error(label+" unmatched comment terminator");
      masked+=c;
    }
    assert(label+" closed comments and strings",depth===0&&!string&&!escape);
    assert(label+" no accidental nested comment",nested===0);
    const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of masked){if("([{⟨".includes(c))stack.push(c);else if(pairs[c]){if(stack.pop()!==pairs[c])throw new Error(label+" delimiter mismatch");}}
    assert(label+" balanced source delimiters",stack.length===0);
    assert(label+" no unjustified proof placeholder",!/\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac)\b/.test(masked));
    return masked;
  };
  const sm=lexical(s,"Lean source"),am=lexical(a,"imported audit");
  assert("two public declarations",same([...sm.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),names));
  assert("one copied private helper",same([...sm.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]),["growing_next_emission"]));
  assert("no new support definition",!/^((private|protected)\s+)?(def|abbrev|opaque|instance)\b/m.test(sm));
  assert("two full imported examples",[...am.matchAll(/^example\b/gm)].length===2);
  assert("types expose two endpoints",types.endpoints.length===2 && types.arity_total===19);
  const wantedArgs=["v","V","hv","hV","h0","h1","h2","h3","h4"];
  for(let i=0;i<2;i++){
    const e=api.endpoints[i],t=types.endpoints[i],wanted=i===0?wantedArgs:[...wantedArgs,"h5"];
    assert("endpoint "+i+" exact name",e.name===names[i]&&e.qualified_name===module+"."+names[i]);
    assert("endpoint "+i+" explicit arity",e.arity===wanted.length);
    assert("endpoint "+i+" exact full caller order",same(e.arguments.map(x=>x.name),wanted));
    assert("endpoint "+i+" literal source header",occurrences(s,e.full_header+e.source_delimiter)===1&&e.source_delimiter===" := by");
    assert("endpoint "+i+" no ambiguous trailing header space",e.full_header===e.full_header.trimEnd());
    assert("endpoint "+i+" literal audit header",occurrences(a,e.full_example_header+e.audit_delimiter)===1&&e.audit_delimiter===" := by");
    assert("endpoint "+i+" source-to-audit declaration label only",e.full_header.replace("theorem "+e.name,"example")===e.full_example_header);
    assert("endpoint "+i+" full imported application",occurrences(a,"exact "+e.call)===1&&e.call===e.name+" "+wanted.join(" "));
    assert("endpoint "+i+" full type retained",e.full_header==="theorem "+e.name+"\n"+e.full_type);
    for(const key of ["name","qualified_name","arity","arguments","result","full_header","full_type","full_example_header","source_delimiter","audit_delimiter"])assert("endpoint "+i+" type metadata "+key,same(t[key],e[key]));
    const parsed=[...e.full_type.matchAll(/\(([A-Za-z0-9_]+)\s*:\s*([^()]+)\)/g)].map(m=>({name:m[1],type:m[2].trim()}));
    assert("endpoint "+i+" all declared binders parsed",same(parsed,e.arguments));
    assert("endpoint "+i+" source axiom-print command",occurrences(s,"#print axioms "+e.name+"\n")===1);
    assert("endpoint "+i+" imported axiom-print command",occurrences(a,"#print axioms "+e.qualified_name+"\n")===1);
  }
  assert("width six exact caller",api.endpoints[0].arguments[3].type==="6 ≤ V");
  assert("admissibility exact caller",api.endpoints[0].arguments[2].type==="Admissible V v");
  for(let j=0;j<5;j++)assert("output premise "+j+" exact",api.endpoints[0].arguments[j+4].type==="nextColumns v V "+j+" = "+[1,5,10,12,11][j]);
  assert("bound exact conclusion",api.endpoints[0].result==="nextColumns v V 5 ≤ 15");
  assert("exclusion exact sixth premise",api.endpoints[1].arguments[9].type==="nextColumns v V 5 = 16");
  assert("exclusion exact conclusion",api.endpoints[1].result==="False");
  assert("exclusion uses full bound caller",s.includes("one_five_ten_twelve_eleven_sixth_le_fifteen v V hv hV h0 h1 h2 h3 h4\n  omega"));
  assert("no supplied growth assumption in public callers",api.endpoints.every(e=>e.arguments.every(p=>p.name!=="hG"&&p.name!=="hg")));
  assert("five forward/reflected transition cells",same([...sm.matchAll(/folded_carry_transition v V ([0-4]) /g)].map(m=>Number(m[1])),[0,1,2,3,4]));
  assert("five delayed-emission calls",same([...sm.matchAll(/growing_next_emission v V ([0-4]) hv/g)].map(m=>Number(m[1])),[0,1,2,3,4]));
  assert("positive leading coefficient retained",s.includes("have hPositive := hv.2.1"));
  assert("growth derived by nongrowth contradiction",s.includes("have hG : carry v V = 1 := by\n    have bG :=")&&s.includes("by_cases hNG : carry v V = 0")&&s.includes("next_column_no_overflow v V 0 hv.1 hv.2.2.2.1 hNG"));
  assert("outer growth identity exact",s.includes("next_column_overflow_outer v V hv.1 hG"));
  assert("leading input forced ten",s.includes("have hv0 : v 0 = 10 := by omega"));
  assert("first low carry derived one",s.includes("have hL1 : carry v 1 = 1 := by omega"));
  for(let j=1;j<=4;j++){
    assert("input cell "+j+" bounded",s.includes("have b"+j+" := hv.2.2.1 "+j+" (by omega)"));
    assert("reflected subtraction "+j+" normalized",s.includes("have hIndex"+j+" : V-1-"+j+" = V-"+(j+1)+" := by omega")&&s.includes("rw [hIndex"+j+"] at hHigh"+j));
    assert("low recurrence "+(j+1)+" literal index",s.includes("change carry v "+(j+1)+" = (v "+j+" + carry v "+j+") / 10 at hLow"+(j+1)));
    assert("profile "+j+" uses actual carry",s.includes("have hv"+j+" : v "+j+" = "+[null,4,6,6,5][j]+" + 9 * carry v "+(j+1)+" := by omega"));
    assert("output emission "+j+" explicit normalization",s.includes("change nextColumns v V "+j+" =\n    (v "+j+" + carry v "+j+") % 10 + (v "+(j-1)+" + carry v (V-"+j+")) % 10 at hEmit"+j));
  }
  for(let j=1;j<=5;j++){
    assert("low carry "+j+" bit bound",s.includes("have bL"+j+" := carry_bounded v V hv.2.2.1 "+j+" (by omega)"));
    assert("reflected carry "+j+" bit bound",s.includes("have bH"+j+" := carry_bounded v V hv.2.2.1 (V-"+j+") (Nat.sub_le V "+j+")"));
  }
  assert("delayed sixth bound exact",s.includes("have hDelayedBound : (v 4 + carry v (V-5)) % 10 ≤ 6 := by omega"));
  assert("ordinary sixth summand bound exact",s.includes("have hUnitsBound : (v 5 + carry v 5) % 10 ≤ 9 := by omega"));
  assert("sixth emission exact indices",s.includes("change nextColumns v V 5 =\n    (v 5 + carry v 5) % 10 + (v 4 + carry v (V-5)) % 10 at hEmit5\n  omega"));
  assert("Foundation admissibility contract",I.foundation.body.includes("def Admissible (L : Nat) (q : Nat → Nat) : Prop :=\n  0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  for(const name of dag.foundation_declarations)assert("Foundation declaration exists "+name,new RegExp("(?:def|theorem) "+name+"\\b").test(I.foundation.body));
  assert("DAG exact counts",dag.project_nodes===2&&dag.project_edges===1&&dag.nodes.length===2&&dag.edges.length===1);
  assert("DAG exact topological order",same(dag.topological_order,["P196.Foundations.LychrelDigitSums",module]));
  assert("DAG sole direct import",same(dag.edges,[{importer:module,imported:"P196.Foundations.LychrelDigitSums"}]));
  assert("DAG Foundation identity",dag.nodes[0].git_blob===E.foundation);
  assert("DAG new source identity",dag.nodes[1].git_blob===E.selected.source);
  assert("DAG no runtime credit",dag.nodes.every(n=>n.native_credit_in_this_packet===0));
  assert("five complete inverse pairs",inv.file_pairs.length===5);
  for(let i=0;i<inv.file_pairs.length;i++){
    const p=inv.file_pairs[i],f=I.selected_files[i];
    assert("inverse "+i+" exact path",p.path===f.path);
    assert("inverse "+i+" original absence",p.kind==="create"&&same(p.before,{exists:false,body:null,identity:null}));
    assert("inverse "+i+" full selected body",p.after.exists&&p.after.body===f.body&&same(p.after.identity,identity(f.body)));
    assert("inverse "+i+" exact forward creation",p.stages.length===1&&p.stages[0].operation==="create_whole_file"&&p.stages[0].position_utf16===0&&p.stages[0].before===null&&p.stages[0].after===f.body);
    assert("inverse "+i+" exact reverse deletion",p.inverse_operation==="remove_exact_created_file"&&p.after.body===p.stages[0].after&&p.before.body===p.stages[0].before);
  }
  assert("three full component correspondences",inv.component_correspondence.length===3);
  const spanCheck=(body,x,label)=>{
    assert(label+" exact UTF16 span",body.slice(x.start_utf16,x.end_utf16)===x.text);
    assert(label+" exact UTF8 start",U.utf8Encode(body.slice(0,x.start_utf16),U.LIMITS.logical_record_bytes).length===x.start_utf8);
    assert(label+" exact UTF8 end",U.utf8Encode(body.slice(0,x.end_utf16),U.LIMITS.logical_record_bytes).length===x.end_utf8);
  };
  const helper=inv.component_correspondence[0];
  assert("donor complete body exact",helper.donor_body===I.donor.body&&helper.donor_git_blob===E.donor);
  assert("helper byte-exact copy",helper.before_text===helper.after_text&&helper.donor_span.text===helper.target_span.text&&helper.before_text===helper.target_span.text);
  assert("helper donor untouched",helper.donor_mutated===false&&helper.new_endpoint_credit===0);
  spanCheck(I.donor.body,helper.donor_span,"donor helper");
  spanCheck(s,helper.target_span,"selected helper");
  assert("donor public theorem not duplicated",!s.includes("one_six_high_third_forces_fourth_at_least_seven"));
  for(let i=0;i<2;i++){
    const c=inv.component_correspondence[i+1],e=api.endpoints[i];
    spanCheck(s,c.source_span,"source header "+i);
    spanCheck(a,c.audit_span,"audit header "+i);
    assert("header "+i+" forward transformation",c.source_span.text.replace(c.replacement.before,c.replacement.after)===c.audit_span.text);
    assert("header "+i+" exact inverse",c.audit_span.text.replace(c.replacement.after,c.replacement.before)===c.source_span.text);
    assert("header "+i+" full result retained",c.retained_full_type===e.full_type&&c.delimiter===" := by");
  }
  const fn=new Function(I.supplied_enumerator.body+";return enumerateEarlierInputPrefix;")();
  const results=[0,1].map(g=>fn([1,5,10,12,11],g));
  const sanity=JSON.parse(I.local_sanity.body);
  assert("saved local diagnostic reproduces",same(results,sanity.runs));
  assert("nongrowing necessary path counts",same(results[0].layerCounts,[1,1,1,1,1]));
  assert("nongrowing trace violates positive leading coefficient",results[0].traces.length===1&&results[0].traces[0].input[0]===0);
  assert("growing necessary path counts",same(results[1].layerCounts,[2,4,8,16,32]));
  assert("all growing physical profiles match",results[1].traces.every(t=>t.input[0]===10&&t.input[1]===4+9*t.low[2]&&t.input[2]===6+9*t.low[3]&&t.input[3]===6+9*t.low[4]&&t.input[4]===5+9*t.low[5]));
  assert("all delayed sixth summands at most six",results[1].traces.every(t=>(t.input[4]+t.high[5])%10<=6));
  assert("maximum necessary delayed summand six",Math.max(...results[1].traces.map(t=>(t.input[4]+t.high[5])%10))===6);
  assert("ordinary residue plus delayed bound fifteen",9+6===15);
  assert("diagnostic makes no word-realization or Lean claim",results.every(r=>r.global_word_realization===false&&r.lean_verified===false));
  const historical=JSON.parse(I.supplied_diagnostic.body);
  const targets=historical.rows.filter(r=>same(r.target.slice(0,6),[1,5,10,12,11,16]));
  assert("three saved unwanted histories retained",targets.length===3&&targets.every(r=>r.a===0&&r.b===0));
  for(let i=0;i<targets.length;i++){
    const r=targets[i];
    assert("saved unwanted history "+i+" growing trace absent",r.incoming[1].traces.length===0&&r.incoming[1].layerCounts[5]===0);
    assert("saved unwanted history "+i+" nongrowing leading zero",r.incoming[0].traces.length===1&&r.incoming[0].traces[0].input[0]===0);
  }
  const novelty=JSON.parse(I.bounded_novelty.body);
  assert("two bounded default-branch source checks",novelty.default_branch_queries.length===2&&novelty.default_branch_queries.every(x=>x.result.results.length===0));
  assert("bounded issue505 exact-prefix check",novelty.issue505_comments_examined===192&&novelty.exact_prefix_matches.length===0);
  assert("cached supplier comparison qualified",novelty.peer_cached_no_overlap.includes("no cached identical bound")&&novelty.qualification.includes("no exhaustive novelty claim"));
  assert("scope exact",same(I.scope,{modules:1,endpoints:2,args:19,arities:[9,10],project_nodes:2,project_edges:1}));
  assert("no native/provider/ref action claimed",same(I.runtime,{lean_execution:false,native_receipt:null,provider_requests:0,ref_mutations:0}));
  return {
    schema:"p196-one-five-ten-twelve-eleven-sixth-bound-source-checks-v1",
    status:"PASS_SOURCE_ONLY_NATIVE_PENDING",
    checks_passed:checks.length,
    source:E.selected.source,
    audit:E.selected.audit,
    scope:I.scope,
    inverse:{whole_files:5,creation_stages:5,creation_positions:5,helper_copy_components:1,full_header_components:2},
    diagnostic_scope:"Supplied finite necessary-equation diagnostic reproduced; no orbit scan, word-realizability claim, or native proof execution.",
    native:{compiled:false,imported_audits_executed:false,observed_axioms:null},
    checks
  };
}
