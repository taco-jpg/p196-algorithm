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


function verifyNongrowing1047Source(input) {
  const U=P196RawDataBytes, checks=[];
  const ck=(id,ok,detail)=>{if(!ok)throw Error(id+": "+detail);checks.push({id,pass:true,detail});};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), n=(s,t)=>s.split(t).length-1;
  const R=input.records,E=input.expected;
  const pins={source:"2670034f511240240802106ffd2a3dec26328f1d",api:"728bf8c4ef6cb4e1402a91d9dbd778a9ab415be7",types:"bdf02ecc7b386d32a00a52aad7a14287167f40b4",audit:"75f101bd3202742d00af583ed90e42ef84001c78",inverse:"66da9726a14e2afab4833e0fbb16319682bf0d53",foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",tenThirteen:"50864499c100ec0ca70d3ef40dcf54af139a8561",outerTen:"f04e9e2f4765d95b7999527cb6730768a964c6d7",clock:"5207a3b59edc247497c92b80195729de356335ed",spec239:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d",diagnostic:"d9c552b981a56ca4b490d763c5e5d6864cdbf201"};
  ck("input-schema",input.schema==="p196-nongrowing1047-author-input-v1","Complete source-only author input.");
  ck("eleven-record-set",eq(Object.keys(R),Object.keys(pins)),"Eleven complete literal text records.");
  for(const [k,pin]of Object.entries(pins)){
    const r=R[k],i=U.rawIdentity(U.utf8Encode(r.content,U.LIMITS.logical_record_bytes));
    ck("raw-identity-"+k,r.git_blob===pin&&i.computed_git_blob===pin&&i.bytes===r.bytes&&i.sha256===r.sha256,"Exact bytes, SHA256 and Git identity.");
  }
  const S=R.source.content,A=JSON.parse(R.api.content),T=JSON.parse(R.types.content),Q=R.audit.content,I=JSON.parse(R.inverse.content),F=R.foundation.content,D=JSON.parse(R.diagnostic.content),P=JSON.parse(R.spec239.content);
  const mod="P196.Actual196NongrowthAdjacency.ZeroGapNongrowingTenFourSevenIncomingProfile",ep=mod+".nongrowing_ten_four_seven_incoming_profile";
  const args=["u","t","U","T","a","b","hu","hWidth","hEdge","hNG","ha","hb","h0","h1","h2","h3","h4"];
  ck("module-endpoint",A.module===mod&&A.endpoint===ep&&T.module===mod&&T.endpoint===ep&&E.module===mod&&E.endpoint===ep,"One exact new public endpoint.");
  ck("primary-bindings",A.source===pins.source&&A.source_bytes===R.source.bytes&&A.full_type===pins.types&&A.full_imported_audit===pins.audit,"All primary source/type/audit pins.");
  ck("full17-interface",eq(A.explicit_arguments,args)&&eq(T.explicit_arguments,args)&&eq(E.arguments,args)&&A.explicit_argument_count===17&&T.argument_count===17,"All17 arguments remain ordered.");
  const parsed=[...E.header.matchAll(/\(([^()]*)\)/g)].flatMap(m=>m[1].split(":")[0].trim().split(/\s+/));
  ck("independent-binder-count",eq(parsed,args),"Header binders independently yield17.");
  ck("complete-source-header",A.full_header===E.header&&T.full_public_header===E.header&&n(S,E.header+":= by")===1,"Exact full public header in source/API/type.");
  ck("literal-header-delimiter",E.header.endsWith(" ")&&A.proof_delimiter===":= by"&&n(S,E.header+" := by")===0,"Trailing space uses the literal ':= by' boundary.");
  ck("full-imported-example",n(Q,E.header.replace("theorem nongrowing_ten_four_seven_incoming_profile","example")+":= by")===1&&Q.includes("    "+args.join(" ")+"\n"),"The full17 imported example supplies every argument.");
  ck("audit-profile-namespace",Q.startsWith("import "+mod+"\n")&&Q.includes("open "+mod+"\n")&&Q.includes("#print axioms "+ep),"Audit resolves the public profile and prints the exact theorem axioms.");
  ck("source-declaration-counts",(S.match(/^theorem /gm)||[]).length===1&&(S.match(/^private theorem /gm)||[]).length===1&&(S.match(/^def /gm)||[]).length===1,"One public theorem, one local wrapper, one public support definition.");
  ck("foundation-only-import",eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]),"Sole project import is the accepted Foundation.");
  ck("namespace-boundaries",S.includes("namespace "+mod+"\n")&&S.endsWith("end "+mod+"\n"),"Exact source namespace boundaries.");
  for(const o of E.options)ck("option-"+o,S.includes("set_option "+o+"\n")&&Q.includes("set_option "+o+"\n"),"Source and audit keep "+o+".");
  ck("ordinary-proof-source",!/\b(sorry|admit|native_decide|unsafe)\b|^axiom |#eval|skipKernelTC/m.test(S),"No unchecked proof device, evaluator, or added axiom.");
  ck("no-ground-decide",!/\bdecide\b/.test(S),"No redundant decide after ground quotient rewrites.");
  ck("no-invented-actual-ancestor",!/\b(Canonical|orbit|Classical\.choose)\b/.test(S),"No caller age, actual orbit row, or replacement canonical witness.");
  for(const [id,s]of [["admissible","(hu : Admissible U u)"],["width","(hWidth : nextWidth u U = T)"],["full-edge","(hEdge : ∀ i, i < T → nextColumns u U i = t i)"],["clock","(hNG : carry u U = 0)"],["bits","(ha : a ≤ 1) (hb : b ≤ 1)"],["five-target-coefficients","(h0 : t 0 = 10)\n    (h1 : t 1 = 4+9*a)\n    (h2 : t 2 = 7+9*b)\n    (h3 : t 3 = 4)\n    (h4 : t 4 = 9)"]])ck("physical-"+id,E.header.includes(s),"Exact retained "+id+" premise.");
  ck("derived-room-not-premise",!/\(h\w*\s*:\s*\d+\s*≤\s*[UT]\)/.test(E.header)&&A.physical_scope.caller_width_lower_bound===false,"Width room is derived.");
  ck("four-result-components",E.header.endsWith("5 ≤ U ∧ 5 ≤ T ∧ U = T ∧ NongrowingTenFourSevenProfile u U a b ")&&T.outer_fact_count===4,"U=T≥5 plus the complete profile.");
  ck("literal-support-definition",eq(A.public_support_definitions,T.public_support_definitions)&&A.public_support_definitions.length===1&&A.public_support_definitions[0].full_definition===E.support_definition&&n(S,E.support_definition)===1,"Complete support definition is literal in all interfaces.");
  ck("six-correlated-disjuncts",T.case_count===6&&T.case_fact_count===5&&n(E.support_definition,"(a = ")===6&&n(E.support_definition,") ∨\n")===5,"Six complete disjuncts, each retaining both bits and all three vectors.");
  const low="[carry u 0, carry u 1, carry u 2, carry u 3, carry u 4, carry u 5]";
  const high="[carry u U, carry u (U-1), carry u (U-2), carry u (U-3),\n        carry u (U-4), carry u (U-5)]";
  ck("all-twelve-actual-cuts",n(E.support_definition,low)===6&&n(E.support_definition,high)===6&&eq(T.low_indices,[0,1,2,3,4,5])&&eq(T.high_indices,["U","U-1","U-2","U-3","U-4","U-5"]),"Every branch preserves six actual low and six actual high cuts.");
  const rows=[
    {a:0,b:0,prefix:[5,2,3,12,4],low:[0,0,0,0,1,0],high:[0,0,0,1,0,0]},
    {a:0,b:0,prefix:[5,2,3,12,9],low:[0,0,0,0,1,1],high:[0,0,0,1,0,0]},
    {a:0,b:1,prefix:[5,2,8,2,4],low:[0,0,0,0,0,0],high:[0,0,0,0,0,1]},
    {a:1,b:0,prefix:[5,6,13,11,14],low:[0,0,0,1,1,1],high:[0,0,1,1,1,0]},
    {a:1,b:1,prefix:[5,6,18,1,9],low:[0,0,0,1,0,0],high:[0,0,1,0,1,1]},
    {a:1,b:1,prefix:[5,6,18,1,14],low:[0,0,0,1,0,1],high:[0,0,1,0,1,1]}
  ];
  ck("exact-six-row-data",eq(E.rows,rows)&&eq(T.rows,rows)&&eq(A.conclusions.rows,rows),"All selected coefficient/carry records are exact.");
  const old=D.result.filter(x=>x.growing===0).flatMap(x=>x.paths.map(y=>({a:x.a,b:x.b,prefix:y.xs,low:y.low,high:y.high})));
  ck("saved-diagnostic-comparison",eq(old,rows)&&D.status==="COMPUTATIONAL_EXPLORATION_NOT_LEAN_VERIFIED","Only six supplied NG records are compared, without running the generator.");
  const ls=x=>"["+x.join(", ")+"]";
  rows.forEach((r,j)=>{
    const clause="  (a = "+r.a+" ∧ b = "+r.b+" ∧\n    [u 0, u 1, u 2, u 3, u 4] = "+ls(r.prefix)+" ∧\n    "+low+" =\n      "+ls(r.low)+" ∧\n    "+high+" = "+ls(r.high)+")";
    ck("literal-case-"+j,n(E.support_definition,clause)===1,"Complete literal profile case "+j+".");
    const t=[10,4+9*r.a,7+9*r.b,4,9];
    ck("five-fixed-cells-"+j,r.prefix.every((x,i)=>x<=18&&r.low[i]<=1&&r.high[i]<=1&&Math.floor((x+r.low[i])/10)===r.low[i+1]&&Math.floor((x+r.high[i+1])/10)===r.high[i]&&(x+r.low[i])%10+(x+r.high[i+1])%10===t[i]&&t[i]+10*(r.low[i+1]+r.high[i])===2*x+r.low[i]+r.high[i+1]),"Five direct low/high/emission/balance identities for fixed record "+j+".");
  });
  ck("both-fifth-alternatives-retained",rows.filter(r=>r.a===0&&r.b===0).map(r=>r.prefix[4]).join(",")==="4,9"&&rows.filter(r=>r.a===1&&r.b===1).map(r=>r.prefix[4]).join(",")==="9,14","Neither two-way fifth-column alternative is discarded.");
  ck("symbolic-prefix-formulas",rows.every(r=>r.prefix[0]===5&&r.prefix[1]===2+4*r.a&&r.prefix[2]===3+10*r.a+5*r.b&&r.low[3]===r.a&&r.high[3]+r.b===1),"Fixed records agree with the actual first-three-cell formulas.");
  ck("local-wrapper-literal",n(S,E.helper)===1&&E.helper.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&E.helper.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG"),"Wrapper preserves the exact public laws and actual row hypotheses.");
  ck("wrapper-index-normalization",E.helper.includes("have hIndex : U-1-i = U-(i+1) := by omega")&&E.helper.includes("rw [hIndex] at hHigh hEmit"),"Backward index equality is rewritten before use.");
  for(const name of ["folded_carry_transition","next_column_no_overflow","carry_bounded"])ck("foundation-public-"+name,new RegExp("^theorem "+name+"\\b","m").test(F),"Existing "+name+" is public.");
  ck("five-cell-ten-bit-specializations",n(S,"nongrowing_cell_balance u U ")===5&&n(S,"carry_bounded u U hu.2.2.1 ")===10,"Five actual cell calls and ten active carry bounds.");
  for(let i=0;i<5;i++){
    const lo="change carry u "+(i+1)+" = (u "+i+" + carry u "+i+") / 10 at hLow"+(i+1);
    const hi="change carry u "+(i===0?"U":"(U-"+i+")")+" = (u "+i+" + carry u (U-"+(i+1)+")) / 10 at hHigh"+i;
    ck("concrete-cell-indices-"+i,S.includes(lo)&&S.includes(hi)&&S.includes("at hEmit"+i),"Low/high/emission atoms normalized at cell"+i+".");
  }
  ck("first-three-low-rewrites",S.includes("rw [hl0, Nat.add_zero] at hLow1 hEmit0")&&S.includes("rw [hl1, Nat.add_zero] at hLow2 hEmit1")&&S.includes("rw [hSecond.2.1, Nat.add_zero] at hLow3 hEmit2"),"Known low cuts are rewritten before scalar reasoning.");
  ck("first-three-high-rewrites",S.includes("rw [hNG] at hHigh0 hEmit0")&&S.includes("rw [hr1] at hHigh1 hEmit1")&&S.includes("rw [hSecond.2.2] at hHigh2 hEmit2"),"Known reflected cuts are rewritten before scalar reasoning.");
  ck("width-one-parity",S.includes("hu.2.2.2.2 0 hUpos (by omega)")&&S.indexOf("have hU2")<S.indexOf("have hOut1"),"Actual odd-centre parity excludes width1 before column1.");
  ck("width-two-symmetry",S.includes("rw [hIndex, hu0, hSecond.1] at hSym")&&S.indexOf("have hU3")<S.indexOf("have hOut2"),"Actual symmetry excludes width2 before column2.");
  ck("width-three-symmetry",S.includes("have hIndex : U-1-2 = 0 := by omega")&&S.includes("rw [hIndex, hu0, hThird.1] at hSym"),"Width3 identifies u2 with u0=5.");
  ck("width-four-symmetry",S.includes("have hIndex : U-1-2 = 1 := by omega")&&S.includes("rw [hIndex, hSecond.1, hThird.1] at hSym"),"Width4 identifies u2 with u1.");
  ck("room-before-columns-three-four",S.indexOf("have hU5 : 5 ≤ U")<S.indexOf("have hOut3")&&S.indexOf("have hU5 : 5 ≤ U")<S.indexOf("have hOut4"),"All last-two-column statements follow derived width≥5.");
  ck("five-same-edge-transports",(S.match(/\(hEdge [0-4] \(by omega\)\)/g)||[]).length===5&&[0,1,2,3,4].every(i=>S.includes("(hEdge "+i+" (by omega)).trans h"+i)),"Every target equation is transported through the same full edge.");
  ck("fourth-cell-cut-rewrites",n(S,"rw [hl3] at hLow4 hEmit3")===4&&n(S,"rw [hr3] at hHigh3 hEmit3")===4,"All four branches rewrite both actual incoming cuts at column3.");
  ck("fifth-cell-cut-rewrites",n(S,"rw [hl4] at hLow5 hEmit4")===4&&n(S,"rw [hr4] at hHigh4 hEmit4")===4,"All four branches rewrite both actual incoming cuts at column4.");
  ck("actual-fifth-bit-splits",n(S,"have hCases : carry u 5 = 0 ∨ carry u 5 = 1 := by omega")===2&&n(S,"rcases hCases with hl5 | hl5")===2,"The actual fifth carry splits each nonunique case.");
  ck("six-complete-constructors",n(S,"simp only [hu0, hu1, hu2, hu3, hu4]")===6&&n(S,"simp only [hl0, hl1, hl2, hl3, hl4, hl5]")===6&&n(S,"simp only [hNG, hr1, hr2, hr3, hr4, hr5]")===6,"Six constructors return all actual row coefficients and cuts.");
  ck("ng-exact-width-conclusion",S.includes("simpa only [nextWidth, hNG, if_true] using hWidth")&&S.includes("refine ⟨hU5, by omega, hUT, ?_⟩"),"Exact U=T is derived from the retained width relation.");
  ck("minimal-two-source-closure",A.source_import_closure.length===2&&A.source_import_closure[0].source===pins.source&&A.source_import_closure[1].source===pins.foundation&&eq(A.source_import_closure[1].imports,["Std"]),"Only new source and accepted Foundation.");
  ck("existing-foundation-authority",P.all_parent_keys["P196.Foundations.LychrelDigitSums"]===A.source_import_closure[1].accepted_key&&A.source_import_closure[1].accepted_key==="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7","Saved original239 source authority; no current ledger insertion.");
  ck("bounded-supplier-check",eq(A.held_supplier_check.sources,[pins.tenThirteen,pins.outerTen,pins.clock])&&A.held_supplier_check.exhaustive_repository_absence_claim===false,"Held supplier scope is bounded.");
  ck("four-complete-inverses",I.file_count===4&&I.stage_count===4&&I.position_count===4&&I.files.length===4,"Four literal whole-file creation inverses.");
  I.files.forEach((f,j)=>{
    const k=["source","api","types","audit"][j];let x=f.before;
    for(const s of f.stages){if(x.slice(s.position,s.position+s.remove.length)!==s.remove)throw Error("forward span");x=x.slice(0,s.position)+s.insert+x.slice(s.position+s.remove.length);}
    const forward=x===f.after;
    for(const s of [...f.stages].reverse()){if(x.slice(s.position,s.position+s.insert.length)!==s.insert)throw Error("reverse span");x=x.slice(0,s.position)+s.remove+x.slice(s.position+s.insert.length);}
    ck("whole-forward-inverse-"+k,forward&&x===f.before&&f.before===""&&f.after===R[k].content&&f.before_git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"&&f.after_git_blob===pins[k],"Complete forward/inverse for "+k+".");
  });
  ck("frozen-sources-unchanged",I.parent_module_mutations===0&&I.foundation_source_unchanged===pins.foundation&&I.growing_companion_unchanged==="8ade6612d268b071ba56e820982ca01d456c94ab","Existing sources stay unchanged.");
  ck("current-authority-null",[A.native,A.base,A.run,A.accepted_key,T.native,I.native].every(x=>x===null),"No invented current native authority.");
  ck("zero-native-and-search",Object.values(input.operations).every(x=>x===0)&&Object.values(A.operations).every(x=>x===0)&&A.proof_scope.diagnostic_generation_reexecuted===false,"No native, provider, refs, new enumeration, or orbit scan.");
  ck("necessary-only",A.conclusions.necessary_only===true&&A.conclusions.realizability_claim===false&&A.physical_scope.added_actual_orbit_ancestor===false,"No full-row realization or actual occurrence claim.");
  return {schema:"p196-nongrowing1047-author-result-v1",status:"PASS_SOURCE_ONLY",check_count:checks.length,checks,source:pins.source,full_arguments:17,profile_cases:6,source_closure_count:2,complete_files:4,complete_stages:4,fixed_record_rows:6,fixed_record_cells:30,new_candidate_enumeration:0,operations:input.operations,native:null};
}
