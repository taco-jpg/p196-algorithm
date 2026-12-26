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


function deriveGeometryModularScope(input) {
  const parse = name => JSON.parse(input.records[name].content);
  const M = parse("manifest233"), M239 = parse("manifest239"), P239 = parse("spec239");
  const R = parse("canonical239"), J = parse("imported239"), C = parse("carrier237_spec");
  const L = parse("ledger233"), V = parse("modular_inventory"), MI = parse("modular_index");
  const GA = parse("geometry_api"), MA = parse("modular_api");
  const geometry = "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry";
  const foundation = "P196.Foundations.LychrelDigitSums";
  const sources = Object.fromEntries(input.accepted_sources.map(x => [x.module, x]));
  const importNames = text => Array.from(text.matchAll(/^import\s+(\S+)\s*$/gm), x => x[1]);
  const order = [], seen = new Set();
  function visit(module) {
    if (seen.has(module)) return;
    if (!sources[module]) throw Error("missing accepted source " + module);
    for (const imported of importNames(sources[module].content)) if (imported.startsWith("P196.")) visit(imported);
    seen.add(module); order.push(module);
  }
  const geometryImports = importNames(input.records.geometry_source.content);
  for (const module of geometryImports) visit(module);
  function paths(module) {
    const suffix = module.replaceAll(".", "/");
    return [".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace"]
      .map(x => "lean/.lake/build/lib/lean/" + suffix + x)
      .concat([".c", ".c.hash"].map(x => "lean/.lake/build/ir/" + suffix + x));
  }
  function recordedProducts(module) {
    return Object.fromEntries(paths(module).map(path => {
      const p = J.all441_product_fingerprints_before[path];
      if (!p) throw Error("missing recorded product " + path);
      return [path, {bytes:p.bytes,sha256:p.sha256,identity_source:input.records.imported239.git_blob,
        original237_member:C.nested233_prefix+path,binary_bytes_read_in_this_task:false}];
    }));
  }
  const accepted = order.map(module => {
    const s=sources[module];
    return {module,path:s.path,source_git_blob:s.git_blob,source_bytes:s.bytes,source_sha256:s.sha256,
      imports:importNames(s.content),status:"PREVIOUSLY_ACCEPTED_SOURCE_AND_OBJECT_AUTHORITY",
      accepted_key:M.accepted_dependencies[module],same_key_in_original239:P239.all_parent_keys[module],
      original233_ledger_membership:Object.hasOwn(L,module)?"PRESENT":"ABSENT_RECORDED_EXCEPTION",
      original233_ledger_value:Object.hasOwn(L,module)?L[module]:null,
      source_matches_original239_report:R.source_modules_sha256[module]===s.sha256,
      acceptance_authority_233:M.acceptance_authorities[module],
      acceptance_authority_239:M239.acceptance_authorities[module],
      recorded_products:recordedProducts(module),accepted_compilations_requested:0,accepted_replays_requested:0};
  });
  const retained=C.retained_product_sets.find(x=>x.module===geometry);
  const observed=C.data237_product_metadata_value.selected_modules.find(x=>x.module===geometry);
  const geo={module:geometry,source:retained.source,path:retained.source_path,imports:geometryImports,
    status:"COMPILED_PENDING_FIRST_ACCEPTANCE",accepted_key:null,
    absent_from_original239_accepted_modules:!P239.all_parent_modules.includes(geometry),
    absent_from_original233_genuine_ledger:!Object.hasOwn(L,geometry),
    original_compilation_origin:"ORIGINAL194",retention_classification:retained.classification,
    official_replay_or_mathematical_acceptance_claim:false,
    products:Object.fromEntries(Object.entries(retained.products).map(([path,p])=>[path,{...p,original237_member:C.nested233_prefix+path}])),
    current233_metadata_row:observed,metadata_member:C.data237_product_metadata,
    metadata_raw_readback_in_this_task:false,
    metadata_value_source:{git_blob:input.records.carrier237_spec.git_blob,field:"data237_product_metadata_value"},
    failed233_outcome:C.original233_native_outcome,
    inherited_geometry_api:input.records.geometry_api.git_blob,
    stale_api_import_status_note:"The historical API marks CentralOne native-pending; later accepted authority above supersedes only that status. Its source and full types remain literal."};
  const authority={schema:"p196-fiverow-geometry-authority-v1",status:"SAVED_RECEIPTS_AND_SOURCE_TRACE_ONLY",
    source_lookup_commit:"c556a4e6b998547d83bde0213ac4786c4f48f85e",
    input_records:Object.fromEntries(Object.entries(input.records).map(([name,r])=>[name,{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256}])),
    standard_imports:Array.from(new Set(order.flatMap(m=>importNames(sources[m].content)).filter(m=>!m.startsWith("P196.")))).sort(),
    toolchain:R.toolchain,compiler_version:R.compiler_version,
    accepted_project_import_count:order.length,accepted_topological_order:order,accepted_dependencies:accepted,
    compiled_pending_geometry:geo,
    saved_original237_carrier:C.original237,recorded_product_metadata_original:C.data237_product_metadata_value.original,
    original237_view:{path:C.nested233_prefix,authority:"ORIGINAL233_SAVED_MEMBER_VIEW"},
    descendant_views:[
      {parent:"original233",prefix:C.nested226_prefix,child:"original226"},
      {parent:"original226",prefix:C.nested220_prefix,child:"original220"},
      {parent:"original220",prefix:C.nested213_prefix,child:"original213"},
      {parent:"original213",prefix:C.nested194_prefix,child:"original194"}],
    historical_carrier_is_not_current_acquisition_authority:true,
    custody_qualifications:[
      "Only saved Git text and existing receipt metadata were read; no product binary or provider artifact was acquired.",
      "The complete 21278-byte DATA237 product-metadata member is pinned but was not read back here as an independent raw Git blob. The exact semantic rows are retained literally in the reviewed carrier237 spec.",
      "The original239 large acceptance and historical full-intake members remain artifact-only; this task does not claim their complete local raw-byte readback.",
      "Original239's canonical replay requested18 fresh modules, not a new replay of all63 accepted inventory modules.",
      "Foundation's previously accepted key is genuinely absent from the original233 live ledger; no synthetic insertion is permitted.",
      "Future object/trace/toolchain and historical acceptance checks must execute against the one root-authorized current carrier before any installation."],
    proof_or_runtime_execution:false,current_carrier:null,current_base:null,current_run:null,current_acceptance:null};
  const retainedModules=Object.keys(M.accepted_dependencies).sort();
  const onlyRetained=retainedModules.filter(m=>!seen.has(m));
  const newSources=V.sources.map(s=>({module:s.module,path:s.path,git_blob:s.git_blob,bytes:s.bytes,sha256:s.sha256,
    imports:s.imports,role:s.role,original_private_certificate_count:s.original_private_certificate_count,
    kernel_tactic_sites:s.kernel_tactic_sites}));
  const audits=[
    {module:geometry,git_blob:input.records.geometry_audit.git_blob,full_endpoints:GA.public_endpoints.map(e=>({qualified_name:e.qualified,explicit_arguments:e.explicit_arguments,full_header:e.full_public_type}))},
    {module:MA.root_module,git_blob:input.records.modular_audit.git_blob,full_endpoints:MA.full_types.map(e=>({qualified_name:e.qualified_name,explicit_arguments:e.explicit_argument_count,full_header:e.full_header}))}
  ];
  const scope={schema:"p196-fiverow-modular-prospective-native-scope-v1",status:"INACTIVE_DESIGN_ONLY",
    modular_source_index:input.records.modular_index.git_blob,modular_source_inventory:input.records.modular_inventory.git_blob,
    original_source:MI.original_source,source_bundle:MI.module_bundle,
    source_math_preserved:{original_declarations:MI.original_source_declarations,original_theorem_headers:MI.original_theorem_headers,
      public_full_arguments:MI.original_public_full_arguments,public_full_argument_total:MI.full_argument_total,
      proof_body_changes:MI.original_proof_body_changes,visibility_prefix_removals:MI.visibility_prefix_removals},
    restore_envelope:{baseline_manifest:input.records.manifest233.git_blob,baseline_restorer:M.restorer_source_git_blob,
      accepted_modules:retainedModules,accepted_keys:M.accepted_dependencies,
      accepted_module_count:retainedModules.length,actual_project_imports:order,actual_import_count:order.length,
      retained_not_imported_modules:onlyRetained,retained_not_imported_count:onlyRetained.length,
      old_product_count:7*retainedModules.length,old_owner_files:M.ownership_files,old_owner_file_blobs:M.ownership_file_blobs,
      old_owner_file_count:M.ownership_files.length,known_absent_accepted_ledger_keys:M.known_absent_accepted_ledger_keys,
      ledger_policy:"Preserve authenticated genuine ledger bytes before native; append only actual successful FIRST keys afterwards."},
    reuse_geometry:{module:geometry,source_git_blob:retained.source.computed_git_blob,
      complete_product_count:Object.keys(retained.products).length,accepted_before_runtime:false,accepted_key:null,
      compile_requested:false,first_replay_required:true,full_imported_audit:input.records.geometry_audit.git_blob},
    new_sources:newSources,build_topological_order:V.topological_modules,
    replay_topological_order:[geometry,...V.topological_modules],
    count_contract:{accepted_modules_restored:38,accepted_products_preserved:266,actual_accepted_imports:10,
      accepted_retained_only:28,pending_compiled_modules_reused:1,pending_products_reused:7,
      protected_products_before:273,new_module_compilations:50,new_products:350,
      first_replay_modules:51,full_imported_audit_files:2,full_endpoints:8,full_explicit_arguments:100,
      final_project_modules:89,final_products:623,accepted_module_compilations:0,accepted_module_replays:0},
    full_audits:audits,
    resources:{...M.resource_limits,internal_work_seconds:C.resources.internal_work_seconds,
      child_terminate_grace_seconds:C.resources.child_terminate_grace_seconds,stack_limit:"unchanged_default",
      compiler_parallelism:"serial -j1; LEAN_NUM_THREADS=1",native_total_wall_budget_includes:"All new prebuilds, canonical rules/build checks,51 FIRSTs and source axiom audits; no reset per module."},
    other_pending_compilations_from_carrier:"Retain their complete bytes in the original carrier; do not install or accept the other4 sets in this narrow scope.",
    required_future_intake:[
      "Bind one root-authorized, unspent current carrier and exact nested original233/194 view; do not reacquire original241 or another original in this source-only task.",
      "Authenticate complete carrier member binding and historical original194/213/220/226/233 DATA custody using immutable existing validators.",
      "Recover Geometry's exact seven original194 products and source bytes from the authenticated retained view; validate trace/source/toolchain/dependency compatibility without rebuilding Geometry.",
      "Restore the existing38 accepted module sets and genuine ledger; verify all10 actually imported accepted source/key/product identities and preserve the other28 sets unchanged.",
      "Reject any rebuild or kernel replay of an accepted input, any compilation of retained Geometry, or any modification of the273 protected products.",
      "Build only the50 listed new modular units in the listed order under the unchanged one-job resource budget.",
      "Request FIRST verification only for Geometry and the50 new module outputs; derive51 keys from actual outputs, never from placeholders.",
      "Execute both complete imported audit files, preserving all8 types and100 explicit arguments; remeasure all623 products and genuine ledger.",
      "Preserve the complete original carrier, every source, all streamed logs and partial failure outputs; no acceptance claim on incomplete compilation or replay."
    ],
    limitations:[
      "Geometry is not previously accepted in the examined receipts; a compiled product is insufficient authority.",
      "Source decomposition has575 author checks and awaits its independent source peer; there is no compiled modular module or performance result.",
      "Neither the passing Std-only full-data diagnostic nor retained data equality proves that all50 modular proofs will finish in1800 seconds.",
      "This scope does not include the other original13-target mathematical consumers or change their status.",
      "Runtime source/base/registry/carrier/acquisition/accepted-key fields remain NULL; no host, canonical destination or workflow is modified."
    ],
    runtime:{carrier:null,carrier_member_binding:null,base_commit:null,source_commit:null,registry:null,workflow:null,
      activation:null,run_id:null,job_id:null,run_attempt:null,accepted_keys:null,acceptance:null},
    task_operations:input.operations};
  return {authority,scope};
}

function verifyGeometryModularAuthority(input, documents) {
  const U=P196RawDataBytes,checks=[];
  const eq=(a,b)=>U.equalLosslessValues(a,b);
  function requireCheck(id,condition,detail) {
    if (!condition) throw Error("FAILED "+id+(detail?": "+detail:""));
    checks.push({id,status:"PASS",detail:detail||null});
  }
  function identity(text) {return U.rawIdentity(U.utf8Encode(text,U.LIMITS.logical_record_bytes));}
  const required={
    geometry_source:"ea4012b96675e27403b6cdb61553cc9f2f7bcc42",
    geometry_api:"6ec15e63151fcf497380a9d4a5a7c24081e8b98d",
    geometry_audit:"1e2b4cc3bb44a4cf4611afee33428693490ef44a",
    modular_index:"973195f2dc0a37679622f55e155427b99d8ad47c",
    modular_inventory:"d9455b74f767efe2b2ecaf54ac178f7afb044e67",
    modular_api:"f02a383d07f2f7cbe0af3ccb72c4d0d39924960a",
    modular_audit:"c9303afb6fce964a64c0949e9e28095c8b01f51d",
    canonical239:"a30724860f17b056743485e02943c2986f4a894a",
    imported239:"f39eb381bcf1eb797dac5371f6213021b762a499",
    spec239:"e3a7e73d41d84b9044ed06af91cbd91bd7c4773d",
    manifest239:"527ec830e379d11f4ceedc1659ff426e13fd88e0",
    manifest233:"2a89819529fb138b0fd3d0e31e671822741d8962",
    carrier237_spec:"49d3fab4d1ba05585001ff1406880c9d733d6cfc",
    ledger233:"4e6549d572829c80184a6505df0ac37a6a87938a",
    recovery237:"6a0ab684944b8cbfcbb177af87d9626e1398cd76"
  };
  requireCheck("exact15_saved_record_inputs",eq(Object.keys(input.records).sort(),Object.keys(required).sort()));
  for (const [name,pin] of Object.entries(required)) {
    const r=input.records[name],id=identity(r.content);
    requireCheck("raw_record_"+name,r.git_blob===pin&&id.computed_git_blob===pin&&id.bytes===r.bytes&&id.sha256===r.sha256);
  }
  const p=n=>JSON.parse(input.records[n].content);
  const M=p("manifest233"),M239=p("manifest239"),P=p("spec239"),R=p("canonical239"),C=p("carrier237_spec");
  const L=p("ledger233"),GA=p("geometry_api"),MA=p("modular_api"),MI=p("modular_index"),V=p("modular_inventory"),D=p("recovery237");
  const J=U.parseLosslessJSON(input.records.imported239.content).value;
  const geometry="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry";
  const foundation="P196.Foundations.LychrelDigitSums";
  const central="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryCentralOne";
  const imports=text=>Array.from(text.matchAll(/^import\s+(\S+)\s*$/gm),x=>x[1]);
  const sources=Object.fromEntries(input.accepted_sources.map(x=>[x.module,x]));
  const expectedSources={
    [foundation]:"8a865176625283648a8a20dd2411ed77670eb0a2",
    [central]:"5eb75bbe2670f295cb76794dee91ab509b3e4e88",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformAncestryEleven":"754e448f22b261eb984f7fae7e93ad15d84a8da3",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates":"ef336c593b8838b6b6f2c1cd1254eaa4f1c3961c",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingCentralOne":"8b8f7aab65188f2d2f9f4bc5cba802f94c1ce1a7",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenUniformFourAncestorEleven":"842e06c07f5cc7ab421318c9d1d9e0e19f90a07f",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenGrowingFourEightSevenFive":"bc77d04006e03060f8fab059d34d42fcdcacf78b",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenMinimumGapHistoryControl":"1e03ee21a779074500e8306462c797a8c8b69c81",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineSecondPredecessor":"f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729",
    "P196.Actual196NongrowthAdjacency.ZeroGapNineNineTenNineNongrowthPredecessor":"46a5c0031ed8f6c0552054487d911f1ffabfc1ae"
  };
  requireCheck("exact10_project_sources",eq(Object.keys(sources).sort(),Object.keys(expectedSources).sort()));
  for (const [module,pin] of Object.entries(expectedSources)) {
    const s=sources[module],id=identity(s.content);
    requireCheck("accepted_source_"+module,s.git_blob===pin&&id.computed_git_blob===pin&&id.bytes===s.bytes&&id.sha256===s.sha256);
    requireCheck("actual239_source_hash_"+module,R.source_modules_sha256[module]===id.sha256);
    requireCheck("same_accepted_key_"+module,typeof M.accepted_dependencies[module]==="string"&&
      M.accepted_dependencies[module]===M239.accepted_dependencies[module]&&M.accepted_dependencies[module]===P.all_parent_keys[module]&&P.all_parent_modules.includes(module));
    requireCheck("ledger_membership_"+module,module===foundation
      ? !Object.hasOwn(L,module)&&M.known_absent_accepted_ledger_keys[module]===M.accepted_dependencies[module]
      : L[module]===M.accepted_dependencies[module]);
    requireCheck("complete_import_lines_"+module,(s.content.match(/^import\s+/gm)||[]).length===imports(s.content).length);
  }
  requireCheck("geometry_exact_two_imports",eq(imports(input.records.geometry_source.content),[foundation,central]));
  requireCheck("standard_environment_Lean_Std",eq(Array.from(new Set(input.accepted_sources.flatMap(s=>imports(s.content)).filter(m=>!m.startsWith("P196.")))).sort(),["Lean","Std"]));
  requireCheck("accepted_toolchain419",R.toolchain==="leanprover/lean4:v4.19.0"&&R.compiler_version==="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)");
  requireCheck("original239_passed_report",R.status==="passed"&&R.errors.length===0);
  requireCheck("original239_only18_requested_FIRSTs",R.phases.kernel_replay.requested_replay_count===18&&
    R.phases.kernel_replay.module_count===18&&R.phases.kernel_replay.accepted_unchanged_count===0);
  requireCheck("Geometry_absent_from_accepted63",P.all_parent_modules.length===63&&!P.all_parent_modules.includes(geometry)&&!Object.hasOwn(P.all_parent_keys,geometry));
  requireCheck("Geometry_absent_from_original233_ledger",!Object.hasOwn(L,geometry)&&Object.keys(L).length===49);
  const retained=C.retained_product_sets.find(x=>x.module===geometry);
  const row=C.data237_product_metadata_value.selected_modules.find(x=>x.module===geometry);
  requireCheck("Geometry_pending_classifications",retained.classification==="ORIGINAL194_COMPLETE_SET_RETAINED_IN220"&&
    row.classification==="ORIGINAL194_COMPLETE_SET_RETAINED_THROUGH213_220_226_IN233");
  requireCheck("Geometry_no_acceptance_claim",retained.official_replay_or_mathematical_acceptance_claim===false&&
    row.official_replay_or_mathematical_acceptance_claim===false&&C.data237_product_metadata_value.mathematical_acceptance_claim===false&&C.data237_product_metadata_value.pending_keys_created===0);
  requireCheck("Geometry_source_identity_in_both_saved_metadata_rows",eq(retained.source,row.source)&&
    retained.source.computed_git_blob===required.geometry_source&&identity(input.records.geometry_source.content).sha256===retained.source.sha256);
  requireCheck("Geometry_seven_exact_recorded_products",Object.keys(retained.products).length===7&&eq(retained.products,row.products));
  requireCheck("Geometry_olean_and_trace_pins",Object.values(retained.products).some(x=>x.computed_git_blob==="a8b9eed8c184c07c3fe62553744e6f9c167fa3dc"&&x.bytes===1434016)&&
    Object.values(retained.products).some(x=>x.computed_git_blob==="eabd642b75943f52ec8b5caabf88d1ece038601b"&&x.bytes===2788));
  requireCheck("metadata_member_pin_not_reconstructed",C.data237_product_metadata.computed_git_blob==="319ae7ec27d75ee66cd1f2c8740590677d94f787"&&C.data237_product_metadata.bytes===21278);
  requireCheck("original233_never_started_canonical",C.original233_native_outcome.canonical_verifier_started===false&&
    C.original233_native_outcome.official_replays===0&&C.original233_native_outcome.full_audits===0&&C.original233_native_outcome.observed_lean_exit===134);
  requireCheck("DATA237_no_Lean_acceptance",D.status==="EXACT_EIGHT_RAW_ORIGINALS_RECOVERED_NO_LEAN_ACCEPTANCE"&&D.files.length===8);
  requireCheck("recorded237_carrier_only",C.original237.artifact.id===17906942833&&C.original237.artifact.bytes===1642941145&&
    C.original237.artifact.sha256==="19359a9baee5967aed12048ed9808a947e21310eb038a7279fc0ffbc6ec7ed32"&&C.nested233_prefix==="original/original233/");
  requireCheck("Geometry_three_full_arities",eq(GA.public_endpoints.map(e=>e.explicit_arguments),[23,22,26]));
  for (const e of GA.public_endpoints) {
    const begin=input.records.geometry_source.content.indexOf("theorem "+e.name);
    const end=input.records.geometry_source.content.indexOf(":= by",begin);
    requireCheck("literal_geometry_type_"+e.name,begin>=0&&end>begin&&input.records.geometry_source.content.slice(begin,end).trim()===e.full_public_type.trim());
    requireCheck("complete_geometry_imported_example_"+e.name,input.records.geometry_audit.content.includes(e.full_public_type.replace("theorem "+e.name,"example"))&&
      input.records.geometry_audit.content.includes("#print axioms "+e.qualified));
    requireCheck("historical_geometry_manifest_type_"+e.name,M.audit_public_types[e.qualified]===e.full_public_type);
  }
  requireCheck("geometry_audit_example_count",(input.records.geometry_audit.content.match(/^example\b/gm)||[]).length===3);
  const originalAudit=M.imported_audit_inputs.find(x=>x.module===geometry);
  requireCheck("literal_original_geometry_audit",originalAudit.git_blob===required.geometry_audit&&eq(originalAudit.explicit_arguments,[23,22,26]));
  requireCheck("historical_API_status_is_not_current_authority",GA.imports.find(x=>x.module===central).status==="SOURCE_REVIEWED_NATIVE_PENDING"&&typeof M.accepted_dependencies[central]==="string");
  requireCheck("original_five_public_contracts",MA.full_endpoint_count===5&&MA.full_argument_count===29&&eq(MA.full_types.map(x=>x.explicit_argument_count),[5,15,7,0,2]));
  requireCheck("five_imported_examples_full_applications",(input.records.modular_audit.content.match(/^example\b/gm)||[]).length===5&&
    MA.full_types.every(x=>input.records.modular_audit.content.includes(x.full_header.replace("theorem "+x.name,"example"))&&
      input.records.modular_audit.content.includes(("exact "+x.qualified_name+" "+x.explicit_arguments.join(" ")).trim())));
  requireCheck("frozen_modular50_and6959",MI.source_module_count===50&&MI.original_source_declarations===6959&&MI.original_theorem_headers===3988&&V.sources.length===50);
  requireCheck("no_new_proof_body_rewrite",MI.original_proof_body_changes===0);
  requireCheck("modular_source_roles",eq(V.sources.reduce((a,x)=>(a[x.role]=(a[x.role]||0)+1,a),{}),
    {shared_original_data_and_engine:1,independent_certificate_subtree:40,thin_certificate_aggregation:8,original_public_facade:1}));
  requireCheck("exact50_topological_sources",V.topological_modules.length===50&&new Set(V.topological_modules).size===50&&
    eq([...V.topological_modules].sort(),V.sources.map(x=>x.module).sort()));
  const available=new Set([geometry]);
  for (const module of V.topological_modules) {
    const s=V.sources.find(x=>x.module===module);
    requireCheck("modular_dependencies_"+module,s.imports.every(x=>available.has(x))&&/^[a-f0-9]{40}$/.test(s.git_blob));
    available.add(module);
  }
  requireCheck("no_modular_key_already_in_original233_ledger",V.sources.every(x=>!Object.hasOwn(L,x.module)));
  const suffixes=[".olean",".olean.hash",".ilean",".ilean.hash",".trace"];
  const allProductPaths=module=>suffixes.map(x=>"lean/.lake/build/lib/lean/"+module.replaceAll(".","/")+x)
    .concat([".c",".c.hash"].map(x=>"lean/.lake/build/ir/"+module.replaceAll(".","/")+x));
  requireCheck("existing38_266_23_envelope",Object.keys(M.accepted_dependencies).length===38&&M.expected_original_product_count===266&&M.ownership_files.length===23);
  for (const module of Object.keys(M.accepted_dependencies)) {
    const paths=allProductPaths(module);
    requireCheck("saved_seven_product_fingerprints_"+module,paths.every(path=>{
      const a=J.all441_product_fingerprints_before[path],b=J.all441_product_fingerprints_after[path];
      return a&&b&&Number.isSafeInteger(a.bytes)&&/^[a-f0-9]{64}$/.test(a.sha256)&&eq(a,b);
    }));
  }
  requireCheck("exact_old_ledger_exception",eq(M.known_absent_accepted_ledger_keys,{[foundation]:M.accepted_dependencies[foundation]}));
  const derived=deriveGeometryModularScope(input);
  requireCheck("authority_document_exact_derivation",eq(documents.authority,derived.authority));
  requireCheck("scope_document_exact_derivation",eq(documents.scope,derived.scope));
  const S=derived.scope;
  requireCheck("ten_actual_imports_twenty_eight_retained_only",S.restore_envelope.actual_import_count===10&&S.restore_envelope.retained_not_imported_count===28);
  requireCheck("count_contract_273_to623",eq(S.count_contract,{accepted_modules_restored:38,accepted_products_preserved:266,actual_accepted_imports:10,
    accepted_retained_only:28,pending_compiled_modules_reused:1,pending_products_reused:7,protected_products_before:273,
    new_module_compilations:50,new_products:350,first_replay_modules:51,full_imported_audit_files:2,
    full_endpoints:8,full_explicit_arguments:100,final_project_modules:89,final_products:623,
    accepted_module_compilations:0,accepted_module_replays:0}));
  requireCheck("51_FIRST_order",S.replay_topological_order[0]===geometry&&S.replay_topological_order.length===51);
  requireCheck("all_eight_full_arities",eq(S.full_audits.flatMap(x=>x.full_endpoints.map(e=>e.explicit_arguments)),[23,22,26,5,15,7,0,2]));
  requireCheck("same_native_and_imported_limits",S.resources.restore_wall_seconds===300&&S.resources.native_wall_seconds===1800&&
    S.resources.native_cpu_seconds===1800&&S.resources.internal_work_seconds===1790&&S.resources.virtual_memory_kib===8388608&&
    S.resources.imported_audit_wall_seconds===900&&S.resources.audit_file_wall_seconds===60&&S.resources.lean_num_threads===1&&
    S.resources.stack_limit==="unchanged_default");
  requireCheck("no_runtime_bindings",Object.values(S.runtime).every(x=>x===null)&&derived.authority.current_carrier===null&&derived.authority.current_base===null);
  requireCheck("pending_Geometry_key_NULL",derived.authority.compiled_pending_geometry.accepted_key===null&&!S.reuse_geometry.accepted_before_runtime&&S.reuse_geometry.first_replay_required);
  requireCheck("no_original_binary_or_provider_action",input.operations.binary_product_reads===0&&input.operations.provider_acquisitions===0&&input.operations.native_execution===0&&
    input.operations.accepted_proof_replays===0&&input.operations.runtime_host_changes===0&&input.operations.ref_changes===0);
  return {schema:"p196-fiverow-geometry-authority-scope-checks-v1",status:"PASS",count:checks.length,
    checks,summary:{accepted_project_imports:10,accepted_recorded_products:70,retained_accepted_modules:38,
    pending_geometry_products:7,Geometry_accepted_key:null,new_modular_compilations:50,FIRSTs:51,full_endpoints:8,explicit_arguments:100,
    protected_before:273,final_products:623,native_execution:false,provider_acquisitions:0},
    qualifications:["Saved metadata and source identities only; no actual product binary was read.",
      "The Geometry metadata row is preserved in the reviewed carrier spec; no separate raw21278-member readback is claimed.",
      "The old accepted authority is reused; original239 requested only18 new FIRSTs.",
      "No modular proof execution or1800-second completion claim."]};
}
