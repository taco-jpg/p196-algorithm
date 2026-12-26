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


function f13NamedDefinition(source,name){
 const masked=u0Mask(source),needle=new RegExp("^def "+name+"\\b","gm"),hits=[...masked.matchAll(needle)];
 if(hits.length!==1)throw Error("Expected one selected definition: "+name);
 const start=hits[0].index,tail=masked.slice(start+1),next=tail.search(/\n(?:private\s+)?(?:lemma|theorem|def|example|end)\b/);
 const body=source.slice(start,next<0?source.length:start+1+next);
 const ds=u0Decls(body);
 if(ds.length!==1||ds[0].name!==name||ds[0].kind!=="def")throw Error("Selected definition boundary differs: "+name);
 return ds[0];
}


function u0Mask(s){
 let out="",depth=0,line=false,str=false,escape=false;
 for(let i=0;i<s.length;i++){
  const c=s[i],n=s[i+1];
  if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
  if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
  if(str){out+=c;if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')str=false;continue;}
  if(c==='"'){str=true;out+=c;}
  else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}
  else if(c==="-"&&n==="-"){line=true;out+="  ";i++;}
  else out+=c;
 }
 if(depth||str)throw Error("Unclosed Lean comment/string");
 return out;
}
function u0Tokens(s){
 const c=u0Mask(s),r=/[A-Za-z_][A-Za-z0-9_'.]*|[0-9]+|:=|=>|<=|>=|[^\s]/gu;
 return [...c.matchAll(r)].map(m=>({v:m[0],a:m.index,b:m.index+m[0].length}));
}
function u0Norm(s){return u0Tokens(s).map(t=>t.v).join(" ");}
function u0Pairs(ts){
 const p=new Map(),st=[],open={"(":")","[":"]","{":"}","⟨":"⟩"},close=new Set(Object.values(open));
 for(let i=0;i<ts.length;i++){const x=ts[i].v;if(open[x])st.push(i);else if(close.has(x)){const k=st.pop();if(k===undefined||open[ts[k].v]!==x)throw Error("Mismatched delimiter");p.set(k,i);}}
 if(st.length)throw Error("Unclosed delimiter");return p;
}
function u0Expr(s){
 const ts=u0Tokens(s),pairs=u0Pairs(ts);
 function parse(a,b){
  while(a<b&&ts[a].v==="("&&pairs.get(a)===b-1){a++;b--;}
  const raw=a<b?s.slice(ts[a].a,ts[b-1].b):"";
  if(a>=b)return {kind:"empty",raw};
  if(ts[a].v==="∃"||ts[a].v==="∀"){
   let comma=-1;
   for(let i=a+1;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===","){comma=i;break;}}
   if(comma<0)throw Error("Missing quantifier comma");
   return {kind:ts[a].v,raw,binder:s.slice(ts[a+1].a,ts[comma].a).trim(),body:parse(comma+1,b)};
  }
  const first={};
  for(let i=a;i<b;i++){if(pairs.has(i)){i=pairs.get(i);continue;}const v=ts[i].v;if(v==="∃"||v==="∀")break;if(["↔","→","∨","∧"].includes(v)&&first[v]===undefined)first[v]=i;}
  for(const v of ["↔","→","∨","∧"])if(first[v]!==undefined){const i=first[v];return {kind:v,raw,left:parse(a,i),right:parse(i+1,b)};}
  return {kind:"atom",raw};
 }
 return parse(0,ts.length);
}
function u0Shape(n){if(n.kind==="atom")return ["atom",u0Norm(n.raw)];if(n.kind==="empty")return ["empty"];if(["∃","∀"].includes(n.kind))return [n.kind,u0Norm(n.binder),u0Shape(n.body)];return [n.kind,u0Shape(n.left),u0Shape(n.right)];}
function u0Eq(a,b){return JSON.stringify(u0Shape(u0Expr(a)))===JSON.stringify(u0Shape(u0Expr(b)));}
function u0Flat(n,k="∧"){return n.kind===k?[n.left,...u0Flat(n.right,k)]:[n];}
function u0Decls(s){
 const clean=u0Mask(s),re=/^(?:(private)\s+)?(theorem|lemma|def|example)(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?/gm,ms=[...clean.matchAll(re)].filter(m=>m[2]==="example"||m[3]);
 return ms.map((m,j)=>{
  const begin=m.index,kind=m[2],name=kind==="example"?"example"+j:m[3];
  let end=ms[j+1]?.index??s.length;
  for(const q of [/^#print\b/gm,/^end(?:\s|$)/gm]){q.lastIndex=begin;const z=q.exec(clean);if(z&&z.index<end)end=z.index;}
  const segment=s.slice(begin,end).trimEnd(),ts=u0Tokens(segment),pairs=u0Pairs(ts);
  let colon=-1,assign=-1;
  for(let i=0;i<ts.length;i++){if(pairs.has(i)){i=pairs.get(i);continue;}if(ts[i].v===":"&&colon<0)colon=i;if(ts[i].v===":="){assign=i;break;}}
  if(colon<0||assign<0)throw Error("Missing declaration boundaries "+name);
  const prefix=segment.slice(0,ts[colon].a).trimEnd(),header=segment.slice(0,ts[assign].a).trimEnd(),result=segment.slice(ts[colon].b,ts[assign].a).trim();
  const args=[];
  for(let i=0;i<colon;i++){
   if(!["(","{"].includes(ts[i].v))continue;
   const end=pairs.get(i);if(end===undefined)throw Error("Binder unmatched");
   let c=-1;for(let k=i+1;k<end;k++){if(pairs.has(k)){k=pairs.get(k);continue;}if(ts[k].v===":"){c=k;break;}}
   if(c<0)throw Error("Binder type missing "+name);
   const names=ts.slice(i+1,c).map(t=>t.v),type=segment.slice(ts[c].b,ts[end].a).trim();
   for(const name of names)args.push({name,type});
   i=end;
  }
  return {name,kind,private:!!m[1],line:s.slice(0,begin).split("\n").length,body:segment,header,prefix,result,args,proof:segment.slice(ts[assign].a)};
 });
}
function u0Rename(s,m){return u0Tokens(s).map(t=>Object.prototype.hasOwnProperty.call(m,t.v)?m[t.v]:t.v).join(" ");}

function f13Spine(n){
 const out=[];
 function go(x){if(x.kind==="∃"){out.push({kind:"witness",raw:x.binder});go(x.body);}else if(x.kind==="∧"){out.push({kind:"fact",raw:x.left.raw});go(x.right);}else out.push({kind:"fact",raw:x.raw});}
 go(n);return out;
}
function f13Witnesses(spine){
 return spine.filter(x=>x.kind==="witness").flatMap(x=>{
  const b=x.raw.trim(),h=b.startsWith("(")||b.startsWith("{")?b:"("+b+")";
  return u0Decls("theorem witness "+h+" : True := by trivial")[0].args;
 });
}
function f13Tuple(proof,first,last){
 const re=new RegExp("exact\\s+⟨"+first+",[\\s\\S]*?"+last+"⟩\\s*$");
 const m=proof.match(re);if(!m)throw Error("Full constructor not found");
 const raw=m[0];return {raw,terms:raw.slice(raw.indexOf("⟨")+1,raw.lastIndexOf("⟩")).split(",").map(x=>x.trim())};
}

function verifyF2aadAmendmentCompatibility(I) {
  const B=P196RawDataBytes, checks=[];
  const rawId=s=>B.rawIdentity(B.utf8Encode(s,B.LIMITS.logical_record_bytes));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const rec=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob||x.computed_git_blob});
  function ck(name,ok,evidence){checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});if(!ok)throw Error("Compatibility check failed: "+name);}
  function pin(name,s,id){const a=rawId(s);ck(name+".bytes",a.bytes===id.bytes);ck(name+".git",a.computed_git_blob===id.git_blob);ck(name+".sha256",a.sha256===id.sha256);}
  ck("scope.is_bounded_compatibility_only",I.schema==="p196-source35-if-false-amendment-compatibility-input-v1"&&I.review_boundary.external_author_checker_executed===false&&I.review_boundary.external_peer_checker_executed===false&&I.review_boundary.native_calls===0&&I.review_boundary.provider_original_calls===0);
  for(const r of I.input_records)pin("input."+r.role,I.raw[r.role],r);
  const A=JSON.parse(I.raw.author),P=JSON.parse(I.raw.peer),R=JSON.parse(I.raw.receipt),S=JSON.parse(I.raw.standalone_scope),C=JSON.parse(I.raw.child_spec);
  const get=(list,path)=>{const a=list.filter(f=>f.path===path);ck("member.unique."+path,a.length===1);return a[0];};
  const om=get(A.files,"history/ORIGINAL_Source35OriginalRowIdentification.lean"),nm=get(A.files,"source/Source35OriginalRowIdentification.lean"),am=get(A.files,"audit/Source35OriginalRowIdentification.full2.lean"),cm=get(A.files,"CORRECTION.json"),fm=get(A.files,"history/ORIGINAL_STAGE04_CAPSULE.json"),lm=get(A.files,"failure/stages/04-compile/ORIGINAL.log"),rm=get(A.files,"failure/stages/04-compile/RESULT.json");
  for(const [name,f] of [["old_source",om],["new_source",nm],["full_audit",am],["literal_inverse",cm],["saved_failure_capsule",fm],["saved_failure_log",lm],["saved_failure_result",rm]])pin("selected_member."+name,f.content,f);
  ck("old_source.selected_exact_pin",om.git_blob==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&om.bytes===14415);
  ck("new_source.selected_exact_pin",nm.git_blob==="820f9161294eb2400dc804a1ec668f3666795492"&&nm.bytes===14425);
  ck("new_source.direct_readback_equal",nm.content===I.raw.replacement);
  ck("full_audit.original_pin",am.git_blob==="48665eba6add80ec3496a805e0dad4f55d816879"&&am.bytes===2038);
  ck("author.identity_correspondence",eq(A.source,rec(nm))&&eq(A.original_source,rec(om))&&eq(A.audit,rec(am)));
  ck("author.source_only_status",A.status==="SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW"&&A.checks===43&&A.failures===0&&A.files.length===21);
  ck("external_peer.recorded_95_not_reexecuted",P.checks===95&&P.groups===9&&P.author_checks===43&&P.reviewer_native_calls===0&&P.status==="PASS_SOURCE_ONLY_MINIMAL_REPAIR_UNCOMPILED");
  ck("external_peer.complete_author_literal",get(P.files,"AUTHOR.json").content===I.raw.author);
  ck("external_peer.old_source_literal",get(P.files,"OLD_PREPARATION_SOURCE.lean").content===om.content);
  ck("external_peer.full_audit_literal",get(P.files,"UNCHANGED_FULL24_AUDIT.lean").content===am.content);
  ck("external_peer.failure_capsule_literal",get(P.files,"ORIGINAL_FAILURE_CAPSULE.json").content===fm.content);
  ck("external_receipt.whole_peer_identity",eq(rec(R.complete_review),rec(I.input_records.find(x=>x.role==="peer"))));
  ck("external_receipt.selected_source_and_audit",eq(R.selected_source,rec(nm))&&eq(R.unchanged_audit,rec(am))&&eq(P.source,rec(nm))&&eq(P.unchanged_full_audit,rec(am)));
  ck("external_receipt.failed_history_and_no_activation",R.old_failure_remains_unaccepted===true&&R.activation_granted===false&&R.reviewer_native_calls===0&&R.whole_literal_readback===true&&R.all_member_identities===true);
  ck("external_receipt.reported_checks",R.reproduction.checks===95&&R.reproduction.groups===9&&R.reproduction.failures===0&&R.author_reproduction.checks===43&&R.author_reproduction.exact===true);
  const D=JSON.parse(cm.content),old=om.content,now=nm.content;
  ck("delta.exact_before_clause",D.before==="simp only [nextColumns, hc, hec, if_neg, columnSum, reflected]");
  ck("delta.exact_after_clause",D.after==="simp only [nextColumns, hc, hec, if_neg, if_false, columnSum, reflected]");
  ck("delta.unique_before",old.split(D.before).length===2&&now.split(D.before).length===1);
  ck("delta.unique_after",now.split(D.after).length===2&&old.split(D.after).length===1);
  ck("delta.forward_whole_source",old.replace(D.before,D.after)===now);
  ck("delta.reverse_whole_source",now.replace(D.after,D.before)===old);
  ck("delta.exact_ten_byte_insertion",rawId(now).bytes-rawId(old).bytes===10&&D.after.length-D.before.length===10);
  ck("delta.literal_offset_and_line",old.indexOf(D.before)===D.offset&&D.offset===6892&&old.slice(0,D.offset).split("\n").length===131&&D.line===131);
  ck("delta.all_other_bytes_and_lines_unchanged",old.slice(0,D.offset)===now.slice(0,D.offset)&&old.slice(D.offset+D.before.length)===now.slice(D.offset+D.after.length)&&old.split("\n").length===now.split("\n").length);
  ck("delta.identities_and_uncompiled_status",eq(D.old,rec(om))&&eq(D.new,rec(nm))&&eq(D.audit,rec(am))&&D.failed_source_remains_failed===true&&D.new_source_compilation_observed===false&&D.no_new_object===true);
  const od=u0Decls(old),nd=u0Decls(now),ot=od.filter(d=>d.kind==="theorem"),nt=nd.filter(d=>d.kind==="theorem");
  ck("declarations.exact_names_kinds_visibility",eq(od.map(d=>[d.kind,d.name,d.private]),nd.map(d=>[d.kind,d.name,d.private]))&&nd.length===6);
  ck("declarations.two_public_theorems",nt.length===2&&nt.every(d=>d.private===false)&&eq(nt.map(d=>d.name),["canonical_same_physical_row","same_source35_original_rows"]));
  for(const n of ["SamePhysicalRow","DonorNongrowingRows","DonorGrowingRows","DonorRows"])ck("definition.literal."+n,od.find(d=>d.name===n).body===nd.find(d=>d.name===n).body);
  for(let i=0;i<2;i++){
    ck("public.header_literal."+i,ot[i].header===nt[i].header&&nt[i].header===D.publics[i].full_header);
    ck("public.arguments."+i,eq(ot[i].args,nt[i].args)&&nt[i].args.length===[7,17][i]&&D.publics[i].arity===nt[i].args.length);
    ck("public.result_literal."+i,ot[i].result===nt[i].result);
  }
  ck("proof.second_theorem_literal",ot[1].body===nt[1].body&&ot[1].proof===nt[1].proof);
  const positive="      simp only [nextColumns, hc, hec, if_pos, columnSum, reflected]\n      rw [hOutput j hjL, hOutput (L-1-j) hRef]";
  ck("proof.positive_branch_literal",old.includes(positive)&&now.includes(positive));
  const neg="    · have hec : carry (columnSum e L) L ≠ 0 := by\n        intro heZero\n        exact hc (hTerminal.trans heZero)\n      "+D.after+"\n      rw [hExtended j, hExtended (L+1-1-j)]";
  ck("proof.negative_branch_same_terminal_and_extended",now.includes(neg));
  ck("proof.extended_equality_unrestricted_indices",now.includes("have hExtended := extended_congr_upto (columnSum d L) (columnSum e L) L hColumns")&&lm.content.includes("hExtended : ∀ (i : Nat), extended (columnSum d L) L i = extended (columnSum e L) L i"));
  const mask=u0Mask(now);
  ck("source.no_new_axiom_or_placeholder",!/\b(sorry|admit|axiom|unsafe)\b/.test(mask));
  const imports=s=>s.split("\n").filter(l=>/^import /.test(l));
  const opts=s=>s.split("\n").filter(l=>/^(open |set_option |namespace |end )/.test(l));
  ck("source.imports_literal",eq(imports(old),imports(now))&&eq(imports(now),["import P196.Agent104P620Witness.ActualPrefix","import P196.Agent104P620Witness.PalindromeBridge"]));
  ck("source.options_namespaces_opens_literal",eq(opts(old),opts(now)));
  let ai=0;const ad=u0Decls(am.content.replace(/^example\b/gm,()=>`theorem __audit${ai++}`));
  ck("audit.two_complete_examples",ai===2&&ad.length===2);
  for(let i=0;i<2;i++){
    ck("audit.literal_full_header."+i,ad[i].header===nt[i].header.replace("theorem "+nt[i].name,"theorem __audit"+i));
    ck("audit.literal_full_arguments."+i,eq(ad[i].args,nt[i].args));
    ck("audit.explicit_full_application."+i,ad[i].proof===":= by\n  exact @"+nt[i].name+" "+nt[i].args.map(a=>a.name).join(" "));
    ck("audit.print_each_endpoint."+i,am.content.split("#print axioms "+nt[i].name).length===2);
  }
  ck("caller.clock18_remains_explicit",nt[1].args.find(x=>x.name==="hT").type==="18 ≤ T"&&nt[1].args.find(x=>x.name==="hOld").type==="DonorRows T L q");
  const FR=JSON.parse(rm.content);
  ck("failure.actual_old_stage_rc1",FR.status==="FAILED_NOT_ACCEPTED"&&FR.returncode===1&&FR.module==="P196Research82.Source35OriginalRowIdentification");
  ck("failure.saved_negative_if_false_goal",lm.content.includes(":128:4: error: unsolved goals\ncase neg")&&(lm.content.match(/if False/g)||[]).length===2);
  ck("failure.placeholder_output_not_acceptance",lm.content.includes("sorryAx")&&FR.observed_axioms.length===0&&FR.same_object_replay===false&&FR.error.message==="Process return code 1");
  ck("failure.no_new_target_object",Object.keys(FR.preserved_generated_files).every(p=>!p.includes("Source35OriginalRowIdentification"))&&Object.keys(FR.preserved_generated_files).length===8);
  const module="P196Research82.Source35OriginalRowIdentification",target=S.targets.filter(x=>x.module===module),node=S.source_nodes.filter(x=>x.module===module);
  ck("fixed6.exact_scope",S.schema==="p196-original18-six-source-standalone-scope-v1"&&S.counts.new_targets===6&&S.counts.new_endpoints===8&&S.counts.new_arguments===110);
  ck("fixed6.source_partition",S.source_nodes.length===25&&S.counts.source_edges===37&&S.accepted_dependencies.length===15&&S.infrastructure.length===4&&S.targets.length===6);
  ck("fixed6.target_and_node_unique",target.length===1&&node.length===1);
  ck("fixed6.old_target_source_identity",eq(rec(target[0]),rec(om))&&eq(rec(node[0]),rec(om)));
  ck("fixed6.audit_exact_identity",eq(rec(target[0].audit),rec(am)));
  for(let i=0;i<2;i++){
    const h=target[0].full_statements[i];
    ck("fixed6.header."+i,h.full_header===nt[i].header&&eq(h.arguments,nt[i].args)&&h.explicit_arguments===nt[i].args.length&&h.result===nt[i].result);
    ck("fixed6.audit_application."+i,h.audit_application===nt[i].name+" "+nt[i].args.map(a=>a.name).join(" "));
  }
  ck("fixed6.two_selected_identity_occurrences",I.raw.standalone_scope.split(om.git_blob).length===3);
  ck("fixed6.unchanged_source_and_object_paths",target[0].source_input==="sources/P196Research82/Source35OriginalRowIdentification.lean"&&node[0].input_path===target[0].source_input&&target[0].context_source==="P196Research82/Source35OriginalRowIdentification.lean"&&target[0].context_object==="P196Research82/Source35OriginalRowIdentification.olean");
  ck("fixed6.repaired_imports_match_graph",eq(target[0].imports,imports(now).map(s=>s.slice(7)))&&eq(node[0].imports,target[0].imports));
  const order=new Map(S.topological_order.map((m,i)=>[m,i]));
  ck("fixed6.complete_topological_order",order.size===25&&S.source_nodes.every(n=>order.has(n.module)&&n.imports.filter(m=>order.has(m)).every(m=>order.get(m)<order.get(n.module))));
  ck("fixed6.all_eight_full_callers_retained",S.targets.reduce((n,t)=>n+t.full_statements.length,0)===8&&S.targets.reduce((n,t)=>n+t.full_statements.reduce((a,h)=>a+h.explicit_arguments,0),0)===110);
  ck("fixed6.four_infrastructure_not_new_math",S.infrastructure.every(x=>x.new_mathematical_endpoint_credit===0)&&S.counts.fallback_infrastructure_compiles===4&&S.counts.fallback_infrastructure_replays===0);
  ck("fixed6.no_existing_row_object_claim",!S.accepted_dependencies.some(x=>x.module===module)&&S.current.acceptance===null&&S.current.run_id===null&&S.current.source_commit===null);
  ck("fixed6.no_ledger_or_trace_synthesis",S.ledger_written===false&&S.trace_synthesized===false&&S.canonical_verifier_invoked===false);
  const ctrl=I.raw.standalone_controller;
  ck("fixed6.controller_requires_scope_identity",ctrl.includes('SCOPE_GIT = "e167ee7ee31a54fedd25ba7c03b58eb6ca40ed3f"')&&ctrl.includes('SCOPE_SHA256 = "72fd3eaab6da42082c63422c19d8267b60b2c1092bdb223719de221c81e08ae4"'));
  ck("fixed6.controller_installs_pinned_sources",ctrl.includes('for node in self.scope["source_nodes"]:')&&ctrl.includes('body = read_pinned(self.inputs, node["input_path"], source_pin(node),'));
  const staticRow=C.static_inputs.filter(x=>x.input_path===target[0].source_input);
  ck("child.current_source_record_unique",staticRow.length===1&&eq(rec(staticRow[0].record),rec(om)));
  ck("child.historical_blocker_exact",C.source_activation_blockers.length===1&&C.source_activation_blockers[0].source_git_blob===om.git_blob&&C.source_activation_blockers[0].original_capsule===fm.git_blob&&C.source_activation_blockers[0].forbid_intake_and_native_until_exact_repaired_source_scope_is_bound===true);
  ck("child.current_scope_and_controller_pins",C.standalone.scope.computed_git_blob===I.input_records.find(x=>x.role==="standalone_scope").git_blob&&C.standalone.controller.computed_git_blob===I.input_records.find(x=>x.role==="standalone_controller").git_blob);
  ck("child.same_six_eight_110",C.standalone.new_modules===6&&C.standalone.new_endpoints===8&&C.standalone.new_arguments===110&&C.standalone.selected_accepted_dependencies===15);
  ck("child.infrastructure_mode_explicit",C.standalone.selected_child_supplier_mode==="REGENERATE_FOUR_EXACT_ESTABLISHED_SOURCES"&&C.standalone.infrastructure_modules===4&&C.standalone.infrastructure_new_mathematical_credit===0);
  ck("child.foreign_object_context_not_authorized",C.supplier_history.source_dependencies_match===true&&C.supplier_history.dependency_object_identities_differ===true&&C.supplier_history.cross_object_substitution_authorized===false);
  ck("amendment.only_source_and_dependent_pins_planned",I.amendment_plan.selected_source_git_blob===nm.git_blob&&I.amendment_plan.original_source_git_blob===om.git_blob&&I.amendment_plan.audit_git_blob===am.git_blob&&I.amendment_plan.runtime_mutated===false&&I.amendment_plan.base===null&&I.amendment_plan.activation===null&&I.amendment_plan.native_acceptance===null);
  ck("amendment.all_other_targets_and_infrastructure_fixed",eq(I.amendment_plan.unchanged_target_sources,S.targets.filter(x=>x.module!==module).map(x=>({module:x.module,git_blob:x.git_blob})))&&eq(I.amendment_plan.unchanged_infrastructure_sources,S.infrastructure.map(x=>({module:x.module,git_blob:x.source.git_blob}))));
  return {schema:"p196-source35-if-false-amendment-compatibility-checks-v1",status:"PASS_BOUNDED_SOURCE_AMENDMENT_COMPATIBILITY_NATIVE_PENDING",checks:checks.length,failures:0,selected_source:rec(nm),unchanged_audit:rec(am),fixed_scope:{new_modules:6,new_endpoints:8,new_arguments:110,infrastructure_modules:4,infrastructure_new_math_credit:0},external_peer:{reported_checks:95,reported_groups:9,reexecuted:false},external_author:{reported_checks:43,reexecuted:false},native_execution:false,original_provider_acquisition:false,controller_executed:false,activation_granted:false,records:checks};
}
