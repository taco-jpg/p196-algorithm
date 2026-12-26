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

function verifyPrefixAgeIndependent(J){
 const U=P196RawDataBytes, out=[],id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>u0Mask(s).trim();
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob||r.git_blob,sha256:r.sha256});
 function ck(name,pass,detail){out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Prefix-age peer: "+name);}
 function identity(name,raw,r){ck(name,eq(id(raw),pin(r)));}
 ck("input.complete_source_only_review",J.schema==="p196-original88-prefix-age-independent-input-v1"&&J.native_calls===0&&J.original_provider_calls===0);
 for(const r of J.raw_records)identity("input.identity."+r.role,J.raw[r.role],r);
 const I=JSON.parse(J.raw.author_input),X=JSON.parse(J.raw.author_index),F=Object.fromEntries(I.files.map(f=>[f.role,f]));
 ck("input.eight_unique_artifacts",I.files.length===8&&Object.keys(F).length===8);
 for(const f of I.files)identity("artifact.identity."+f.role,f.content,f);
 const src=F.source.content,audit=F.audit.content,api=JSON.parse(F.api.content),D=JSON.parse(F.data.content),Q=JSON.parse(F.diagnostic.content),C=JSON.parse(F.closure.content),K=JSON.parse(F.contract.content);
 ck("source.selected_pin",id(src).computed_git_blob==="cda85373a961e58e93dca6d3280027665973a498"&&id(src).bytes===14506);
 ck("audit.selected_pin",id(audit).computed_git_blob==="023285c44b1076781c335e6600d796f550d26581");
 ck("scope.one_three_24",api.scope.new_modules===1&&api.scope.full_endpoints===3&&eq(api.scope.arities,[0,6,18])&&api.scope.explicit_arguments===24&&X.scope.finite_rows===97);
 ck("scope.source_only_future_unbound",X.status==="PASS_SOURCE_ONLY_UNCOMPILED"&&X.native===null&&X.base===null&&X.runtime===null&&K.boundaries.external_dependency_native_acceptance===false);
 ck("source.only_selected_import",eq([...src.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]),["P196Research82.Source35OriginalRowIdentification"]));
 const ds=u0Decls(src),by=Object.fromEntries(ds.map(d=>[d.name,d]));
 const names=["actual196_early_head_four_word_certificate","actual196_ten_four_four_twelve_prefix_time_ge97","original88_retained_head_four_forces_late_time"];
 ck("source.exact_public_theorems",eq(ds.filter(d=>d.kind==="theorem"&&!d.private).map(d=>d.name),names));
 ck("source.exact_private_helpers",eq(ds.filter(d=>d.kind==="theorem"&&d.private).map(d=>d.name),["early_word_certificate_implies_exclusion","original88_retained_target_canonical_preparation"]));
 ck("source.exact_four_definitions",eq(ds.filter(d=>d.kind==="def").map(d=>d.name),["EarlyHeadFourExclusion","EarlyHeadFourWordCertificate","earlyDigitRows","earlyDigits"]));
 ck("source.no_admitted_or_native_tactic",!/\b(?:axiom|sorry|admit|native_decide|implemented_by|extern)\b/.test(u0Mask(src)));
 ck("source.standard_options_retained",src.includes("set_option autoImplicit false\nset_option Elab.async false"));
 ck("source.closed_certificate_options_explicit",src.includes("set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\ntheorem "+names[0]));
 let ac=0;const ad=u0Decls(audit.replace(/^example\b/gm,()=>`theorem __ageAudit${ac++}`));
 ck("audit.all_three_full_examples",ad.length===3&&ac===3);
 for(let n=0;n<3;n++){
  const d=by[names[n]],e=api.endpoints[n],a=ad[n];
  ck("public.literal_api_header."+n,d.header===e.full_header&&d.result===e.result&&eq(d.args,e.arguments));
  ck("public.full_arity."+n,d.args.length===[0,6,18][n]&&e.arity===d.args.length);
  ck("audit.literal_header."+n,a.header===d.header.replace("theorem "+d.name,"theorem __ageAudit"+n));
  ck("audit.full_binders_and_result."+n,eq(a.args,d.args)&&a.result===d.result);
  ck("audit.complete_application."+n,norm(a.proof)===":= by\n  exact "+e.qualified_name+(d.args.length?" "+d.args.map(x=>x.name).join(" "):""));
  ck("audit.source_and_imported_axioms_queries."+n,src.split("#print axioms "+d.name).length===2&&audit.split("#print axioms "+e.qualified_name).length===2);
 }
 ck("closed_certificate.no_assumptions_ordinary_decide",by[names[0]].args.length===0&&by[names[0]].result==="EarlyHeadFourWordCertificate earlyDigits"&&norm(by[names[0]].proof)===":= by\n  decide");
 const cert=norm(by.EarlyHeadFourWordCertificate.proof);
 ck("finite_predicate.exact_bounded_rows",cert.includes("∀ n : Fin 97,")&&cert.includes("0 < (rows n).length"));
 ck("finite_predicate.exact_bounded_digits",cert.includes("(∀ j : Fin (rows n).length, (rows n).getD j.val 0 ≤ 9)"));
 ck("finite_predicate.nonzero_lead_and_value",cert.includes("0 < (rows n).getD ((rows n).length - 1) 0")&&cert.includes("value (fun j => (rows n).getD j 0) (rows n).length = orbit 196 n.val"));
 ck("finite_predicate.short_row_or_full_prefix_mismatch",cert.includes("(rows n).length < 4 ∨")&&cert.includes("(columnSum (fun j => (rows n).getD j 0) (rows n).length) 4 ≠")&&cert.endsWith("[10,4,4,12])"));
 const lift=by.early_word_certificate_implies_exclusion.proof;
 ck("canonical_lift.supplied_row_and_certificate_only",eq(by.early_word_certificate_implies_exclusion.args.map(a=>a.name),["rows","hCertificate"]));
 ck("canonical_lift.full_digit_canonical_constructor",lift.includes("exact ⟨hPositive, fun j hj => hBounded ⟨j, hj⟩, hLeading, hValue⟩"));
 ck("canonical_lift.existing_finite_uniqueness",lift.includes("SevenColumnKernel.PalindromeBridge.canonical_unique hd hRow")&&lift.includes("subst L"));
 ck("canonical_lift.reflected_index_is_in_same_width",lift.includes("have hRef : (rows n).length - 1 - j < (rows n).length := by omega")&&lift.includes("hDigits ((rows n).length - 1 - j) hRef"));
 ck("canonical_lift.both_width_cases",lift.includes("rcases hMismatch with hShort | hDifferent")&&lift.includes("· omega")&&lift.includes("apply hDifferent"));
 for(let j=0;j<4;j++)ck("canonical_lift.physical_column."+j,lift.includes("← hColumns "+j+" (by omega)"));
 const old=u0Decls(I.preparation_source),ob=Object.fromEntries(old.map(d=>[d.name,d]));
 identity("preparation.literal_saved_donor",I.preparation_source,{bytes:6346,computed_git_blob:"278cb26abfb5baf00d0a4c7dba432c46b482ce8b",sha256:J.preparation_sha256});
 for(const name of ["early_word_certificate_implies_exclusion","original88_retained_target_canonical_preparation"]){
  ck("helper.literal_caller_and_result."+name,eq(ob[name].args,by[name].args)&&ob[name].result===by[name].result);
  ck("helper.literal_proof_after_annotation_mask."+name,norm(ob[name].proof)===norm(by[name].proof));
  ck("helper.intentional_private_visibility."+name,!ob[name].private&&by[name].private);
 }
 const actual=by[names[2]],prep=by.original88_retained_target_canonical_preparation,oldFields=u0Flat(u0Expr(prep.result)).map(x=>x.raw),newFields=u0Flat(u0Expr(actual.result)).map(x=>x.raw);
 ck("actual.literal_all_original18_binders",eq(actual.args,prep.args)&&actual.args.length===18);
 ck("actual.no_new_age_or_first_bit_guard",!actual.args.some(a=>a.name==="hT"||a.name==="huZero"||a.type==="u17c = 0"||a.type==="110 ≤ t")&&actual.args.find(a=>a.name==="hwOne").type==="w17c = 1");
 ck("actual.same_eight_preparation_fields",oldFields.length===8&&newFields.length===10&&eq(newFields.slice(0,8),oldFields));
 ck("actual.only_two_new_age_facts",eq(newFields.slice(8),["97 ≤ (t-14)+1","110 ≤ t"]));
 const terms=f13Tuple(actual.proof,"hRowsRetained","hTimeTransport hLate").terms;
 ck("actual.complete_same_constructor",eq(terms,["hRowsRetained","heRetained","hPrefixRetained","hwRetained","hx","hRoom","hFour","hTimeTransport","hLate","hTimeTransport hLate"]));
 ck("actual.same_canonical_p14_to_x13",prep.proof.includes("canonical_next_no_overflow\n    (orbit 196 (t-14)) p14c ((K-1)-1) hp hpNG")&&prep.proof.includes("have hx : Canonical (orbit 196 ((t-14)+1)) x13 ((K-1)-1)"));
 ck("actual.output_digits_lead_and_value_joins",prep.proof.includes("rw [← hpDigits j hj]")&&prep.proof.includes("rw [← hpDigits (((K-1)-1)-1) (by omega)]")&&prep.proof.includes("((K-1)-1) hpDigits).symm"));
 ck("actual.no_changed_or_truncated_physical_time",prep.proof.includes("_ = orbit 196 ((t-14)+1) := rfl")&&actual.proof.includes("((t-14)+1) x13 ((K-1)-1) hx hRoom hFour"));
 ck("actual.width_four_from_original_K",prep.args.find(a=>a.name==="hK").type==="28 ≤ K"&&prep.proof.includes("have hRoom : 4 ≤ (K-1)-1 := by omega"));
 ck("actual.six_to_four_complete_head",prep.proof.includes("rw [h0, h1, h2, h3]")&&prep.proof.includes("[10,4,4,12,2+9*e13,8+9*f13] at hSix"));
 ck("actual.age_transport_handles_Nat_truncation",prep.result.includes("(97 ≤ (t-14)+1 → 110 ≤ t)")&&prep.proof.includes("by intro hClock; omega")&&actual.proof.includes("hTimeTransport hLate"));
 const age=by[names[1]];
 ck("age.general_canonical_caller",eq(age.args.map(a=>a.name),["n","d","L","hd","hL","hPrefix"])&&age.result==="97 ≤ n");
 ck("age.only_early_complement_split",age.proof.includes("by_cases hEarly : n < 97")&&age.proof.includes("⟨n, hEarly⟩ d L hd hL")&&age.proof.includes("exact False.elim (hExcluded hPrefix)")&&age.proof.trim().endsWith("· omega"));
 const leanTable=src.match(/def earlyDigitRows : List \(List Nat\) :=\s*([\s\S]*?)\n\ndef earlyDigits/);
 ck("table.unique_complete_literal",!!leanTable&&src.split("def earlyDigitRows :").length===2);
 const rows=JSON.parse(leanTable[1].replace(/--[^\n]*/g,"").trim());
 ck("table.only_exact_97_rows",rows.length===97&&D.rows.length===97&&Q.full_values.length===97&&eq(D.range,[0,96])&&D.step_count===96&&eq(Q.range,[0,96]));
 ck("table.seed_196_and_full_digit_selection",eq(rows[0],[6,9,1])&&src.includes("def earlyDigits (n : Fin 97) : List Nat := earlyDigitRows.getD n.val []"));
 let sumDigits=0;
 for(let k=0;k<97;k++){
  const ds=rows[k],d=D.rows[k],q=Q.full_values[k];
  ck("row.full_canonical_digits."+k,ds.length>0&&ds.every(x=>Number.isInteger(x)&&x>=0&&x<=9)&&ds.at(-1)>0&&d.k===k&&q.k===k&&d.width===ds.length&&q.width===ds.length&&eq(ds,d.digits));
  let val=0n;for(let j=ds.length-1;j>=0;j--)val=10n*val+BigInt(ds[j]);
  const prefix=Array.from({length:Math.min(6,ds.length)},(_,j)=>ds[j]+ds[ds.length-1-j]);
  ck("row.full_value_and_profile."+k,val.toString()===d.decimal&&eq(prefix,d.prefix)&&eq(prefix,q.prefix)&&(ds.length<4||!eq(prefix.slice(0,4),[10,4,4,12])));
  if(k>0){
   const prev=rows[k-1],next=[];let carry=0;
   for(let j=0;j<prev.length;j++){const t=prev[j]+prev[prev.length-1-j]+carry;next.push(t%10);carry=Math.floor(t/10);}
   if(carry)next.push(carry);
   ck("physical_successor_join."+k,eq(next,ds));
  }
  sumDigits+=ds.length;
 }
 ck("finite_scope.exact_2308_digits_no_extra_rows",sumDigits===2308&&K.finite_scope.digits===sumDigits&&eq(Q.hits,[])&&D.fixed196_conjecture_resolved===false);
 const Fdn=I.sources["P196.Foundations.LychrelDigitSums"],Pal=I.sources["P196.Agent104P620Witness.PalindromeBridge"],Row=I.sources["P196Research82.Source35OriginalRowIdentification"];
 ck("foundation.exact_Canonical_contract",Fdn.includes("def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"));
 ck("foundation.exact_no_overflow_successor_contract",Fdn.includes("theorem canonical_next_no_overflow (n : Nat) (d : Nat → Nat) (L : Nat)\n    (h : Canonical n d L) (hc : carry (columnSum d L) L = 0) :\n    Canonical (Lychrel196.step n) (output (columnSum d L)) L := by"));
 ck("foundation.exact_value_transport_contract",Fdn.includes("theorem value_congr (a b : Nat → Nat) (L : Nat)\n    (h : ∀ i, i < L → a i = b i) : value a L = value b L := by"));
 ck("foundation.actual_successor_clock",Fdn.includes("def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)"));
 ck("supplier.exact_public_finite_uniqueness",Pal.includes("theorem canonical_unique {n : Nat} {d e : Nat → Nat} {L W : Nat}\n    (hd : Canonical n d L) (he : Canonical n e W) :\n    L = W ∧ ∀ i, i < L → d i = e i := by"));
 const donor=f13NamedDefinition(Row,"DonorNongrowingRows");
 ck("supplier.complete_38_donor_fields",u0Flat(u0Expr(donor.proof.slice(donor.proof.indexOf(":=")+2).trim())).length===38);
 ck("closure.exact_six_source_nodes",C.module_count===6&&C.rows.length===6&&Object.keys(I.sources).length===6&&C.project_edge_count===6);
 let edges=0;const order=new Map(C.topological_modules.map((n,i)=>[n,i]));
 for(const n of C.rows){
  identity("closure.source_identity."+n.module,I.sources[n.module],n);
  const imports=[...I.sources[n.module].matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  ck("closure.literal_imports."+n.module,eq(imports,n.imports));
  for(const p of imports.filter(p=>p.startsWith("P196"))){edges++;ck("closure.topological_edge."+n.module+"->"+p,order.has(p)&&order.get(p)<order.get(n.module));}
 }
 ck("closure.exact_six_edges",edges===6&&order.size===6);
 ck("closure.exact_repaired_dependency",id(Row).computed_git_blob==="820f9161294eb2400dc804a1ec668f3666795492"&&C.selection.historical==="f2aad2f5d25ad127ae23d4f9fe4b6f4af24596d4"&&C.selection.selected_status.includes("NO_NATIVE_ACCEPTANCE_CLAIM"));
 ck("closure.preparation_not_new_import",C.preparation_is_imported===false&&C.fixed_six_module_gate_unchanged===true);
 let stages=0;ck("inverse.eight_complete_pairs",I.inverse.pairs.length===8);
 for(const p of I.inverse.pairs){
  let f=p.before;
  for(const s of p.stages){stages++;ck("inverse.stage_before."+p.role+"."+stages,f.slice(s.position,s.position+s.before.length)===s.before);f=f.slice(0,s.position)+s.after+f.slice(s.position+s.before.length);}
  ck("inverse.whole_forward."+p.role,f===p.after&&f===F[p.role].content);
  let r=p.after;for(const s of [...p.stages].reverse()){ck("inverse.stage_after."+p.role+"."+s.position,r.slice(s.position,s.position+s.after.length)===s.after);r=r.slice(0,s.position)+s.before+r.slice(s.position+s.after.length);}
  ck("inverse.whole_reverse."+p.role,r===p.before&&p.before==="");
 }
 ck("inverse.exact_nine_stages",stages===9);
 const sp=I.inverse.pairs.find(p=>p.role==="source"),initial=sp.stages[0].after,annotation=sp.stages[1];
 ck("annotation.original3954_exact",id(initial).computed_git_blob==="3954c01ea7227dd5f3ab71a5c735ca3ffe6893c7");
 ck("annotation.only_142_bytes_removed",annotation.after===""&&id(initial).bytes-id(src).bytes===142&&initial.replace(annotation.before,"")===src&&initial.split(annotation.before).length===2);
 ck("annotation.all_code_table_and_proofs_literal",u0Mask(initial).replace(/\s+/g," ").trim()===u0Mask(src).replace(/\s+/g," ").trim()&&!src.includes("Unproved final target"));
 identity("grammar.primary_Lean419_source",J.raw.lean_parser_command,J.raw_records.find(x=>x.role==="lean_parser_command"));
 ck("grammar.single_optional_doc_comment",J.raw.lean_parser_command.includes("def declModifiers (inline : Bool) := leading_parser\n  optional docComment >>"));
 ck("annotation.no_compiler_failure_invented",J.doc_comment_finding.actual_compiler_diagnostic===false&&J.doc_comment_finding.source_mutated_by_reviewer===false);
 ck("authority.no_native_or_fixed_six_mutation",X.fixed_six_module_route_unchanged===true&&K.preservation.frozen_standalone6_8_110_unchanged===true&&K.boundaries.base===null&&K.boundaries.runtime===null);
 const author=Function(J.raw.author_verifier+";return verifyOriginal88PrefixAge;")()(I),authorText=JSON.stringify(author,null,2)+"\n";
 ck("author.exact206_reproduced_once",author.count===206&&author.failed===0&&authorText===J.raw.author_checks);
 return {schema:"p196-original88-prefix-age-independent-checks-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks:out.length,failures:0,scope:{new_modules:1,endpoints:3,arities:[0,6,18],arguments:24,source_nodes:6,project_edges:6,finite_rows:97,finite_successor_edges:96,digits:2308,inverse_pairs:8,inverse_stages:9},source:"cda85373a961e58e93dca6d3280027665973a498",audit:"023285c44b1076781c335e6600d796f550d26581",author_reproduction:{checks:206,executions:1,exact:true},native_calls:0,provider_original_calls:0,records:out};
}
