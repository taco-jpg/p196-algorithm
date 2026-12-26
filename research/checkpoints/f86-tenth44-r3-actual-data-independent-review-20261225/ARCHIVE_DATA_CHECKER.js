
function utf8(s){const a=[];for(const c of s){const x=c.codePointAt(0);if(x<128)a.push(x);else if(x<2048)a.push(192|(x>>6),128|(x&63));else if(x<65536)a.push(224|(x>>12),128|((x>>6)&63),128|(x&63));else a.push(240|(x>>18),128|((x>>12)&63),128|((x>>6)&63),128|(x&63));}return a;}
function pad(b){const n=b.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(b);a[n]=128;const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let i=0;i<4;i++){a[a.length-8+i]=(hi>>>((3-i)*8))&255;a[a.length-4+i]=(lo>>>((3-i)*8))&255;}return a;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function sha1(b){const a=pad(b),h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let off=0;off<a.length;off+=64){const w=Array(80);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[A,B,C,D,E]=h;for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const t=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=t;}h[0]=(h[0]+A)|0;h[1]=(h[1]+B)|0;h[2]=(h[2]+C)|0;h[3]=(h[3]+D)|0;h[4]=(h[4]+E)|0;}return hex(h);}
function sha256(b){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2],h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=pad(b),R=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<a.length;off+=64){const w=Array(64);for(let i=0;i<16;i++)w[i]=((a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3]);for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2],s0=R(x,7)^R(x,18)^(x>>>3),s1=R(y,17)^R(y,19)^(y>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[A,B,C,D,E,F,G,H]=h;for(let i=0;i<64;i++){const S1=R(E,6)^R(E,11)^R(E,25),ch=(E&F)^(~E&G),t1=(H+S1+ch+K[i]+w[i])|0,S0=R(A,2)^R(A,13)^R(A,22),maj=(A&B)^(A&C)^(B&C),t2=(S0+maj)|0;H=G;G=F;F=E;E=(D+t1)|0;D=C;C=B;B=A;A=(t1+t2)|0;}const v=[A,B,C,D,E,F,G,H];for(let i=0;i<8;i++)h[i]=(h[i]+v[i])|0;}return hex(h);}
function pins(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob_sha1:sha1(utf8("blob "+b.length+"\0").concat(b))};}

function canon(v){if(Array.isArray(v))return "["+v.map(canon).join(",")+"]";if(v&&typeof v==="object")return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}";return JSON.stringify(v);}
function crc32(bytes){let c=0xffffffff;for(const b of bytes){c^=b;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return((c^0xffffffff)>>>0).toString(16).padStart(8,"0");}
function from64(s){if(s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("noncanonical base64");const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];for(let i=0;i<s.length;i+=4){const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}if(to64(a)!==s)throw Error("noncanonical base64 bits");return a;}
function to64(a){const c="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";let s="";for(let i=0;i<a.length;i+=3){const n=(a[i]<<16)|((a[i+1]??0)<<8)|(a[i+2]??0);s+=c[n>>>18]+c[(n>>>12)&63]+(i+1<a.length?c[(n>>>6)&63]:"=")+(i+2<a.length?c[n&63]:"=");}return s;}
function gitBlobBytes(a){const prefix=utf8("blob "+a.length+"\0"),all=new Uint8Array(prefix.length+a.length);all.set(prefix);all.set(a,prefix.length);return sha1(all);}
function bytePin(a){return{bytes:a.length,sha256:sha256(a),git_blob_sha1:gitBlobBytes(a),crc32:crc32(a)};}

function gitTreeHash(entries) {
 const sorted=[...entries].sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const data=[];for(const e of sorted){data.push(...utf8(e.mode.replace(/^0(?=40000$)/,"")+" "+e.path+"\0"));for(let i=0;i<40;i+=2)data.push(parseInt(e.sha.slice(i,i+2),16));}
 return sha1([...utf8("tree "+data.length+"\0"),...data]);
}
function treeFromFiles(rows) {
 const node={};for(const r of rows){let p=node;const segs=r.path.split("/");for(const s of segs.slice(0,-1))p=p[s]??(p[s]={});p[segs.at(-1)]={_blob:r};}
 const trees={};function build(n,prefix){const entries=Object.entries(n).map(([path,x])=>x._blob?{path,mode:x._blob.mode,type:"blob",sha:x._blob.git_blob_sha1,size:x._blob.bytes}:{path,mode:"040000",type:"tree",sha:build(x,prefix?prefix+"/"+path:path)});const sha=gitTreeHash(entries);trees[prefix]={sha,tree:entries};return sha;}
 return {sha:build(node,""),trees};
}
function decodeCanonicalBase64(text){
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(text.length%4!==0)throw Error("Base64 length");
 const raw=[];
 for(let i=0;i<text.length;i+=4){
  const a=alpha.indexOf(text[i]),b=alpha.indexOf(text[i+1]),c=alpha.indexOf(text[i+2]),d=alpha.indexOf(text[i+3]);
  if(a<0||b<0)throw Error("Base64 leading alphabet");
  if(text[i+2]==="="){
   if(i+4!==text.length||text[i+3]!=="="||(b&15)!==0)throw Error("Base64 one-byte padding");
   raw.push((a<<2)|(b>>>4));
  }else if(text[i+3]==="="){
   if(i+4!==text.length||c<0||(c&3)!==0)throw Error("Base64 two-byte padding");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2));
  }else{
   if(c<0||d<0)throw Error("Base64 alphabet");
   raw.push((a<<2)|(b>>>4),((b&15)<<4)|(c>>>2),((c&3)<<6)|d);
  }
 }
 return raw;
}
function verifySavedArchiveFamily(family,base64Bodies,memberRows){
 const checks=[],check=(name,ok,detail)=>{checks.push({check:name,passed:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 check("saved family full byte bound",family.full_original.bytes>0&&family.full_original.bytes<=67108864);
 const raw=new Uint8Array(family.full_original.bytes),chunkResults=[];let offset=0;
 for(let i=0;i<family.chunks.length;i++){
  const row=family.chunks[i],transport=base64Bodies[row.path];
  check("ordered raw chunk index/offset "+i,row.index===i&&row.offset===offset);
  check("complete Git base64 transport "+i,typeof transport==="string"&&transport.endsWith("\n")&&!transport.includes("\r"));
  const lines=transport.split("\n");check("Git base64 line framing "+i,lines[lines.length-1]===""&&lines.slice(0,-2).every(x=>x.length===60)&&lines[lines.length-2].length>0&&lines[lines.length-2].length<=60);
  const data=decodeCanonicalBase64(lines.join("")),p=bytePin(data);
  check("complete saved chunk byte/SHA/Git/CRC identity "+i,p.bytes===row.bytes&&p.sha256===row.sha256&&p.git_blob_sha1===row.git_blob_sha1&&p.crc32===row.crc32);
  check("chunk storage bounded "+i,data.length<=4194304&&offset+data.length<=raw.length);
  raw.set(data,offset);offset+=data.length;chunkResults.push({path:row.path,...p,transport_newlines:lines.length-1});
 }
 check("no omitted or excess archive bytes",offset===raw.length);
 const p={bytes:raw.length,sha256:sha256(raw),git_blob_sha1:gitBlobBytes(raw),crc32:crc32(raw)};
 check("whole exact raw archive identity",p.bytes===family.full_original.bytes&&p.sha256===family.full_original.sha256&&p.git_blob_sha1===family.full_original.git_blob_sha1&&p.crc32===family.full_original.crc32);
 const u16=i=>raw[i]|(raw[i+1]<<8),u32=i=>(raw[i]|(raw[i+1]<<8)|(raw[i+2]<<16)|(raw[i+3]<<24))>>>0;
 const ascii=(i,n)=>{let s="",valid=true;for(let j=0;j<n;j++){valid=valid&&raw[i+j]>0&&raw[i+j]<128;s+=String.fromCharCode(raw[i+j]);}check("ASCII ZIP filename field "+i,valid);return s;};
 let e=-1;for(let i=raw.length-22;i>=Math.max(0,raw.length-65557);i--){if(u32(i)===0x06054b50&&i+22+u16(i+20)===raw.length){e=i;break;}}
 check("unique bounded end-of-central-directory",e>=0);
 check("single disk non-ZIP64 archive",u16(e+4)===0&&u16(e+6)===0&&u16(e+8)===u16(e+10)&&u16(e+10)!==65535);
 const count=u16(e+10),cdSize=u32(e+12),cdStart=u32(e+16);
 check("exact central directory bounds",count>0&&count<=4096&&cdStart+cdSize===e);
 const expected=memberRows?Object.fromEntries(memberRows.map(r=>[r.path,r])):null,rows=[],seen=new Set();let cursor=cdStart;
 for(let i=0;i<count;i++){
  check("central directory header "+i,cursor+46<=e&&u32(cursor)===0x02014b50);
  const flags=u16(cursor+8),method=u16(cursor+10),crc=u32(cursor+16).toString(16).padStart(8,"0"),compressed=u32(cursor+20),bytes=u32(cursor+24),n=u16(cursor+28),extra=u16(cursor+30),comment=u16(cursor+32),ext=u32(cursor+38),start=u32(cursor+42);
  check("bounded central entry "+i,cursor+46+n+extra+comment<=e&&n>0&&n<4096);
  const path=ascii(cursor+46,n);
  check("safe distinct relative ZIP member "+i,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===""||x==="."||x===".."||x.toUpperCase()==="TRANSFER_PRIVATE.JSON")&&!seen.has(path));
  seen.add(path);
  check("supported unencrypted regular member "+i,(flags&1)===0&&(method===0||method===8)&&bytes<=33554432&&((ext>>>16)&0xf000)===0x8000);
  check("bounded local header "+i,start+30<=cdStart&&u32(start)===0x04034b50);
  const ln=u16(start+26),le=u16(start+28),dataStart=start+30+ln+le;
  check("local and central header agreement "+i,u16(start+6)===flags&&u16(start+8)===method&&ln===n&&ascii(start+30,ln)===path);
  check("compressed member span "+i,dataStart+compressed<=cdStart);
  if((flags&8)===0)check("local CRC and lengths "+i,u32(start+14).toString(16).padStart(8,"0")===crc&&u32(start+18)===compressed&&u32(start+22)===bytes);
  const row={path,bytes,compressed_bytes:compressed,compression_method:method,crc32:crc,zip_unix_mode:(ext>>>16)&0xfff,zip_type_bits:(ext>>>16)&0xf000,local_header_offset:start,compressed_offset:dataStart};
  if(expected){const want=expected[path];check("actual raw central fields match authenticated collector member "+i,!!want&&["bytes","compressed_bytes","compression_method","crc32","zip_unix_mode","zip_type_bits"].every(k=>want[k]===row[k]));}
  rows.push(row);cursor+=46+n+extra+comment;
 }
 check("no extra central bytes",cursor===e);
 if(expected)check("complete collector member inventory equals raw central directory",Object.keys(expected).length===count);
 const spans=rows.slice().sort((a,b)=>a.local_header_offset-b.local_header_offset);
 for(let i=1;i<spans.length;i++)check("nonoverlapping raw member spans "+i,spans[i-1].compressed_offset+spans[i-1].compressed_bytes<=spans[i].local_header_offset);
 check("total expanded bound from original headers",rows.reduce((n,r)=>n+r.bytes,0)<=268435456);
 return{status:"PASS_SAVED_RAW_ARCHIVE_HASH_AND_CENTRAL_DIRECTORY",full_original:p,chunks:chunkResults,member_count:rows.length,expanded_bytes:rows.reduce((n,r)=>n+r.bytes,0),central_directory:{offset:cdStart,bytes:cdSize,end_offset:e},members:rows,checks,check_count:checks.length,limitations:{new_inflation_performed:false,new_member_content_CRCs_recomputed:false,member_content_checks_rely_on_reviewed_collector_execution:true,original_endpoint_calls:0,local_processes:0}};
}

