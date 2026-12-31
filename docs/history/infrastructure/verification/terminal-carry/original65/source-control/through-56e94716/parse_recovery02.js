
function decode64(s){if(typeof s!=="string"||s.length%4!==0||!(/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s)))throw Error("Invalid base64");
 const table="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<s.length;i+=4){const a=table.indexOf(s[i]),b=table.indexOf(s[i+1]),c=s[i+2]==="="?0:table.indexOf(s[i+2]),d=s[i+3]==="="?0:table.indexOf(s[i+3]);const n=(a<<18)|(b<<12)|(c<<6)|d;out.push((n>>>16)&255);if(s[i+2]!=="=")out.push((n>>>8)&255);if(s[i+3]!=="=")out.push(n&255);if(s[i+2]==="="&&(b&15))throw Error("Noncanonical base64");if(s[i+3]==="="&&s[i+2]!=="="&&(c&3))throw Error("Noncanonical base64");}
 return out;}
function decodeUTF8(a){let current="",parts=[];for(let i=0;i<a.length;){const x=a[i++];let c=x,n=0,min=0;if(x>=0xC2&&x<=0xDF){c=x&31;n=1;min=128;}else if(x>=0xE0&&x<=0xEF){c=x&15;n=2;min=2048;}else if(x>=0xF0&&x<=0xF4){c=x&7;n=3;min=65536;}else if(x>=128)throw Error("Invalid UTF8 lead");if(i+n>a.length)throw Error("Truncated UTF8");for(let j=0;j<n;j++){const b=a[i++];if((b&192)!==128)throw Error("Invalid UTF8 continuation");c=(c<<6)|(b&63);}if(c<min||c>0x10FFFF||(c>=0xD800&&c<=0xDFFF))throw Error("Noncanonical UTF8");current+=String.fromCodePoint(c);if(current.length>8192){parts.push(current);current="";}}parts.push(current);return parts.join("");}
function parseRecovery02(raw,H){
 const open=new Map(),files=new Map(),records=[];let complete=null,stopped=null,chunkCount=0;
 for(const line of raw.split("\n")){const hit=line.match(/P196_RECOVERY02_(FILE_BEGIN|CHUNK|FILE_END|COMPLETE|STOPPED) (.*)$/);if(!hit)continue;const kind=hit[1],r=JSON.parse(hit[2]);
 if(kind==="FILE_BEGIN"){if(open.has(r.path)||files.has(r.path))throw Error("Duplicate file");if(r.chunks!==Math.max(1,Math.ceil(r.bytes/6144)))throw Error("Chunk count");open.set(r.path,{begin:r,chunks:[],next:0});}
 else if(kind==="CHUNK"){const f=open.get(r.path);if(!f||r.sequence!==f.next||r.chunks!==f.begin.chunks||r.offset!==6144*r.sequence||r.file_sha256!==f.begin.sha256)throw Error("Chunk sequence");const b=decode64(r.base64);if(b.length!==r.bytes||H.sha256(b)!==r.sha256||r.bytes!==Math.min(6144,f.begin.bytes-r.offset))throw Error("Chunk bytes");f.chunks.push(b);f.next++;chunkCount++;}
 else if(kind==="FILE_END"){const f=open.get(r.path);if(!f||f.next!==f.begin.chunks)throw Error("Incomplete file");for(const key of ["git_blob","bytes","sha256","chunks"])if(r[key]!==f.begin[key])throw Error("End differs");const bytes=f.chunks.flat();const p={git_blob:H.sha1(H.utf8("blob "+bytes.length+"\0").concat(bytes)),bytes:bytes.length,sha256:H.sha256(bytes)};if(!H.equal(p,{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256}))throw Error("Full file identity");const text=decodeUTF8(bytes);files.set(r.path,{path:r.path,pin:p,text});open.delete(r.path);records.push({path:r.path,...p});}
 else if(kind==="COMPLETE"){if(complete)throw Error("Duplicate completion");complete=r;}
 else stopped=r;
 }
 return{files:[...files.values()],records,chunkCount,incomplete:[...open.keys()],complete,stopped};
}
