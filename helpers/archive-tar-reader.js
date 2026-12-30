return function(H,Z,UTF,gzip,manifestRaw){
 const need=(v,c)=>{if(!v)throw Error(c);},same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const u32=(a,p)=>(a[p]+a[p+1]*256+a[p+2]*65536+a[p+3]*16777216)>>>0;
 need(gzip instanceof Uint8Array&&gzip.length===28576707,"GZIP_EXACT_SIZE");
 need(gzip[0]===31&&gzip[1]===139&&gzip[2]===8&&gzip[3]===0&&u32(gzip,4)===0,"GZIP_HEADER");
 const expanded=u32(gzip,gzip.length-4);need(expanded>0&&expanded<=167772160&&expanded%512===0,"TAR_EXPANSION_BOUND");
 const tar=Z.inflate(gzip.subarray(10,-8),expanded,167772160);
 need(Z.crc32(tar)===u32(gzip,gzip.length-8),"GZIP_CRC");
 const ascii=(a,p,n)=>{let s="";for(let i=p;i<p+n;i++){need(a[i]<128,"ASCII_FIELD");s+=String.fromCharCode(a[i]);}return s;};
 const zero=a=>a.every(x=>x===0),cstring=(a,p,n)=>ascii(a,p,n).replace(/\0.*$/,"");
 const oct=(a,p,n)=>{const v=ascii(a,p,n).replace(/\0.*$/,"").trim();need(/^[0-7]*$/.test(v),"TAR_OCTAL");const r=v?parseInt(v,8):0;need(Number.isSafeInteger(r),"TAR_SAFE_INTEGER");return r;};
 const names=new Set(),files=[],selected={},paxHeaders=[];let p=0,pending=null,total=0,terminated=false;
 while(p+512<=tar.length){
  const h=tar.subarray(p,p+512);if(zero(h)){need(p+1024<=tar.length&&zero(tar.subarray(p)),"TAR_END_PADDING");terminated=true;break;}
  let sum=0;for(let j=0;j<512;j++)sum+=j>=148&&j<156?32:h[j];
  need(sum===oct(h,148,8)&&ascii(h,257,6)==="ustar\0"&&ascii(h,263,2)==="00","TAR_HEADER");
  const size=oct(h,124,12),type=h[156],next=p+512+Math.ceil(size/512)*512;
  need(size<=67108864&&next<=tar.length&&zero(tar.subarray(p+512+size,next)),"TAR_DATA_BOUNDS_PADDING");
  need(oct(h,108,8)===0&&oct(h,116,8)===0&&oct(h,136,12)===0&&zero(h.subarray(157,257)),"TAR_METADATA");
  const data=tar.subarray(p+512,p+512+size);
  let path=cstring(h,0,100);const prefix=cstring(h,345,155);if(prefix)path=prefix+"/"+path;
  if(type===120){
   need(pending===null&&size<=65536,"PAX_BOUND_OR_NESTING");
   const fields={};let a=0;while(a<data.length){let sp=a;while(sp<data.length&&data[sp]!==32)sp++;need(sp<data.length,"PAX_LENGTH_DELIMITER");const ns=ascii(data,a,sp-a);need(/^[1-9][0-9]*$/.test(ns),"PAX_LENGTH");const n=Number(ns);need(n>sp-a+2&&a+n<=data.length&&data[a+n-1]===10,"PAX_RECORD_BOUNDS");const s=UTF(data.subarray(sp+1,a+n-1));const eq=s.indexOf("=");need(eq>0,"PAX_PAIR");const k=s.slice(0,eq);need(!Object.hasOwn(fields,k)&&k==="path","PAX_EXACT_KEY");fields[k]=s.slice(eq+1);a+=n;}
   pending=fields;paxHeaders.push({header_path:path,offset:p,size,fields});p=next;continue;
  }
  need(type===0||type===48,"TAR_REGULAR_ONLY");need(oct(h,100,8)===384,"TAR_FILE_MODE");
  if(pending){path=pending.path;pending=null;}
  need((path==="manifest.json"||path.startsWith("evidence/"))&&!path.startsWith("/")&&!path.split("/").some(x=>!x||x==="."||x==="..")&&!names.has(path),"TAR_MEMBER_PATH");
  names.add(path);const identity=H.identity(data);files.push({path,identity});total+=size;
  if(size<=1048576||path==="manifest.json")selected[path]={identity,complete_utf8:UTF(data)};
  p=next;
 }
 need(terminated&&pending===null&&files.length===146,"TAR_COMPLETE_MEMBER_COUNT");
 need(selected["manifest.json"]?.complete_utf8===manifestRaw,"INNER_OUTER_MANIFEST_LITERAL");
 return{expanded_bytes:expanded,member_count:files.length,member_bytes:total,files,selected,pax_headers:paxHeaders,complete:true,archive_members_executed:false};
};