function nativeExportReader(log,number){
 const H=eval(load("RootRecoveryUtilitiesSource")),same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 function bytes64(s){
  if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("invalid base64");
  const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let k=0;
  for(let i=0;i<s.length;i+=4){const a=alpha.indexOf(s[i]),b=alpha.indexOf(s[i+1]),c=s[i+2]==="="?0:alpha.indexOf(s[i+2]),d=s[i+3]==="="?0:alpha.indexOf(s[i+3]);out[k++]=(a<<2)|(b>>4);if(k<out.length)out[k++]=((b&15)<<4)|(c>>2);if(k<out.length)out[k++]=((c&3)<<6)|d;}return out;
 }
 function utf8(b){let s="";for(let i=0;i<b.length;i+=8192)s+=String.fromCharCode(...b.slice(i,i+8192));return decodeURIComponent(escape(s));}
 const pin=b=>({git_blob:H.objectHash("blob",b),bytes:b.length,sha256:H.sha256(b)});
 const prefix="ROOT197_NATIVE"+number+"_",fs=new Map(),chunks=[];let meta=null,complete=null;
 for(const raw of log.split("\n")){
  const line=raw.replace(/^\uFEFF?\d{4}-\d\d-\d\dT[^ ]+ /,"");
  if(line.startsWith(prefix+"TEXT_META ")){const m=JSON.parse(line.slice((prefix+"TEXT_META ").length));if(fs.has(m.path))throw Error("duplicate text meta");fs.set(m.path,{...m,parts:[]});}
  if(line.startsWith(prefix+"TEXT_CHUNK ")){const m=line.slice((prefix+"TEXT_CHUNK ").length).match(/^(\S+) (\d+) ([A-Za-z0-9+/=]*)$/);if(!m)throw Error("text chunk syntax");const f=fs.get(m[1]);if(!f||f.parts.length!==Number(m[2]))throw Error("text chunk sequence "+m[1]);f.parts.push(m[3]);}
  if(line.startsWith(prefix+"EXPORT_METADATA ")){if(meta)throw Error("duplicate export meta");meta=JSON.parse(line.slice((prefix+"EXPORT_METADATA ").length));}
  if(line.startsWith(prefix+"EXPORT_CHUNK ")){const m=line.slice((prefix+"EXPORT_CHUNK ").length).match(/^(\d+) ([A-Za-z0-9+/=]+)$/);if(!m||Number(m[1])!==chunks.length)throw Error("archive chunk sequence");chunks.push(m[2]);}
  if(line.startsWith(prefix+"EXPORT_COMPLETE ")){if(complete)throw Error("duplicate archive completion");complete=JSON.parse(line.slice((prefix+"EXPORT_COMPLETE ").length));}
 }
 if(!meta||!complete||chunks.length!==meta.chunks||!same(complete,meta.archive))throw Error("incomplete archive");
 const archiveBase64=chunks.join(""),archive=bytes64(archiveBase64);if(!same(pin(archive),meta.archive))throw Error("whole archive hash");
 const members=new Map();for(const x of meta.members){if(members.has(x.path)||x.path.startsWith("/")||x.path.split("/").includes(".."))throw Error("unsafe/duplicate archive member");members.set(x.path,x.pin);}
 const files=[];for(const[path,f]of fs){if(f.chunks!==f.parts.length)throw Error("text missing chunks "+path);const b=bytes64(f.parts.join(""));if(!same(pin(b),f.pin)||!same(members.get(path),f.pin))throw Error("whole text/member hash "+path);files.push({path,pin:f.pin,text:utf8(b)});}
 const expected=meta.members.filter(x=>(x.path.startsWith("cases/")&&!x.path.endsWith(".olean"))||x.path==="evidence/RESULT.json");if(expected.length!==files.length||expected.some(x=>!fs.has(x.path)))throw Error("full case-text coverage");
 function u16(i){return archive[i]|archive[i+1]<<8;}function u32(i){return (archive[i]|archive[i+1]<<8|archive[i+2]<<16|archive[i+3]<<24)>>>0;}
 let eocd=-1;for(let i=archive.length-22;i>=Math.max(0,archive.length-65557);i--){if(u32(i)===0x06054b50){eocd=i;break;}}
 if(eocd<0||u16(eocd+4)||u16(eocd+6)||u16(eocd+8)!==u16(eocd+10)||eocd+22+u16(eocd+20)!==archive.length)throw Error("ZIP central directory");
 const count=u16(eocd+10),start=u32(eocd+16),size=u32(eocd+12);if(start+size!==eocd||count!==meta.members.length)throw Error("ZIP archive member count");
 let at=start;const seen=new Set();
 for(let i=0;i<count;i++){if(u32(at)!==0x02014b50)throw Error("ZIP directory signature");const len=u16(at+28),extra=u16(at+30),comment=u16(at+32),name=utf8(archive.slice(at+46,at+46+len)),n=u32(at+24),off=u32(at+42);if(seen.has(name)||!members.has(name)||members.get(name).bytes!==n||u16(at+10)!==8||u32(off)!==0x04034b50)throw Error("ZIP directory/member "+name);const ll=u16(off+26),le=u16(off+28);if(utf8(archive.slice(off+30,off+30+ll))!==name||off+30+ll+le+u32(at+20)>start)throw Error("ZIP local member "+name);seen.add(name);at+=46+len+extra+comment;}
 if(at!==eocd)throw Error("ZIP directory size");
 const resultFile=files.find(x=>x.path==="evidence/RESULT.json");if(resultFile)throw Error("Unexpected native result in pre-entry-only export");if(meta.members.some(x=>/cases\/.*\/evidence\//.test(x.path)||x.path.includes("NATIVE_ENTRY_EXCLUSIVE")))throw Error("Native entry evidence exists");
 return{files,archiveBase64,archivePin:meta.archive,archiveMetadata:meta,originalResult:null,originalResultPin:null,zipDirectoryVerified:true,status:"PREENTRY_ONLY_NO_NATIVE_RESULT"};
}
