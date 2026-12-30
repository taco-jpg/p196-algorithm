
function decodeBase64(s) {
  const tab=new Int16Array(128).fill(-1);
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  for(let i=0;i<64;i++)tab[alphabet.charCodeAt(i)]=i;
  const clean=s.replace(/\s/g,"");
  const out=new Uint8Array(clean.length/4*3-(clean.endsWith("==")?2:clean.endsWith("=")?1:0));
  let at=0;
  for(let i=0;i<clean.length;i+=4){
    const a=tab[clean.charCodeAt(i)],b=tab[clean.charCodeAt(i+1)];
    const c=clean[i+2]==="="?0:tab[clean.charCodeAt(i+2)],d=clean[i+3]==="="?0:tab[clean.charCodeAt(i+3)];
    if(a<0||b<0||c<0||d<0)throw Error("invalid base64");
    const n=(a<<18)|(b<<12)|(c<<6)|d;
    if(at<out.length)out[at++]=(n>>>16)&255;
    if(at<out.length)out[at++]=(n>>>8)&255;
    if(at<out.length)out[at++]=n&255;
  }
  return out;
}
function readZipEntries(buf,utf8String) {
 const u16=o=>buf[o]|(buf[o+1]<<8), u32=o=>(buf[o]|(buf[o+1]<<8)|(buf[o+2]<<16)|(buf[o+3]<<24))>>>0;
 let end=-1;
 for(let i=buf.length-22;i>=Math.max(0,buf.length-65557);i--)if(u32(i)===0x06054b50){end=i;break;}
 if(end<0||u16(end+4)!==0||u16(end+6)!==0)throw Error("unsupported ZIP");
 const count=u16(end+10),entries=[];let at=u32(end+16);
 for(let i=0;i<count;i++){
  if(u32(at)!==0x02014b50)throw Error("central signature");
  const flags=u16(at+8),method=u16(at+10),compressed=u32(at+20),size=u32(at+24),nl=u16(at+28),el=u16(at+30),cl=u16(at+32),local=u32(at+42);
  const name=utf8String(buf.subarray(at+46,at+46+nl));
  if(flags&1||u32(local)!==0x04034b50)throw Error("encrypted or invalid local entry");
  const start=local+30+u16(local+26)+u16(local+28);
  entries.push({name,method,compressed,size,start});
  at+=46+nl+el+cl;
 }
 return entries;
}
