return function(H,UTF,z,expected,names,wanted){
const selected=new Set(wanted);
const need=(x,m)=>{if(!x)throw Error(m);},eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
need(z instanceof Uint8Array&&z.length===28609924&&eq(H.identity(z),expected),"whole archive");
const u16=p=>{need(p>=0&&p+2<=z.length,"u16 bounds");return z[p]+256*z[p+1];},u32=p=>{need(p>=0&&p+4<=z.length,"u32 bounds");return(z[p]+256*z[p+1]+65536*z[p+2]+16777216*z[p+3])>>>0;};
let e=-1;for(let p=z.length-22;p>=Math.max(0,z.length-65557);p--)if(u32(p)===0x06054b50&&p+22+u16(p+20)===z.length){e=p;break;}
need(e>=0&&u16(e+4)===0&&u16(e+6)===0&&u16(e+8)===names.length&&u16(e+10)===names.length,"EOCD and exact count");
const off=u32(e+16),size=u32(e+12);need(off+size===e&&size>=46*names.length,"central bounds");
const table=new Uint32Array(256);for(let n=0;n<256;n++){let v=n;for(let k=0;k<8;k++)v=v&1?0xedb88320^(v>>>1):v>>>1;table[n]=v>>>0;}
const crc=b=>{let c=0xffffffff;for(const v of b)c=table[(c^v)&255]^(c>>>8);return(c^0xffffffff)>>>0;};
let p=off,localEnd=0,total=0;const files=[];
for(let i=0;i<names.length;i++){
need(p+46<=e&&u32(p)===0x02014b50,"central header");const flags=u16(p+8),method=u16(p+10),storedCRC=u32(p+16),compressed=u32(p+20),expanded=u32(p+24),nl=u16(p+28),xl=u16(p+30),cl=u16(p+32),local=u32(p+42),next=p+46+nl+xl+cl;
need(flags===8&&method===0&&compressed===expanded&&expanded<=28609924&&u16(p+34)===0&&next<=e,"stored regular member");
const name=UTF(z.slice(p+46,p+46+nl)),mode=u32(p+38)>>>16;need(name===names[i]&&new Set(names).size===names.length&&!name.startsWith("/")&&!name.split("/").some(s=>!s||s==="."||s==="..")&&((mode&0xf000)===0||(mode&0xf000)===0x8000),"exact names and modes");
need(local===localEnd&&local+30<=off&&u32(local)===0x04034b50&&u16(local+6)===flags&&u16(local+8)===method,"contiguous local header");
const ln=u16(local+26),lx=u16(local+28),start=local+30+ln+lx,end=start+compressed;
need(end+16<=off&&UTF(z.slice(local+30,local+30+ln))===name,"local path and data bounds");
need(u32(end)===0x08074b50&&u32(end+4)===storedCRC&&u32(end+8)===compressed&&u32(end+12)===expanded,"exact data descriptor");
const bytes=z.slice(start,end);need(crc(bytes)===storedCRC,"member CRC");total+=bytes.length;need(total<=33554432,"total expansion");files.push({path:name,identity:H.identity(bytes),crc32:storedCRC,...(name==="complete-evidence.tar.gz"?{compressed_bytes:bytes}:selected.has(name)?{complete_utf8:UTF(bytes)}:{})});localEnd=end+16;p=next;
}
need(p===e&&localEnd===off,"complete central and local coverage");
return{archive:expected,member_count:files.length,member_bytes:total,files,archive_members_executed:false};
};