function inspectGzipTar(encoded) {
 const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const clean=encoded.replace(/\s/g,"");
 const input=[];let acc=0,nb=0;
 for(const c of clean){if(c==="=")break;const v=chars.indexOf(c);if(v<0)throw Error("base64");acc=(acc<<6)|v;nb+=6;if(nb>=8){nb-=8;input.push((acc>>>nb)&255);}}
 const b=Uint8Array.from(input),u32=p=>(b[p]|b[p+1]<<8|b[p+2]<<16|b[p+3]<<24)>>>0;
 if(b[0]!==31||b[1]!==139||b[2]!==8)throw Error("gzip");
 let p=10;const flag=b[3];if(flag&4){const n=b[p]|b[p+1]<<8;p+=2+n;}if(flag&8){while(b[p++]);}if(flag&16){while(b[p++]);}if(flag&2)p+=2;
 const expected=u32(b.length-4);if(expected>8000000)throw Error("size");
 const out=new Uint8Array(expected);let op=0,bits=0,hold=0;
 function read(n){while(bits<n){if(p>=b.length-8)throw Error("truncated");hold|=b[p++]<<bits;bits+=8;}const v=hold&((1<<n)-1);hold>>>=n;bits-=n;return v;}
 function tree(lens){const count=Array(16).fill(0),next=Array(16).fill(0),maps=Array.from({length:16},()=>new Map());for(const n of lens)if(n)count[n]++;let c=0;for(let n=1;n<=15;n++){c=(c+count[n-1])<<1;next[n]=c;}lens.forEach((n,s)=>{if(!n)return;let c=next[n]++,rev=0;for(let k=0;k<n;k++){rev=(rev<<1)|(c&1);c>>>=1;}maps[n].set(rev,s);});return maps;}
 function symbol(t){let c=0;for(let n=1;n<=15;n++){c|=read(1)<<(n-1);if(t[n].has(c))return t[n].get(c);}throw Error("huffman");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=0;
 while(!final){final=read(1);const kind=read(2);if(kind===0){bits=0;hold=0;let n=b[p]|b[p+1]<<8,inv=b[p+2]|b[p+3]<<8;p+=4;if((n^inv)!==65535)throw Error("stored");for(let j=0;j<n;j++)out[op++]=b[p++];continue;}if(kind===3)throw Error("block");
 let lt,dt;
 if(kind===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(Array(32).fill(5));}
 else {const nl=read(5)+257,nd=read(5)+1,nc=read(4)+4,ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let j=0;j<nc;j++)cl[ord[j]]=read(3);const ct=tree(cl),ls=[];while(ls.length<nl+nd){const s=symbol(ct);if(s<16)ls.push(s);else{let n,v;if(s===16){if(!ls.length)throw Error("repeat");n=read(2)+3;v=ls[ls.length-1];}else if(s===17){n=read(3)+3;v=0;}else{n=read(7)+11;v=0;}for(let j=0;j<n;j++)ls.push(v);}}if(ls.length!==nl+nd)throw Error("lens");lt=tree(ls.slice(0,nl));dt=tree(ls.slice(nl));}
 while(true){const s=symbol(lt);if(s<256){out[op++]=s;}else if(s===256)break;else{const li=s-257;if(li>=lb.length)throw Error("length");const n=lb[li]+read(le[li]),di=symbol(dt);if(di>=db.length)throw Error("distance");const d=db[di]+read(de[di]);if(d>op)throw Error("backref");for(let j=0;j<n;j++){out[op]=out[op-d];op++;}}if(op>expected)throw Error("overflow");}
 }
 if(op!==expected)throw Error("output size");
 let crc=0xffffffff;for(const x of out){crc^=x;for(let j=0;j<8;j++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;if(crc!==u32(b.length-8))throw Error("crc");
 function ascii(x){return String.fromCharCode(...x).replace(/\0.*$/s,"");}
 function utf8(x){let s="";for(let i=0;i<x.length;i++){let c=x[i];if(c<128)s+=String.fromCharCode(c);else if(c<224)s+=String.fromCharCode((c&31)<<6|x[++i]&63);else if(c<240)s+=String.fromCharCode((c&15)<<12|(x[++i]&63)<<6|x[++i]&63);else{let q=(c&7)<<18|(x[++i]&63)<<12|(x[++i]&63)<<6|x[++i]&63;q-=65536;s+=String.fromCharCode(0xd800+(q>>10),0xdc00+(q&1023));}}return s;}
 const members=[];for(let at=0;at+512<=out.length;){if(out[at]===0)break;const h=out.slice(at,at+512),name=ascii(h.slice(0,100)),pre=ascii(h.slice(345,500)),size=parseInt(ascii(h.slice(124,136)).trim()||"0",8),type=h[156];if(!Number.isFinite(size)||size<0||at+512+size>out.length)throw Error("tar bounds");const path=pre?pre+"/"+name:name;let sum=0;for(let i=0;i<512;i++)sum+=(i>=148&&i<156)?32:h[i];if(sum!==parseInt(ascii(h.slice(148,156)).trim(),8))throw Error("tar checksum");if(type===0||type===48)members.push({path,bytes:size,content:utf8(out.slice(at+512,at+512+size))});at+=512+Math.ceil(size/512)*512;}
 return {compressed_bytes:b.length,uncompressed_bytes:out.length,crc32:crc,members};
}
