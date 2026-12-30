
function decodeGzipBase64(text,cap){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",s=text.replace(/\s/g,""),a=[];
 if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("Invalid base64");
 for(let i=0;i<s.length;i+=4){const v=[0,1,2,3].map(k=>s[i+k]==="="?0:alphabet.indexOf(s[i+k])),n=(v[0]<<18)|(v[1]<<12)|(v[2]<<6)|v[3];a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);}
 if(a.length<18||a[0]!==31||a[1]!==139||a[2]!==8||(a[3]&224))throw Error("Invalid gzip header");
 let p=10;const flags=a[3],limit=a.length-8;
 if(flags&4){const n=a[p]|(a[p+1]<<8);p+=2+n;}for(const f of[8,16])if(flags&f){while(p<limit&&a[p++]!==0){}}if(flags&2)p+=2;
 if(p>=limit)throw Error("Invalid payload offset");let bit=p*8;
 function bits(n){if(bit+n>limit*8)throw Error("Truncated deflate");let v=0;for(let j=0;j<n;j++,bit++)v|=((a[bit>>>3]>>>(bit&7))&1)<<j;return v;}
 function tree(ls){const count=Array(16).fill(0),next=Array(16).fill(0),map=new Map();let max=0,code=0;
  for(const l of ls){if(l<0||l>15)throw Error("Invalid length");if(l){count[l]++;max=Math.max(max,l);}}
  for(let b=1;b<=15;b++){code=(code+count[b-1])<<1;next[b]=code;if(code+count[b]>(1<<b))throw Error("Oversubscribed tree");}
  ls.forEach((l,i)=>{if(!l)return;let c=next[l]++,v=0;for(let j=0;j<l;j++){v=(v<<1)|(c&1);c>>>=1;}map.set(l+":"+v,i);});return{map,max};}
 function sym(t){let c=0;for(let l=1;l<=t.max;l++){c|=bits(1)<<(l-1);const v=t.map.get(l+":"+c);if(v!==undefined)return v;}throw Error("Invalid code");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const out=[];let final=0;function emit(x){if(out.length>=cap)throw Error("Output cap");out.push(x);}
 while(!final){final=bits(1);const type=bits(2);if(type===3)throw Error("Reserved block");
  if(type===0){bit=(bit+7)&~7;const n=bits(16),nn=bits(16);if((n^65535)!==nn)throw Error("Stored length mismatch");for(let i=0;i<n;i++)emit(bits(8));continue;}
  let lt,dt;if(type===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(Array(32).fill(5));}
  else{const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);
   for(let i=0;i<nc;i++)cl[order[i]]=bits(3);const ct=tree(cl),ls=[];
   while(ls.length<nl+nd){const v=sym(ct);if(v<16)ls.push(v);else{let n,val=0;if(v===16){if(!ls.length)throw Error("Missing repeat prior");n=3+bits(2);val=ls[ls.length-1];}else if(v===17)n=3+bits(3);else if(v===18)n=11+bits(7);else throw Error("Invalid code length");while(n--)ls.push(val);}if(ls.length>nl+nd)throw Error("Excess lengths");}
   if(ls[256]===0)throw Error("Missing end");lt=tree(ls.slice(0,nl));dt=tree(ls.slice(nl));}
  for(;;){const v=sym(lt);if(v<256){emit(v);continue;}if(v===256)break;if(v>285)throw Error("Reserved length");const k=v-257,n=lb[k]+bits(le[k]),dcode=sym(dt);if(dcode>29)throw Error("Reserved distance");const d=db[dcode]+bits(de[dcode]);if(d>out.length)throw Error("Distance before output");for(let i=0;i<n;i++)emit(out[out.length-d]);}
 }
 if(Math.ceil(bit/8)!==limit)throw Error("Unexpected payload tail");const u32=i=>(a[i]|(a[i+1]<<8)|(a[i+2]<<16)|(a[i+3]<<24))>>>0;
 let crc=0xffffffff;for(const x of out){crc^=x;for(let i=0;i<8;i++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;
 if(crc!==u32(limit)||out.length!==u32(limit+4))throw Error("CRC or ISIZE mismatch");
 return{bytes:out,compressed:a,compressed_bytes:a.length,decoded_bytes:out.length,crc32:crc.toString(16).padStart(8,"0")};
}
return decodeGzipBase64;