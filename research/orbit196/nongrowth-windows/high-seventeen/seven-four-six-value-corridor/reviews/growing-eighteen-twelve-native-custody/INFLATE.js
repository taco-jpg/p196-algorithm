function gunzipExact(input,expected){
 const a=Uint8Array.from(input),u32=p=>(a[p]|a[p+1]<<8|a[p+2]<<16|a[p+3]<<24)>>>0;
 const need=(b,m)=>{if(!b)throw Error("gzip "+m);};
 need(a.length>=18&&a[0]===31&&a[1]===139&&a[2]===8,"header");const flags=a[3];need((flags&224)===0,"flags");let p=10;
 if(flags&4){const n=a[p]|a[p+1]<<8;p+=2+n;}
 for(const flag of [8,16])if(flags&flag){while(p<a.length&&a[p++]!==0){}}
 if(flags&2)p+=2;
 need(p<a.length-8,"header size");
 let bp=p*8,limit=(a.length-8)*8;
 const bits=n=>{need(bp+n<=limit,"truncated bits");let v=0;for(let k=0;k<n;k++,bp++)v|=((a[bp>>3]>>(bp&7))&1)<<k;return v;};
 function tree(lens){
  const cnt=new Array(16).fill(0),next=new Array(16).fill(0),maps=Array.from({length:16},()=>new Map());let max=0;
  for(const n of lens){need(n>=0&&n<=15,"code length");if(n){cnt[n]++;max=Math.max(max,n);}}
  let code=0;for(let n=1;n<=15;n++){code=(code+cnt[n-1])*2;next[n]=code;need(code+cnt[n]<=2**n,"oversubscribed Huffman");}
  for(let i=0;i<lens.length;i++){const n=lens[i];if(!n)continue;const q=next[n]++;let rev=0;for(let j=0;j<n;j++)rev=(rev<<1)|((q>>j)&1);maps[n].set(rev,i);}
  return{maps,max};
 }
 function sym(t){let c=0;for(let n=1;n<=t.max;n++){c|=bits(1)<<(n-1);if(t.maps[n].has(c))return t.maps[n].get(c);}throw Error("gzip Huffman symbol");}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
 const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 const out=new Uint8Array(expected);let pos=0,final=0;
 while(!final){
  final=bits(1);const kind=bits(2);need(kind!==3,"reserved block");
  if(kind===0){bp=(bp+7)&~7;const n=bits(16),nn=bits(16);need((n^nn)===65535&&pos+n<=expected,"stored size");for(let j=0;j<n;j++)out[pos++]=bits(8);continue;}
  let lt,dt;
  if(kind===1){lt=tree(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dt=tree(new Array(32).fill(5));}
  else{
   const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4;
   const ord=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=new Array(19).fill(0);for(let j=0;j<nc;j++)cl[ord[j]]=bits(3);
   const ct=tree(cl),lens=[];while(lens.length<nl+nd){const v=sym(ct);if(v<16)lens.push(v);else{let num,val;if(v===16){need(lens.length>0,"repeat first");num=bits(2)+3;val=lens[lens.length-1];}else if(v===17){num=bits(3)+3;val=0;}else{need(v===18,"repeat symbol");num=bits(7)+11;val=0;}need(lens.length+num<=nl+nd,"repeat overflow");for(let j=0;j<num;j++)lens.push(val);}}
   need(lens[256]>0,"missing end");lt=tree(lens.slice(0,nl));dt=tree(lens.slice(nl));
  }
  while(true){const v=sym(lt);if(v<256){need(pos<expected,"output limit");out[pos++]=v;}else if(v===256)break;else{need(v>=257&&v<=285,"length symbol");const n=lb[v-257]+bits(le[v-257]),d=sym(dt);need(d<30,"distance symbol");const dist=db[d]+bits(de[d]);need(dist<=pos&&pos+n<=expected,"distance/output");for(let j=0;j<n;j++){out[pos]=out[pos-dist];pos++;}}}
 }
 need(pos===expected&&Math.ceil(bp/8)===a.length-8,"exact end");need(u32(a.length-4)===(pos>>>0),"ISIZE");
 let crc=0xffffffff;for(const v of out){crc^=v;for(let k=0;k<8;k++)crc=(crc>>>1)^((crc&1)?0xedb88320:0);}crc=(crc^0xffffffff)>>>0;need(crc===u32(a.length-8),"CRC32");
 return out;
}