function decodeBase64Bytes(textValue){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const table={}; for(let i=0;i<64;i++)table[alphabet[i]]=i;
 const s=textValue.replace(/\s+/g,"");if(s.length%4||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("Invalid base64");
 const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
 const a=new Uint8Array(s.length/4*3-pad);let k=0;
 for(let i=0;i<s.length;i+=4){const q=(table[s[i]]<<18)|(table[s[i+1]]<<12)|((table[s[i+2]]??0)<<6)|(table[s[i+3]]??0);if(k<a.length)a[k++]=(q>>>16)&255;if(k<a.length)a[k++]=(q>>>8)&255;if(k<a.length)a[k++]=q&255;}
 return a;
}

function inflateRaw(input, expectedBytes){
 let pos=0;const out=[];
 function bits(n){let v=0;for(let k=0;k<n;k++){if(pos>=input.length*8)throw Error("Deflate truncated");v|=((input[pos>>>3]>>>(pos&7))&1)<<k;pos++;}return v;}
 function huffman(lengths){
  const counts=new Array(16).fill(0),next=new Array(16).fill(0),tables=Array.from({length:16},()=>new Map());
  for(const len of lengths){if(len<0||len>15)throw Error("Code length");counts[len]++;}
  let code=0;for(let len=1;len<=15;len++){code=(code+(len===1?0:counts[len-1]))<<1;next[len]=code;if(code+counts[len]>(1<<len))throw Error("Oversubscribed Huffman");}
  lengths.forEach((len,sym)=>{if(len)tables[len].set(next[len]++,sym);});
  return function decode(){let c=0;for(let len=1;len<=15;len++){c=(c<<1)|bits(1);const q=tables[len].get(c);if(q!==undefined)return q;}throw Error("Invalid Huffman code");};
 }
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
 const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let final=0;
 do{
  final=bits(1);const type=bits(2);
  if(type===0){pos=(pos+7)&~7;const n=bits(16),inv=bits(16);if((n^inv)!==65535)throw Error("Stored block length");for(let i=0;i<n;i++)out.push(bits(8));}
  else{
   let lit,dist;
   if(type===1){lit=huffman(Array.from({length:288},(_,i)=>i<144?8:i<256?9:i<280?7:8));dist=huffman(new Array(32).fill(5));}
   else if(type===2){
    const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=new Array(19).fill(0);
    for(let i=0;i<nc;i++)cl[order[i]]=bits(3);
    const decodeLen=huffman(cl),lengths=[];
    while(lengths.length<nl+nd){const q=decodeLen();if(q<=15)lengths.push(q);else if(q===16){if(!lengths.length)throw Error("Repeat without prior");const v=lengths.at(-1),n=bits(2)+3;for(let i=0;i<n;i++)lengths.push(v);}else if(q===17){const n=bits(3)+3;for(let i=0;i<n;i++)lengths.push(0);}else if(q===18){const n=bits(7)+11;for(let i=0;i<n;i++)lengths.push(0);}else throw Error("Invalid repeat");}
    if(lengths.length!==nl+nd||lengths[256]===0)throw Error("Dynamic lengths");
    lit=huffman(lengths.slice(0,nl));dist=huffman(lengths.slice(nl));
   }else throw Error("Reserved deflate block");
   while(true){
    const q=lit();if(q<256)out.push(q);else if(q===256)break;else{if(q<257||q>285)throw Error("Length symbol");const n=lb[q-257]+bits(le[q-257]),d=dist();if(d>=30)throw Error("Distance symbol");const back=db[d]+bits(de[d]);if(back>out.length)throw Error("Distance exceeds output");for(let i=0;i<n;i++)out.push(out[out.length-back]);}
    if(out.length>expectedBytes)throw Error("Inflated size exceeds bound");
   }
  }
  if(out.length>expectedBytes)throw Error("Output limit");
 }while(!final);
 if(out.length!==expectedBytes||Math.ceil(pos/8)!==input.length)throw Error("Deflate terminal size");
 return new Uint8Array(out);
}
