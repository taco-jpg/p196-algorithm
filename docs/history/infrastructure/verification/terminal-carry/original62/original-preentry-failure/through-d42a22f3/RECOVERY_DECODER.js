
function b64decode(s){
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 if(s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("Invalid base64");
 const out=[];let acc=0,bits=0;for(const ch of s){if(ch==="=")break;acc=(acc<<6)|abc.indexOf(ch);bits+=6;if(bits>=8){bits-=8;out.push((acc>>>bits)&255);}}return Uint8Array.from(out);
}
function unzlib(input,expected){
 if(input.length<6||(input[0]&15)!==8||((input[0]<<8)|input[1])%31!==0||(input[1]&32))throw Error("Invalid zlib header");
 let pos=16;const end=(input.length-4)*8,out=new Uint8Array(expected);let n=0;
 function bits(k){if(pos+k>end)throw Error("Truncated deflate");let v=0;for(let j=0;j<k;j++,pos++)v|=((input[pos>>3]>>(pos&7))&1)<<j;return v;}
 function tree(lens){const counts=Array(16).fill(0),next=Array(16).fill(0),maps=Array.from({length:16},()=>new Map());let max=0;for(const l of lens){if(l>15)throw Error("Bad Huffman length");if(l){counts[l]++;max=Math.max(max,l);}}
 let c=0;for(let b=1;b<16;b++){c=(c+counts[b-1])<<1;next[b]=c;if(c+counts[b]>(1<<b))throw Error("Oversubscribed Huffman");}
 for(let sym=0;sym<lens.length;sym++){const l=lens[sym];if(!l)continue;let c=next[l]++,rev=0;for(let j=0;j<l;j++){rev=(rev<<1)|(c&1);c>>=1;}maps[l].set(rev,sym);}return {maps,max};}
 function dec(t){let c=0;for(let l=1;l<=t.max;l++){c|=bits(1)<<(l-1);if(t.maps[l].has(c))return t.maps[l].get(c);}throw Error("Invalid Huffman symbol");}
 function byte(v){if(n>=expected)throw Error("Decoded size overflow");out[n++]=v;}
 const lb=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
 const le=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 const db=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
 const de=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 let last=0;
 do{last=bits(1);const type=bits(2);if(type===0){pos=(pos+7)&~7;const len=bits(16),comp=bits(16);if((len^comp)!==65535)throw Error("Stored length mismatch");for(let j=0;j<len;j++)byte(bits(8));continue;}if(type===3)throw Error("Reserved deflate block");
 let lt,dt;if(type===1){const ls=Array(288).fill(8);for(let i=144;i<256;i++)ls[i]=9;for(let i=256;i<280;i++)ls[i]=7;lt=tree(ls);dt=tree(Array(32).fill(5));}
 else{const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4,order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);
 for(let i=0;i<nc;i++)cl[order[i]]=bits(3);const ct=tree(cl),ls=[];while(ls.length<nl+nd){const v=dec(ct);if(v<16)ls.push(v);else{let count,val;if(v===16){if(!ls.length)throw Error("No repeated code");count=bits(2)+3;val=ls.at(-1);}else if(v===17){count=bits(3)+3;val=0;}else if(v===18){count=bits(7)+11;val=0;}else throw Error("Invalid code repeat");if(ls.length+count>nl+nd)throw Error("Code repeat overflow");for(let i=0;i<count;i++)ls.push(val);}}if(ls[256]===0)throw Error("Missing end code");lt=tree(ls.slice(0,nl));dt=tree(ls.slice(nl));}
 while(true){const v=dec(lt);if(v<256)byte(v);else if(v===256)break;else{const idx=v-257;if(idx<0||idx>=lb.length)throw Error("Invalid length");const length=lb[idx]+bits(le[idx]),d=dec(dt);if(d>=db.length)throw Error("Invalid distance code");const distance=db[d]+bits(de[d]);if(distance>n)throw Error("Distance before output");for(let j=0;j<length;j++)byte(out[n-distance]);}}
 }while(!last);
 if(n!==expected||Math.ceil(pos/8)!==input.length-4)throw Error("Decoded size or deflate end mismatch");
 let a=1,b=0;for(const v of out){a=(a+v)%65521;b=(b+a)%65521;}const got=((b<<16)|a)>>>0,e=input.length-4,want=((input[e]<<24)|(input[e+1]<<16)|(input[e+2]<<8)|input[e+3])>>>0;if(got!==want)throw Error("Adler32 mismatch");return out;
}
function decodeUtf8(b){const chunks=[],c=[];function add(x){c.push(x);if(c.length>=4096){chunks.push(String.fromCharCode(...c));c.length=0;}}for(let i=0;i<b.length;){const x=b[i++];if(x<128){add(x);continue;}let k,n,min;if(x>=194&&x<=223){k=1;n=x&31;min=128;}else if(x>=224&&x<=239){k=2;n=x&15;min=2048;}else if(x>=240&&x<=244){k=3;n=x&7;min=65536;}else throw Error("Invalid UTF8 leading byte");for(let j=0;j<k;j++){if(i>=b.length||(b[i]&192)!==128)throw Error("Invalid UTF8 continuation");n=(n<<6)|(b[i++]&63);}if(n<min||n>1114111||(n>=55296&&n<=57343))throw Error("Invalid UTF8 scalar");if(n<65536)add(n);else{n-=65536;add(55296+(n>>10));add(56320+(n&1023));}}if(c.length)chunks.push(String.fromCharCode(...c));return chunks.join("");}
