function inflateBoundedZlib(input,maxOutput){
if(!(input instanceof Uint8Array)||input.length<6||!Number.isInteger(maxOutput)||maxOutput<0||maxOutput>20*1024*1024)throw Error("Zlib input bound");
const cmf=input[0],flg=input[1];if((cmf&15)!==8||(cmf>>4)>7||((cmf<<8)|flg)%31!==0||(flg&32))throw Error("Zlib header");
const end=input.length-4,output=new Uint8Array(maxOutput);let bit=16,used=0,blocks=0;
function bits(n){if(bit+n>end*8)throw Error("Deflate truncated");let v=0;for(let j=0;j<n;j++,bit++)v|=((input[bit>>3]>>(bit&7))&1)<<j;return v}
function tree(lengths){
const count=Array(16).fill(0),next=Array(16).fill(0),table=new Map();let max=0,total=0;
for(const n of lengths){if(!Number.isInteger(n)||n<0||n>15)throw Error("Huffman length");if(n){count[n]++;max=Math.max(max,n);total++}}
if(total===0)return{max:0,table};
let left=1;for(let n=1;n<=15;n++){left=left*2-count[n];if(left<0)throw Error("Oversubscribed Huffman")}
let code=0;for(let n=1;n<=15;n++){code=(code+count[n-1])*2;next[n]=code}
lengths.forEach((n,symbol)=>{if(!n)return;let v=next[n]++,rev=0;for(let j=0;j<n;j++){rev=(rev<<1)|(v&1);v>>=1}table.set((n<<16)|rev,symbol)});
return{max,table};
}
function symbol(t){let c=0;for(let n=1;n<=t.max;n++){c|=bits(1)<<(n-1);const v=t.table.get((n<<16)|c);if(v!==undefined)return v}throw Error("Invalid Huffman code")}
function put(v){if(used>=maxOutput)throw Error("Inflated output exceeds bound");output[used++]=v}
const lenBase=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258];
const lenExtra=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
const distBase=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577];
const distExtra=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
let final=0;
do{
if(++blocks>65536)throw Error("Deflate block bound");
final=bits(1);const type=bits(2);
if(type===0){bit=(bit+7)&~7;const len=bits(16),inv=bits(16);if((len^65535)!==inv)throw Error("Stored block length");for(let j=0;j<len;j++)put(bits(8));continue}
if(type===3)throw Error("Reserved Deflate block");
let lit,dist;
if(type===1){lit=tree(Array.from({length:288},(_,i)=>i<=143?8:i<=255?9:i<=279?7:8));dist=tree(Array(32).fill(5))}
else{
const nl=bits(5)+257,nd=bits(5)+1,nc=bits(4)+4;if(nl>286||nd>32)throw Error("Dynamic alphabet");
const order=[16,17,18,0,8,7,9,6,10,5,11,4,12,3,13,2,14,1,15],cl=Array(19).fill(0);for(let j=0;j<nc;j++)cl[order[j]]=bits(3);
const ct=tree(cl),all=[];while(all.length<nl+nd){const s=symbol(ct);if(s<=15){all.push(s);continue}let count,v;if(s===16){if(!all.length)throw Error("No repeated code length");count=bits(2)+3;v=all.at(-1)}else if(s===17){count=bits(3)+3;v=0}else if(s===18){count=bits(7)+11;v=0}else throw Error("Invalid code length symbol");if(all.length+count>nl+nd)throw Error("Code length run exceeds alphabet");while(count--)all.push(v)}
if(all[256]===0)throw Error("Missing end of block");lit=tree(all.slice(0,nl));dist=tree(all.slice(nl));
}
while(true){const s=symbol(lit);if(s<256){put(s);continue}if(s===256)break;if(s<257||s>285)throw Error("Invalid length symbol");const i=s-257,len=lenBase[i]+bits(lenExtra[i]),ds=symbol(dist);if(ds<0||ds>=30)throw Error("Invalid distance symbol");const distance=distBase[ds]+bits(distExtra[ds]);if(distance>used||used+len>maxOutput)throw Error("Invalid back reference");for(let j=0;j<len;j++)put(output[used-distance]);}
}while(!final);
if(Math.ceil(bit/8)!==end)throw Error("Trailing deflate bytes");
let a=1,b=0;for(let j=0;j<used;j++){a=(a+output[j])%65521;b=(b+a)%65521}
const expected=(((input[end]<<24)>>>0)+(input[end+1]<<16)+(input[end+2]<<8)+input[end+3])>>>0;
if(((((b<<16)>>>0)+a)>>>0)!==expected)throw Error("Zlib Adler32 mismatch");
return output.slice(0,used);
}