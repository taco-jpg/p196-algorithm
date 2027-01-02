function receiptFixedCodec() {
 const fail=s=>{throw Error(s);};
 const need=(p,s)=>{if(!p)fail(s);};
 const B64="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const index=new Int16Array(128).fill(-1);for(let i=0;i<64;i++)index[B64.charCodeAt(i)]=i;
 function base64Bytes(s,maxBytes) {
  need(typeof s==="string"&&s.length%4===0&&s.length<=4*Math.ceil(maxBytes/3),"base64_bound");
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,n=s.length/4*3-pad;
  need(n<=maxBytes,"base64_output_bound");const out=new Uint8Array(n);let p=0;
  for(let i=0;i<s.length;i+=4){const last=i+4===s.length,vals=[];
   for(let j=0;j<4;j++){const c=s.charCodeAt(i+j);if(c===61){need(last&&j>=2&&j>=4-pad,"base64_padding");vals.push(0);}
    else{need(c<128&&index[c]>=0&&!(last&&j>=4-pad),"base64_alphabet");vals.push(index[c]);}}
   if(last&&pad===2)need((vals[1]&15)===0,"base64_noncanonical");if(last&&pad===1)need((vals[2]&3)===0,"base64_noncanonical");
   const v=(vals[0]<<18)|(vals[1]<<12)|(vals[2]<<6)|vals[3];
   if(p<n)out[p++]=(v>>>16)&255;if(p<n)out[p++]=(v>>>8)&255;if(p<n)out[p++]=v&255;
  }return out;
 }
 function utf8Text(b) {
  const pieces=[],codes=[];let i=0;const put=c=>{if(c<=65535)codes.push(c);else{c-=65536;codes.push(55296+(c>>>10),56320+(c&1023));}if(codes.length>=8192){pieces.push(String.fromCharCode(...codes));codes.length=0;}};
  while(i<b.length){const a=b[i++];let c,n,min;
   if(a<128){put(a);continue;}if(a>=194&&a<=223){c=a&31;n=1;min=128;}else if(a>=224&&a<=239){c=a&15;n=2;min=2048;}else if(a>=240&&a<=244){c=a&7;n=3;min=65536;}else fail("utf8_lead");
   need(i+n<=b.length,"utf8_truncated");for(let j=0;j<n;j++){const x=b[i++];need((x&192)===128,"utf8_continuation");c=(c<<6)|(x&63);}
   need(c>=min&&c<=1114111&&!(c>=55296&&c<=57343),"utf8_scalar");put(c);
  }if(codes.length)pieces.push(String.fromCharCode(...codes));return pieces.join("");
 }
 const rev=(v,n)=>{let r=0;for(let i=0;i<n;i++){r=(r<<1)|(v&1);v>>>=1;}return r;};
 const fixed=Array.from({length:10},(_,n)=>new Int16Array(1<<n).fill(-1));
 for(let s=0;s<288;s++){let n,c;if(s<=143){n=8;c=48+s;}else if(s<=255){n=9;c=400+s-144;}else if(s<=279){n=7;c=s-256;}else{n=8;c=192+s-280;}fixed[n][rev(c,n)]=s;}
 const LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],
 LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0],
 DB=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],
 DE=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 function inflateZlibFixed(input,expected,maxBytes=17039360,maxCompressed=4194304) {
  const a=input instanceof Uint8Array?input:Uint8Array.from(input);
  need(Number.isSafeInteger(expected)&&expected>=0&&expected<=maxBytes,"decoded_bound");
  need(a.length>=6&&a.length<=maxCompressed,"compressed_bound");
  need((a[0]&15)===8&&(a[0]>>>4)<=7&&((a[0]<<8)|a[1])%31===0&&!(a[1]&32),"zlib_header");
  const out=new Uint8Array(expected),stop=a.length-4,window=1<<((a[0]>>>4)+8);let bit=16,p=0,blocks=0,final=0;
  const bits=n=>{need(bit+n<=stop*8,"deflate_truncated");let v=0;for(let j=0;j<n;j++,bit++)v|=((a[bit>>>3]>>>(bit&7))&1)<<j;return v;};
  const emit=v=>{need(p<expected,"decoded_overflow");out[p++]=v;};
  const sym=()=>{let c=0;for(let n=1;n<=9;n++){c|=bits(1)<<(n-1);const s=fixed[n][c];if(s>=0)return s;}fail("invalid_fixed_symbol");};
  while(!final){need(++blocks<=a.length*8,"block_bound");final=bits(1);const type=bits(2);
   if(type===0){bit=(bit+7)&~7;const len=bits(16),inv=bits(16);need((len^65535)===inv,"stored_length");need(bit+len*8<=stop*8&&p+len<=expected,"stored_bound");for(let j=0;j<len;j++)emit(bits(8));}
   else if(type===1){while(true){const s=sym();if(s<256){emit(s);continue;}if(s===256)break;need(s<=285,"reserved_length");
     const k=s-257,len=LB[k]+bits(LE[k]),ds=rev(bits(5),5);need(ds<30,"reserved_distance");
     const dist=DB[ds]+bits(DE[ds]);need(dist<=p&&dist<=window&&p+len<=expected,"back_reference_bound");
     for(let j=0;j<len;j++)emit(out[p-dist]);
   }}else fail(type===2?"dynamic_block_outside_fixed_transport":"reserved_block_type");
  }
  need(p===expected&&Math.ceil(bit/8)===stop,"zlib_output_or_trailing_data");
  let s1=1,s2=0;for(let i=0;i<out.length;i++){s1=(s1+out[i])%65521;s2=(s2+s1)%65521;}
  const checksum=(((a[stop]<<24)>>>0)+(a[stop+1]<<16)+(a[stop+2]<<8)+a[stop+3])>>>0;
  need((((s2<<16)>>>0)+s1)>>>0===checksum,"adler32_mismatch");
  return out;
 }
 return{base64Bytes,utf8Text,inflateZlibFixed};
}
