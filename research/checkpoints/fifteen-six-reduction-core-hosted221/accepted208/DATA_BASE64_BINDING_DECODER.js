function decodeExactBase64(parts) {
 const s=parts.join(""),alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",map=new Int16Array(128);map.fill(-1);for(let i=0;i<64;i++)map[alphabet.charCodeAt(i)]=i;
 if(!s.length||s.length%4)throw Error("Bad exact base64 length");
 const padding=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-padding);let o=0;
 for(let i=0;i<s.length;i+=4){
  const last=i===s.length-4,chars=s.slice(i,i+4),vals=[];
  for(let j=0;j<4;j++){const c=chars.charCodeAt(j);if(chars[j]==="="){if(!last||j<2||j===2&&chars[3]!=="=")throw Error("Bad base64 padding");vals.push(0);}else{if(c>=128||map[c]<0)throw Error("Non-base64 byte");vals.push(map[c]);}}
  if(last&&padding===2&&(vals[1]&15)!==0)throw Error("Noncanonical pad bits");if(last&&padding===1&&(vals[2]&3)!==0)throw Error("Noncanonical pad bits");
  const n=(vals[0]<<18)|(vals[1]<<12)|(vals[2]<<6)|vals[3];
  if(o<out.length)out[o++]=(n>>16)&255;if(o<out.length)out[o++]=(n>>8)&255;if(o<out.length)out[o++]=n&255;
 }
 if(o!==out.length)throw Error("Decoded byte length mismatch");return out;
}