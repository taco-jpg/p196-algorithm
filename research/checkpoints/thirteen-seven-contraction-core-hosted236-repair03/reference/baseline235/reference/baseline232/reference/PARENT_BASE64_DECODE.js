function decodeBase64TextExact(text) {
 if(text.length%4)throw Error("base64 length");
 const table=new Int16Array(128);table.fill(-1);
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 for(let i=0;i<alphabet.length;i++)table[alphabet.charCodeAt(i)]=i;
 let pad=text.endsWith("==")?2:text.endsWith("=")?1:0;
 const out=new Uint8Array(text.length/4*3-pad);let n=0;
 for(let i=0;i<text.length;i+=4){
   const values=[];
   for(let j=0;j<4;j++){
     const c=text.charCodeAt(i+j);
     if(c===61){if(i!==text.length-4||j<2||j<4-pad)throw Error("base64 padding");values.push(0);}
     else {if(c>=128||table[c]<0||i+j>=text.length-pad)throw Error("base64 symbol");values.push(table[c]);}
   }
   const word=(values[0]<<18)|(values[1]<<12)|(values[2]<<6)|values[3];
   if(n<out.length)out[n++]=(word>>>16)&255;
   if(n<out.length)out[n++]=(word>>>8)&255;
   if(n<out.length)out[n++]=word&255;
 }
 if((pad===2&&(table[text.charCodeAt(text.length-3)]&15)!==0)||(pad===1&&(table[text.charCodeAt(text.length-2)]&3)!==0))throw Error("noncanonical pad bits");
 return out;
}
return {decodeBase64TextExact};