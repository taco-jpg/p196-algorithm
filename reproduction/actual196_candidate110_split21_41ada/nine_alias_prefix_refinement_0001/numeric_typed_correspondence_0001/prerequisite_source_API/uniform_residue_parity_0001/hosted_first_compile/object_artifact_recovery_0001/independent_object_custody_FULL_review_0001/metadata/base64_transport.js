function savedBase64Bytes(input) {
 const text=input.replace(/[\t\r\n ]/g,"");
 if(text.length%4!==0 || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text))throw new Error("Non-canonical Base64 transport");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const pad=text.endsWith("==")?2:text.endsWith("=")?1:0;
 const bytes=new Uint8Array(text.length/4*3-pad);let j=0;
 for(let i=0;i<text.length;i+=4){
  const a=alphabet.indexOf(text[i]),b=alphabet.indexOf(text[i+1]),c=text[i+2]==="="?0:alphabet.indexOf(text[i+2]),d=text[i+3]==="="?0:alphabet.indexOf(text[i+3]);
  bytes[j++]=(a<<2)|(b>>4);
  if(text[i+2]!=="=")bytes[j++]=((b&15)<<4)|(c>>2);else if((b&15)!==0)throw new Error("Nonzero unused Base64 bits");
  if(text[i+3]!=="=")bytes[j++]=((c&3)<<6)|d;else if(text[i+2]!=="="&&(c&3)!==0)throw new Error("Nonzero unused Base64 bits");
 }
 if(j!==bytes.length)throw new Error("Base64 length mismatch");
 return bytes;
}