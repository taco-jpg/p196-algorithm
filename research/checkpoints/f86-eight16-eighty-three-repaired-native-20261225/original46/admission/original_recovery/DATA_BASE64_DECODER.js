
function decodeBase64Linear(text, expectedBytes) {
 const n=text.length;if(n%4!==0)throw Error("Base64 quartet length");
 const pad=n&&text[n-1]==="="?(text[n-2]==="="?2:1):0,size=n/4*3-pad;if(size!==expectedBytes)throw Error("Base64 exact decoded bound");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
 const output=new Uint8Array(size);let at=0;
 const value=i=>{const c=text.charCodeAt(i);return c<128?table[c]:-1;};
 for(let i=0;i<n;i+=4){
   const a=value(i),b=value(i+1),c=text[i+2]==="="?64:value(i+2),d=text[i+3]==="="?64:value(i+3),last=i+4===n;
   if(a<0||b<0||c<0||d<0||(c===64&&(!last||d!==64))||(d===64&&!last)||(c===64&&(b&15)!==0)||(d===64&&c!==64&&(c&3)!==0))throw Error("Noncanonical Base64 quartet");
   output[at++]=(a<<2)|(b>>>4);if(c!==64)output[at++]=((b&15)<<4)|(c>>>2);if(d!==64)output[at++]=((c&3)<<6)|d;
 }
 if(at!==size)throw Error("Base64 exact decoded length");return output;
}
