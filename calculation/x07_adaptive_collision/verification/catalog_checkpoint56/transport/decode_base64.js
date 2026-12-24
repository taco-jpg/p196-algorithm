function decodeBase64(s){
 if(typeof s!=="string"||s.length%4!==0)throw new Error("Invalid base64 length");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const table=new Int16Array(128);table.fill(-1);for(let i=0;i<64;i++)table[alphabet.charCodeAt(i)]=i;
 const value=c=>{if(c>=128||table[c]<0)throw new Error("Invalid base64 character");return table[c];};
 const n=s.length,pad=n&&s.charCodeAt(n-1)===61?(s.charCodeAt(n-2)===61?2:1):0,out=new Uint8Array(n/4*3-pad);
 let j=0;
 for(let i=0;i<n;i+=4){
  const a=value(s.charCodeAt(i)),b=value(s.charCodeAt(i+1)),cc=s.charCodeAt(i+2),dc=s.charCodeAt(i+3);
  if(cc===61){if(i+4!==n||dc!==61||(b&15)!==0)throw new Error("Invalid two-byte padding");out[j++]=(a<<2)|(b>>4);continue;}
  const c=value(cc);out[j++]=(a<<2)|(b>>4);
  if(dc===61){if(i+4!==n||(c&3)!==0)throw new Error("Invalid one-byte padding");out[j++]=((b&15)<<4)|(c>>2);continue;}
  const d=value(dc);out[j++]=((b&15)<<4)|(c>>2);out[j++]=((c&3)<<6)|d;
 }
 if(j!==out.length)throw new Error("Base64 decoded length differs");return out;
}
