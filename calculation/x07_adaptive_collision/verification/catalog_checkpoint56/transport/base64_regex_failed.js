function decodeBase64(s) {
  if (typeof s!=="string" || s.length%4!==0 || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s)) throw new Error("Noncanonical base64 shape");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const pad=s.endsWith("==")?2:s.endsWith("=")?1:0;
  const out=new Uint8Array(s.length/4*3-pad);
  let pos=0;
  for(let i=0;i<s.length;i+=4){
    const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]);
    const c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
    if(s[i+2]==="=" && (b&15)!==0 || s[i+3]==="=" && s[i+2]!=="=" && (c&3)!==0) throw new Error("Nonzero base64 pad bits");
    const w=(a<<18)|(b<<12)|(c<<6)|d;
    if(pos<out.length)out[pos++]=(w>>>16)&255;
    if(pos<out.length)out[pos++]=(w>>>8)&255;
    if(pos<out.length)out[pos++]=w&255;
  }
  return out;
}
