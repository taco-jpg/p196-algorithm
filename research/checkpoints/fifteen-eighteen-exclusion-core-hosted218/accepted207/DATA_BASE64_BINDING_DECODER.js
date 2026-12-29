function decodeBase64Exact(text) {
  if (typeof text !== "string" || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(text)) throw new Error("Noncanonical base64 text");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const pad=text.endsWith("==")?2:text.endsWith("=")?1:0;
  const out=new Uint8Array(text.length/4*3-pad);
  let at=0;
  for(let i=0;i<text.length;i+=4){
    const a=alphabet.indexOf(text[i]),b=alphabet.indexOf(text[i+1]);
    const c=text[i+2]==="="?0:alphabet.indexOf(text[i+2]);
    const d=text[i+3]==="="?0:alphabet.indexOf(text[i+3]);
    if(i+4===text.length&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0))) throw new Error("Nonzero base64 padding bits");
    const n=(a<<18)|(b<<12)|(c<<6)|d;
    if(at<out.length)out[at++]=(n>>>16)&255;
    if(at<out.length)out[at++]=(n>>>8)&255;
    if(at<out.length)out[at++]=n&255;
  }
  return out;
}
