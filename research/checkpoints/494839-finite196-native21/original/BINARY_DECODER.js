
function decodeBase64(raw){
 const s=raw.replace(/\s/g,"");if(s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("Invalid base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<s.length;i+=4){
  const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);
  if(a<0||b<0||c<0||d<0||(s[i+2]==="="&&s[i+3]!=="=")||(i+4<s.length&&(s[i+2]==="="||s[i+3]==="=")))throw Error("Invalid base64 quantum");
  const n=(a<<18)|(b<<12)|(c<<6)|d;out.push((n>>16)&255);if(s[i+2]!=="=")out.push((n>>8)&255);if(s[i+3]!=="=")out.push(n&255);
 }
 return out;
}
function bytesPin(bytes,H){
 const head=H.utf8("blob "+bytes.length+"\0"),whole=new Uint8Array(head.length+bytes.length);whole.set(head,0);whole.set(bytes,head.length);
 return{git_blob:H.sha1(whole),bytes:bytes.length,sha256:H.sha256(new Uint8Array(bytes))};
}
