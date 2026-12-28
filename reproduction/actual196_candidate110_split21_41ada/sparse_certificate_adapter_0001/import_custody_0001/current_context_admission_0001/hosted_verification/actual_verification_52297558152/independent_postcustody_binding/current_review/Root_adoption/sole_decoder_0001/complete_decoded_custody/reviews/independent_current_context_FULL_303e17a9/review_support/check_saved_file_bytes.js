function decodeSavedBase64(text) {
 const s=text.replace(/[ \t\r\n]/g,"");
 if(!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s)) throw Error("invalid saved-file base64");
 const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<s.length;i+=4){const x=a.indexOf(s[i]),y=a.indexOf(s[i+1]),z=s[i+2]==="="?0:a.indexOf(s[i+2]),w=s[i+3]==="="?0:a.indexOf(s[i+3]);
 out.push((x<<2)|(y>>4));if(s[i+2]!=="=")out.push(((y&15)<<4)|(z>>2));if(s[i+3]!=="=")out.push(((z&3)<<6)|w);
 if(s[i+2]==="="&&(y&15)!==0)throw Error("noncanonical padding");if(s[i+3]==="="&&s[i+2]!=="="&&(z&3)!==0)throw Error("noncanonical padding");}
 return out;
}
function savedBytesIdentity(bytes,H) { return {bytes:bytes.length,sha256:H.sha256Bytes(bytes).sha256,git_blob:H.sha1Bytes(H.utf8Bytes("blob "+bytes.length+"\u0000").concat(bytes))}; }
