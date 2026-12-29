function encodeBase64(raw){
 const a="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",chunks=[];let s="";
 for(let i=0;i<raw.length;i+=3){const v=(raw[i]<<16)|((raw[i+1]||0)<<8)|(raw[i+2]||0);s+=a[(v>>>18)&63]+a[(v>>>12)&63]+(i+1<raw.length?a[(v>>>6)&63]:"=")+(i+2<raw.length?a[v&63]:"=");if(s.length>=32768){chunks.push(s);s="";}}chunks.push(s);return chunks.join("");
}
