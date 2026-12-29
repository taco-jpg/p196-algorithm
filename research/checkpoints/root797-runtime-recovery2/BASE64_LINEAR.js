function decodeBase64(s){
 if(typeof s!=="string"||s.length%4!==0||/[^A-Za-z0-9+/=]/.test(s)||s.slice(0,s.length-(s.endsWith("==")?2:s.endsWith("=")?1:0)).includes("="))throw Error("Invalid canonical base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 const n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),out=new Uint8Array(n);let j=0;
 for(let i=0;i<s.length;i+=4){const a=alphabet.indexOf(s[i]),b=alphabet.indexOf(s[i+1]),c=s[i+2]==="="?0:alphabet.indexOf(s[i+2]),d=s[i+3]==="="?0:alphabet.indexOf(s[i+3]);if(i+4===s.length&&((s[i+2]==="="&&(b&15)!==0)||(s[i+3]==="="&&s[i+2]!=="="&&(c&3)!==0)))throw Error("Noncanonical padding");const v=(a<<18)|(b<<12)|(c<<6)|d;if(j<n)out[j++]=v>>>16;if(j<n)out[j++]=(v>>>8)&255;if(j<n)out[j++]=v&255;}return out;
}

