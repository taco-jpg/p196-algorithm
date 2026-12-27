function encodeByteRuns(hex){
 const bytes=[];const push=n=>{do{const z=n%128;n=Math.floor(n/128);bytes.push(z+(n?128:0));}while(n);};let last=-1,n=0;
 for(let i=0;i<hex.length;i+=2){const b=parseInt(hex.slice(i,i+2),16);if(b===last)n++;else{if(n){bytes.push(last);push(n);}last=b;n=1;}}if(n){bytes.push(last);push(n);}
 const parts=[];let part="";for(const b of bytes){part+=b.toString(16).padStart(2,"0");if(part.length>=8192){parts.push(part);part="";}}if(part)parts.push(part);return parts.join("");
}
function decodeByteRuns(data){
 const out=[];let i=0;while(i<data.length){const b=data.slice(i,i+2);i+=2;let n=0,p=1,z;do{z=parseInt(data.slice(i,i+2),16);i+=2;n+=(z%128)*p;p*=128;}while(z>=128);out.push(b.repeat(n));}return out.join("");
}
