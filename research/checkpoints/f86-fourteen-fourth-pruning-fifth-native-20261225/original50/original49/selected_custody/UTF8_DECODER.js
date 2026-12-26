function decodeUtf8Strict(bytes){
 let out="",part=[];const flush=()=>{out+=part.join("");part=[];};
 for(let i=0;i<bytes.length;){const a=bytes[i++];let n=0,cp=0,min=0;if(a<128){cp=a;}else if(a>=194&&a<=223){n=1;cp=a&31;min=128;}else if(a>=224&&a<=239){n=2;cp=a&15;min=2048;}else if(a>=240&&a<=244){n=3;cp=a&7;min=65536;}else throw Error("UTF8 lead");
 for(let j=0;j<n;j++){const b=bytes[i++];if(b===undefined||(b&192)!==128)throw Error("UTF8 continuation");cp=(cp<<6)|(b&63);}if(cp<min||cp>1114111||(cp>=55296&&cp<=57343))throw Error("UTF8 scalar");part.push(String.fromCodePoint(cp));if(part.length>=8192)flush();}flush();return out;
}
