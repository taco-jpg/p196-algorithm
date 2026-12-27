function encodeLzw16(text){
 const dictionary=new Map(),out=[];let next=256,w="",chunk="";function emit(n){chunk+=n.toString(16).padStart(4,"0");if(chunk.length>=8192){out.push(chunk);chunk="";}}
 for(let i=0;i<text.length;i++){const ch=text[i];if(text.charCodeAt(i)>255)throw Error("LZW byte text only");const wk=w+ch;if(w===""||dictionary.has(wk)){w=wk;continue;}emit(w.length===1?w.charCodeAt(0):dictionary.get(w));if(next<65535)dictionary.set(wk,next++);else{emit(65535);dictionary.clear();next=256;}w=ch;}
 if(w)emit(w.length===1?w.charCodeAt(0):dictionary.get(w));if(chunk)out.push(chunk);return out.join("");
}
function decodeLzw16(hex){
 let dictionary=[],next=256,previous="";const out=[];
 for(let i=0;i<hex.length;i+=4){const code=parseInt(hex.slice(i,i+4),16);if(code===65535){dictionary=[];next=256;previous="";continue;}
 let word=code<256?String.fromCharCode(code):dictionary[code];if(word===undefined&&code===next&&previous)word=previous+previous[0];if(word===undefined)throw Error("invalid LZW code");out.push(word);if(previous)dictionary[next++]=previous+word[0];previous=word;}
 return out.join("");
}

