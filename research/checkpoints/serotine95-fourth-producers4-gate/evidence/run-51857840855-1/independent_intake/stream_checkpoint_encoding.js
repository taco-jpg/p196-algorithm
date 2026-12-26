
function makeBound385cCheckpointEncoding(U){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function encode(bytes){const out=[];for(let i=0;i<bytes.length;i+=3){const v=(bytes[i]<<16)|((bytes[i+1]||0)<<8)|(bytes[i+2]||0);out.push(alphabet[(v>>>18)&63]+alphabet[(v>>>12)&63]+(i+1<bytes.length?alphabet[(v>>>6)&63]:"=")+(i+2<bytes.length?alphabet[v&63]:"="));}return out.join("");}
 function pack(range){return {...range,tail:undefined,tail_base64:encode(range.tail),selected:Object.fromEntries(Object.entries(range.selected).map(([path,s])=>[path,{...s,parts:undefined,parts_base64:s.parts.map(encode)}]))};}
 function unpack(saved){const range={...saved,tail:Array.from(U.b64decode(saved.tail_base64)),selected:Object.fromEntries(Object.entries(saved.selected).map(([path,s])=>[path,{...s,parts:s.parts_base64.map(x=>Array.from(U.b64decode(x)))}]))};delete range.tail_base64;for(const s of Object.values(range.selected))delete s.parts_base64;return range;}
 return {encode,pack,unpack};
}
