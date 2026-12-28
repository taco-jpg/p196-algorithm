"use strict";
function makePortableEvalSupport(U) {
 class MemoryURL {
  constructor(input,base){
   const raw=String(input),parent=base===undefined?"":String(base);
   let path;
   if(raw.startsWith("file:///"))path=raw.slice(8);
   else{if(!parent.startsWith("file:///"))throw Error("Only local read-only fixture URLs are supported");const dir=parent.slice(8,parent.lastIndexOf("/")+1);path=raw.startsWith("/")?raw.slice(1):dir+raw;}
   if(/[?#\\]/.test(path))throw Error("Unsupported fixture URL");
   const out=[];for(const part of path.split("/")){if(part==="."||part==="")continue;if(part===".."){if(!out.length)throw Error("Fixture URL above root");out.pop();}else out.push(part);}
   this.pathname="/"+out.join("/")+(path.endsWith("/")&&out.length?"/":"");this.href="file://"+this.pathname;
  }
  toString(){return this.href;}
 }
 class Encoder{encode(text){return U.utf8encode(text);}}
 class Decoder{constructor(_encoding,_options){}decode(bytes){const text=U.utf8decode(bytes),again=U.utf8encode(text);if(again.length!==bytes.length||again.some((v,i)=>v!==bytes[i]))throw Error("Invalid UTF-8 fixture");return text;}}
 return {URL:MemoryURL,TextEncoder:Encoder,TextDecoder:Decoder};
}
module.exports={makePortableEvalSupport};
