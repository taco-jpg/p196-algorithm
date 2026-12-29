"use strict";
function assemble(files,manifest,H){
 let combined="";const checks=[];
 for(let i=0;i<manifest.parts.length;i++){
  const p=manifest.parts[i],text=files[p.path],h=H(text),ok=h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob;
  checks.push({id:"part-pin:"+p.path,pass:ok});if(!ok)throw Error("Input part pin mismatch: "+p.path);
  const o=JSON.parse(text);if(o.index!==i+1||o.total!==manifest.parts.length)throw Error("Input part order mismatch");combined+=o.content;
 }
 if(combined.length!==manifest.assembled_json_characters)throw Error("Assembled character count mismatch");
 return{input:JSON.parse(combined),checks};
}
module.exports={assemble};
