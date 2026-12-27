function runReturnedReview(files){
 const original=files["reproduce.mjs"],header='import { readFileSync } from "node:fs";';
 if(!original.startsWith(header))throw Error("Unexpected complete runner header");
 const body=original.slice(header.length).replaceAll("import.meta.url",'"file:///review/reproduce.mjs"');
 const output=[];
 class LocalURL{constructor(name,base){if(base!=="file:///review/reproduce.mjs"||typeof name!=="string"||name.startsWith("/")||name.split("/").includes(".."))throw Error("Invalid fixture path");this.name=name;}}
 const readFileSync=(url,encoding)=>{if(encoding!=="utf8"||!(url instanceof LocalURL)||!Object.hasOwn(files,url.name))throw Error("Missing returned text");return files[url.name];};
 Function("readFileSync","URL","console",body)(readFileSync,LocalURL,{log:x=>output.push(x)});
 if(output.length!==1)throw Error("Unexpected whole-runner output");
 return JSON.parse(output[0]);
}
