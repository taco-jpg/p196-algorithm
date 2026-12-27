function runReturnedRepair(files) {
  const original=files["reproduce.mjs"];
  const header='import { readFileSync } from "node:fs";';
  if(!original.startsWith(header))throw Error("Unexpected published runner");
  const source=original.slice(header.length).replaceAll("import.meta.url",'"file:///repair/reproduce.mjs"');
  const logs=[];
  class LocalURL {constructor(name,base){if(base!=="file:///repair/reproduce.mjs"||typeof name!=="string"||name.startsWith("/")||name.split("/").includes(".."))throw Error("Invalid local fixture path");this.name=name;}}
  const readFileSync=(url,encoding)=>{if(encoding!=="utf8"||!(url instanceof LocalURL)||!Object.prototype.hasOwnProperty.call(files,url.name))throw Error("Missing returned text");return files[url.name];};
  Function("readFileSync","URL","console",source)(readFileSync,LocalURL,{log:s=>logs.push(s)});
  if(logs.length!==1)throw Error("Unexpected runner output");
  return JSON.parse(logs[0]);
}
