function runReturnedBinding(files) {
  const p="restoration_revision/",original=files[p+"reproduce_binding.mjs"];
  const header='import { readFileSync } from "node:fs";';
  if(!original.startsWith(header))throw Error("Unexpected binding runner");
  const source=original.slice(header.length).replaceAll("import.meta.url",'"file:///gate/restoration_revision/reproduce_binding.mjs"');
  const output=[];
  class LocalURL {constructor(name,base){if(base!=="file:///gate/restoration_revision/reproduce_binding.mjs"||typeof name!=="string"||name.startsWith("/"))throw Error("Invalid binding fixture path");this.path=name.startsWith("../")?name.slice(3):p+name;if(this.path.split("/").includes(".."))throw Error("Escaping fixture path");}}
  const readFileSync=(url,encoding)=>{if(encoding!=="utf8"||!(url instanceof LocalURL)||typeof files[url.path]!=="string")throw Error("Missing complete binding text: "+url.path);return files[url.path];};
  Function("readFileSync","URL","console",source)(readFileSync,LocalURL,{log:x=>output.push(x)});
  if(output.length!==1)throw Error("Unexpected binding runner output");
  return JSON.parse(output[0]);
}
