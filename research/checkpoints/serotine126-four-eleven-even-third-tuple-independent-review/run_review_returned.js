function runReviewReturned(program,files) {
 const imports=program.match(/^import .*;$/gm)||[];
 if(imports.length!==1||imports[0]!== 'import { readFileSync } from "node:fs";')throw Error("Unexpected imports");
 const body=program.replace(/^import .*;\n/,"").replaceAll("import.meta.url","moduleURL"),reads=[],output=[];
 class BoundURL { constructor(name,base){if(base!=="file:///review/reproduce.mjs"||typeof name!=="string"||name.includes("..")||name.startsWith("/"))throw Error("Unbound URL");this.pathname="/review/"+name;} }
 const readFileSync=(url,enc)=>{if(enc!=="utf8"||!url.pathname.startsWith("/review/"))throw Error("Unbound read");const name=url.pathname.slice(8);if(!(name in files))throw Error("Missing text "+name);reads.push(name);return files[name];};
 Function("readFileSync","URL","console","moduleURL",body)(readFileSync,BoundURL,{log:x=>output.push(x)},"file:///review/reproduce.mjs");
 return {imports,reads,output};
}
