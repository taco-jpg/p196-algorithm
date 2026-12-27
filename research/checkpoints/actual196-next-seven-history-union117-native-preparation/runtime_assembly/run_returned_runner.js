function runReturnedRunner(files,entry){
 const normalize=s=>{const a=[];for(const p of s.replace(/^file:\/\/\//,"").split("/")){if(!p||p===".")continue;if(p==="..")a.pop();else a.push(p)}return "file:///"+a.join("/")+(s.endsWith("/")?"/":"")};
 class ReadOnlyURL {constructor(value,base){value=String(value);this.href=value.startsWith("file:///")?normalize(value):normalize(String(base).slice(0,String(base).lastIndexOf("/")+1)+value)}toString(){return this.href}}
 const readFileSync=(url,encoding)=>{if(encoding!=="utf8")throw Error("Only complete UTF8 reads");const p=String(url).replace(/^file:\/\/\/repo\//,"");if(!(p in files))throw Error("Missing returned file "+p);return files[p]};
 const output=[];let code=files[entry];if(!code)throw Error("Missing entry");
 code=code.replace('import {readFileSync} from "node:fs";',"").split("import.meta.url").join(JSON.stringify("file:///repo/"+entry));
 Function("readFileSync","URL","console",code)(readFileSync,ReadOnlyURL,{log:s=>output.push(s)});
 if(output.length!==1)throw Error("Expected one result");return JSON.parse(output[0]);
}
