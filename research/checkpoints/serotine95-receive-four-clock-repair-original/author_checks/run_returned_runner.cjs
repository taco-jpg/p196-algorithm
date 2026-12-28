"use strict";
module.exports=function runReturned(files){
 const output=[],readFileSync=(name,encoding)=>{if(encoding!=="utf8")throw Error("UTF8 only");name=name.replace(/^\.\//,"");if(!Object.hasOwn(files,name))throw Error("Missing returned file "+name);return files[name];};
 let code=files["reproduce.mjs"];
 code=code.replace(/^import [^\n]+\n/gm,"").replace("const here = dirname(fileURLToPath(import.meta.url));",'const here = ".";');
 new Function("readFileSync","join","console",code)(readFileSync,(a,b)=>a+"/"+b,{log:value=>output.push(value)});
 if(output.length!==1)throw Error("One returned result required");
 return JSON.parse(output[0]);
};
