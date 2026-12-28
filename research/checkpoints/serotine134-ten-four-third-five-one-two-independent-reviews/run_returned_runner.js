function runReturned(F){
 const m=F["reproduce.mjs"],token='import { readFileSync } from "node:fs";';
 if(m.split(token).length!==2)throw Error("Unexpected reviewer MJS adapter");
 const code=m.replace(token,"const readFileSync = __readFileSync;");
 const lines=[],read=(path,encoding)=>{if(encoding!=="utf8"||typeof path!=="string"||path.split("/").includes("..")||!Object.prototype.hasOwnProperty.call(F,path))throw Error("Unknown review input");return F[path];};
 Function("__readFileSync","console",code)(read,{log:x=>lines.push(x)});
 if(lines.length!==1)throw Error("Unexpected reproduction output");
 return JSON.parse(lines[0]);
}
