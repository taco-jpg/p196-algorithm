function runReturned(F){
 const m=F["authoring/reproduce.mjs"],token='import { readFileSync } from "node:fs";';
 if(m.split(token).length!==2)throw Error("Unexpected returned author MJS");
 const lines=[],read=(p,e)=>{if(e!=="utf8"||typeof p!=="string"||p.split("/").includes("..")||!Object.prototype.hasOwnProperty.call(F,p))throw Error("Unknown read-only input");return F[p];};
 Function("__readFileSync","console",m.replace(token,"const readFileSync = __readFileSync;"))(read,{log:x=>lines.push(x)});
 if(lines.length!==1)throw Error("Unexpected reproduction output");return JSON.parse(lines[0]);
}
