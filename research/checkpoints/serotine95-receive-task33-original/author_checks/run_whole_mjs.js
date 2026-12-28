
function runWholeMjs(packet,bodies){
 const files=Object.fromEntries(Object.entries(packet).map(([n,s])=>["/packet/"+n,s]));
 for(const [n,s]of Object.entries(bodies))files["/inputs/"+n+".txt"]=s;
 const fs={readFileSync:(name,enc)=>{if(enc!=="utf8"||!Object.hasOwn(files,name))throw Error("Unexpected local text read "+name);return files[name];}};
 const path={join:(...p)=>p.join("/").replace(/\/+/g,"/"),dirname:p=>p.slice(0,p.lastIndexOf("/"))};
 const fileURLToPath=s=>{if(!s.startsWith("file://"))throw Error("Only local file URL");return s.slice(7);};
 let output="";const process={argv:["node","/packet/reproduce.mjs","/inputs"],stdout:{write:s=>{output+=s;}}};
 const code=packet["reproduce.mjs"].replace(/^import [^\n]+\n/gm,"").replaceAll("import.meta.url",JSON.stringify("file:///packet/reproduce.mjs"));
 Function("fs","path","fileURLToPath","process",code)(fs,path,fileURLToPath,process);
 return JSON.parse(output);
}
if(typeof module!=="undefined")module.exports={runWholeMjs};
