function runReturnedRunner(files) {
  const lines=files["reproduce.mjs"].split("\n");
  const source=lines.filter(x=>!x.startsWith("import ")).join("\n").replace("import.meta.url","'file:///lookup/reproduce.mjs'");
  const logs=[];
  const readFileSync=(p,enc)=>{if(enc!=="utf8")throw Error("Only UTF-8 metadata");const key=p.replace(/^\/lookup\//,"");if(!Object.hasOwn(files,key))throw Error("Unknown metadata file: "+key);return files[key];};
  Function("readFileSync","dirname","join","fileURLToPath","console",source)(readFileSync,()=>"/lookup",(...x)=>x.join("/"),x=>x.replace(/^file:\/\//,""),{log:x=>logs.push(x)});
  return logs;
}