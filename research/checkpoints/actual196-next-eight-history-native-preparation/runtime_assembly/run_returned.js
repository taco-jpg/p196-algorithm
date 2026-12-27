function runReturnedNextEightRuntime(files){
 const output=[],fakeFs={readFileSync:p=>{p=p.replace(/^\/packet\//,"");if(!(p in files))throw Error("Missing complete returned file "+p);return files[p];}},fakePath={dirname:p=>p.slice(0,p.lastIndexOf("/")),join:(...p)=>p.join("/")};
 const source=files["runtime_assembly/reproduce.mjs"],body=source.replace(/^import .*;\n/gm,"").replace("import.meta.url",JSON.stringify("file:///packet/runtime_assembly/reproduce.mjs"));
 Function("fs","path","fileURLToPath","console",body)(fakeFs,fakePath,x=>x.replace("file://",""),{log:x=>output.push(JSON.parse(x))});return output;
}
