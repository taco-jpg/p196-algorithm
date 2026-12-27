function runReturnedRunner(program, files) {
 const removed=program.match(/^import .*;$/gm)||[];
 if(removed.length!==4)throw Error("Unexpected module imports");
 const body=program.replace(/^import .*;\n/gm,"").replaceAll("import.meta.url","moduleURL");
 const equal=(a,b)=>{if(!Object.is(a,b))throw Error("Assertion equality mismatch");};
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const assert={equal,deepEqual:(a,b)=>equal(JSON.stringify(canon(a)),JSON.stringify(canon(b)))};
 const output=[];
 const readFileSync=(path,encoding)=>{equal(encoding,"utf8");if(!path.startsWith("/packet/"))throw Error("Unexpected path");const key=path.slice(8);if(!Object.hasOwn(files,key))throw Error("Missing complete file "+key);return files[key];};
 const dirname=p=>p.slice(0,p.lastIndexOf("/")),join=(...xs)=>xs.join("/"),fileURLToPath=u=>u.replace(/^file:\/\//,"");
 Function("readFileSync","dirname","join","fileURLToPath","assert","console","moduleURL",body)(readFileSync,dirname,join,fileURLToPath,assert,{log:s=>output.push(s)},"file:///packet/reproduce.mjs");
 return {imports:removed,output};
}