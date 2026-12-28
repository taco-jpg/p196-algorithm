function runReturnedRunner(files) {
  const m={exports:{}};
  new Function("module","exports",files["check_source.js"])(m,m.exports);
  const entry="/packet/reproduce.mjs";
  const code=files["reproduce.mjs"].replace(/^import[^\n]*\n/gm,"")
    .replace(/\bexport function\b/g,"function")
    .replace(/import\.meta\.url/g,JSON.stringify(entry));
  let output="";
  const proc={argv:["node",entry],stdout:{write:s=>{output+=s;}},exitCode:0};
  const read=(path,encoding)=>{
    if(encoding!=="utf8"||!path.startsWith("/packet/"))throw Error("unexpected read");
    const key=path.slice("/packet/".length);
    if(typeof files[key]!=="string")throw Error("missing full returned file "+key);
    return files[key];
  };
  const createRequire=()=>p=>{
    if(p!=="./check_source.js")throw Error("unexpected require");
    return m.exports;
  };
  new Function("readFileSync","fileURLToPath","dirname","join","resolve","createRequire","process",code)(
    read,p=>p,p=>p.slice(0,p.lastIndexOf("/")),(...p)=>p.join("/"),p=>p,createRequire,proc);
  if(proc.exitCode)throw Error("returned runner failed");
  return {result:JSON.parse(output),qualification:"The complete returned MJS body and Node entry branch ran with injected exact-file reads in functions.exec. No Node CLI, Lean process, native theorem replay, or original parser invocation occurred."};
}
if(typeof module!=="undefined")module.exports={runReturnedRunner};
