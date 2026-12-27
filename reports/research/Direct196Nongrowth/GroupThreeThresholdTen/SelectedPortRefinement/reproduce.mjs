import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const code=fs.readFileSync(path.join(root,"build_selected_exit.js"),"utf8");
const raw=fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8");
const I=JSON.parse(raw),M=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const {H,U}=new Function(I.utils+"return {H,U};")();
for(const [body,pin]of [[code,M.builder],[raw,M.input]])if(JSON.stringify(H.textPin(body))!==JSON.stringify(pin))throw new Error("input pin");
const build=new Function(code+"\nreturn buildSelectedExitRefinement;")();
const a=build(JSON.parse(raw)),b=build(JSON.parse(raw));
if(U.json(a)!==U.json(b))throw new Error("two outputs differ");
for(const d of M.outputs){const text=a[d.key],p=H.textPin(text);if(p.bytes!==d.bytes||p.sha256!==d.sha256||p.git_blob!==d.git_blob)throw new Error(d.path);const out=path.join(root,"replayed",d.path);fs.mkdirSync(path.dirname(out),{recursive:true});fs.writeFileSync(out,text);}
const r=JSON.parse(a.report);
console.log(JSON.stringify({passed:r.passed,checks:r.checks.length,findings:r.findings.length,two_exact:true,native:false}));
