import fs from "node:fs";
import path from "node:path";
const root=process.argv[2]||".";
const code=fs.readFileSync(path.join(root,"build_selected_exit_shape.js"),"utf8");
const raw=fs.readFileSync(path.join(root,"BUILD_INPUTS.json"),"utf8");
const I=JSON.parse(raw),M=JSON.parse(fs.readFileSync(path.join(root,"REPRODUCTION.json"),"utf8"));
const {H,U}=new Function(I.utils+"return {H,U};")();
for(const [body,pin]of [[code,M.builder],[raw,M.input]])if(JSON.stringify(H.textPin(body))!==JSON.stringify(pin))throw new Error("input pin");
const f=new Function(code+"\nreturn buildSelectedExitShape;")();
const a=f(JSON.parse(raw)),b=f(JSON.parse(raw));
if(U.json(a)!==U.json(b))throw new Error("two outputs differ");
for(const d of M.outputs){
 const text=a[d.key],pin=H.textPin(text);
 if(pin.bytes!==d.bytes||pin.sha256!==d.sha256||pin.git_blob!==d.git_blob)throw new Error(d.path);
 const p=path.join(root,"replayed",d.path);
 fs.mkdirSync(path.dirname(p),{recursive:true});fs.writeFileSync(p,text);
}
console.log(JSON.stringify({passed:true,checks:JSON.parse(a.report).checks.length,findings:JSON.parse(a.report).findings.length,two_exact:true,native:false}));
