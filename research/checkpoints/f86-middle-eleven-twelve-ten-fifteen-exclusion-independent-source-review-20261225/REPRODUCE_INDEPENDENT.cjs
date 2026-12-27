"use strict";
const fs=require("fs"),path=require("path");
const root=path.resolve(process.argv[2]||"."),out=process.argv[3];
const r=JSON.parse(fs.readFileSync(path.join(root,"INDEPENDENT_DATA_INPUT_RECIPE.json"),"utf8"));
const H=new Function(fs.readFileSync(path.join(root,r.helper),"utf8")+";return {fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree};")();
const api=new Function(fs.readFileSync(path.join(root,r.checker),"utf8")+";return {verifyIndependentTenMirrorFifteen,materializeTenMirrorFifteenInput};")();
const texts=Object.fromEntries(r.inputs.map(x=>[x.path,fs.readFileSync(path.join(root,x.path),"utf8")]));
const result=api.verifyIndependentTenMirrorFifteen(api.materializeTenMirrorFifteenInput(texts,r,H),H);
const body=JSON.stringify(result,null,2)+"\n";if(out)fs.writeFileSync(path.resolve(out),body);else process.stdout.write(body);process.exitCode=result.failed_count?1:0;

