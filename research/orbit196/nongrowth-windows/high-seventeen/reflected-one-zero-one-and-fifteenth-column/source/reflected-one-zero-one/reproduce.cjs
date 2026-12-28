const fs=require("node:fs");
const [mode,codePath,inputPath,outPath]=process.argv.slice(2);
const code=fs.readFileSync(codePath,"utf8");
const input=JSON.parse(fs.readFileSync(inputPath,"utf8"));
const name=mode==="build"?"buildReflected101":"reviewReflected101";
const result=new Function(code+"return "+name+";")()(input);
const out=JSON.stringify(result,null,2)+"\n";
if(outPath)fs.writeFileSync(outPath,out);else process.stdout.write(out);
