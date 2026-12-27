const fs=require("node:fs");
const [mode,codePath,inputPath,outPath]=process.argv.slice(2);
const code=fs.readFileSync(codePath,"utf8"),input=JSON.parse(fs.readFileSync(inputPath,"utf8"));
const name=mode==="build"?"buildAdditivePhysicalEndpoint":"reviewAllGuards";
const out=JSON.stringify(new Function(code+"return "+name+";")()(input),null,2)+"\n";
if(outPath)fs.writeFileSync(outPath,out);else process.stdout.write(out);
