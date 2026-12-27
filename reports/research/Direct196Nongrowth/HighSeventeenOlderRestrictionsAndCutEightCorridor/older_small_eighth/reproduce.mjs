import fs from "node:fs";
const [inputPath,codePath,outDir]=process.argv.slice(2);if(!outDir)throw Error("usage: node reproduce.mjs BUILD_INPUTS.json build.js OUTPUT_DIRECTORY");
const input=JSON.parse(fs.readFileSync(inputPath,"utf8"));const build=new Function(fs.readFileSync(codePath,"utf8")+";return buildActualPortModule;")();const out=build(input);fs.mkdirSync(outDir,{recursive:true});for(const [name,body]of [["SOURCE.lean.txt",out.source],["AUDIT.lean.txt",out.audit],["ENDPOINTS.json",out.metadata]])fs.writeFileSync(outDir+"/"+name,body);
