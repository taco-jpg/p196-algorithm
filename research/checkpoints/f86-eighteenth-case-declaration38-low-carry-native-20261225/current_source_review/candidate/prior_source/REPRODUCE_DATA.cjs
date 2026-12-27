"use strict";
const fs=require('fs'),path=require('path'),vm=require('vm');
const [packet,out]=process.argv.slice(2);if(!packet||!out)throw Error('Usage: node REPRODUCE_DATA.cjs PACKET REPORT.json');
const recipe=JSON.parse(fs.readFileSync(path.join(packet,'AUTHOR_DATA_INPUT_RECIPE.json'),'utf8')),files={};
for(const row of recipe.files)files[row.path]=fs.readFileSync(path.join(packet,row.path),'utf8');
files['AUTHOR_DATA_INPUT_RECIPE.json']=fs.readFileSync(path.join(packet,'AUTHOR_DATA_INPUT_RECIPE.json'),'utf8');
const ctx={};vm.createContext(ctx);vm.runInContext(files['DATA_HASH_HELPERS.js']+'\n'+files['AUTHOR_DATA_CHECKER.js'],ctx);ctx.files=files;
const report=vm.runInContext('verifyCaseSupplierRepair(files,{fingerprint,canon,utf8})',ctx);fs.writeFileSync(out,JSON.stringify(report,null,2)+'\n');if(report.failed_count)process.exitCode=1;
