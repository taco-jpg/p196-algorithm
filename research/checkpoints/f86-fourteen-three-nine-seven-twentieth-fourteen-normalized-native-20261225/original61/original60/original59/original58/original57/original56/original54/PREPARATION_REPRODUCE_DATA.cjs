// Pure DATA only. No project/controller/runtime source is evaluated.
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const root=path.resolve(process.argv[2]||__dirname);
const recipe=JSON.parse(fs.readFileSync(path.join(root,'PREPARATION_DATA_INPUT_RECIPE.json'),'utf8'));
const files=Object.fromEntries(recipe.paths.map(n=>{
 if(n.includes('TRANSFER_PRIVATE')||path.isAbsolute(n)||n.split('/').includes('..'))throw Error('Unsafe DATA input');
 return[n,fs.readFileSync(path.join(root,n),'utf8')];
}));
const context=vm.createContext({});
vm.runInContext(files['AUTHOR_HASH_HELPERS.js'],context);
vm.runInContext(files['PREPARATION_DATA_CHECKER.js'],context);
context.files=files;
let report;
try{report=vm.runInContext('verifyThreeZeroCut54Preparation(files,{fingerprint,canon})',context);}
catch(e){report={schema:1,status:'AUTHOR_PREPARATION_CHECKER_EXCEPTION',failed:[{message:String(e),stack:String(e.stack)}],execution:'DATA only'};}
const output=JSON.stringify(report,null,2)+'\n';
if(process.argv[3])fs.writeFileSync(process.argv[3],output);else process.stdout.write(output);
if(report.failed.length)process.exitCode=1;
