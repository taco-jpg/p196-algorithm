// Pure DATA runner. No project/controller/helper module is evaluated.
const fs=require('fs'),path=require('path'),vm=require('vm');
const root=path.resolve(process.argv[2]);
const recipe=JSON.parse(fs.readFileSync(path.join(root,'AUTHOR_DATA_INPUT_RECIPE.json'),'utf8'));
const files={};
for(const name of recipe.paths){
 if(typeof name!=='string'||name.startsWith('/')||name.split('/').some(x=>x==='..'||x==='.'||x===''))throw Error('Invalid DATA input path');
 const p=path.join(root,name),st=fs.lstatSync(p);if(!st.isFile()||st.isSymbolicLink())throw Error('Invalid DATA file');
 files[name]=fs.readFileSync(p,'utf8');
}
const box=vm.createContext({});
vm.runInContext(files['AUTHOR_HASH_HELPERS.js']+'\nthis.H={fingerprint,canon,buildGitTree,utf8,sha1bytes};',box);
vm.runInContext(files['AUTHOR_DATA_CHECKER.js']+'\nthis.verify=verifyDepartureZero54Gate;',box);
const report=box.verify(files,box.H),text=JSON.stringify(report,null,2)+'\n';
if(process.argv[3])fs.writeFileSync(path.resolve(process.argv[3]),text);else process.stdout.write(text);
if(report.failed.length)process.exitCode=1;
