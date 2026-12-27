const fs=require('fs'),path=require('path');
const root=process.argv[2],output=process.argv[3];
if(!root||!output)throw Error('Usage: node REPRODUCE_DATA.cjs PACKET OUTPUT');
const recipe=JSON.parse(fs.readFileSync(path.join(root,'AUTHOR_DATA_INPUT_RECIPE.json'),'utf8'));
const files=Object.fromEntries(recipe.paths.map(p=>[p,fs.readFileSync(path.join(root,p),'utf8')]));
const H=new Function(files['AUTHOR_HASH_HELPERS.js']+'\nreturn {utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon};')();
const verify=new Function(files['AUTHOR_DATA_CHECKER.js']+'\nreturn verifyThreeFifteenthSource;')();
const report=verify(files,H);const body=JSON.stringify(report,null,2)+'\n';
if(report.failed.length){fs.writeFileSync(output,body);console.log(JSON.stringify({status:report.status,count:report.check_count,failed:report.failed}));process.exitCode=1;}
else{if(fs.existsSync(output)&&fs.readFileSync(output,'utf8')!==body)throw Error('Existing report differs');fs.writeFileSync(output,body);console.log(JSON.stringify({status:report.status,check_count:report.check_count,failed:0,whole_report_exact:true}));}
