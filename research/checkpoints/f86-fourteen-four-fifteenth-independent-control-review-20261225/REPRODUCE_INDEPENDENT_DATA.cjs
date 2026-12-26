// DATA-only reproduction. No controller, project helper, compiler, model or network execution.
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm'),crypto=require('node:crypto');
const packet=path.resolve(process.argv[2]),review=path.resolve(process.argv[3]||__dirname),out=process.argv[4];
const read=(root,name)=>{if(path.isAbsolute(name)||name.split('/').includes('..')||name.includes('TRANSFER_PRIVATE'))throw Error('Unsafe DATA path');return fs.readFileSync(path.join(root,name),'utf8');};
const recipe=JSON.parse(read(review,'INDEPENDENT_DATA_INPUTS.json'));
const files=Object.fromEntries(recipe.ordered_paths.map(name=>[name,read(packet,name)]));
const rows=JSON.parse(read(review,'INDEPENDENT_BINDINGS.json')).rows;
const metadata=JSON.parse(read(review,'AUTHENTICATED_GIT_INPUTS.json'));
const context=vm.createContext({});
vm.runInContext(read(review,'DATA_HASH_HELPERS.js'),context);
vm.runInContext(read(review,'INDEPENDENT_DATA_CHECKER.js'),context);
context.input={files,rows,metadata};
const result=vm.runInContext('verifyFifteenth53Independent(input,{utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon})',context);
const body=JSON.stringify(result,null,2)+'\n',expected=read(review,'INDEPENDENT_DATA_CHECKS.json');
if(body!==expected)throw Error('Exact whole independent report reproduction differs');
if(out)fs.writeFileSync(path.resolve(out),body);
process.stdout.write(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed.length,whole_report_exact:true,bytes:Buffer.byteLength(body),sha256:crypto.createHash('sha256').update(body).digest('hex')})+'\n');
if(result.failed.length)process.exitCode=1;
