/* Reads frozen texts and evaluates only the separately named pure DATA checker/hash helper. */
const fs=require('node:fs'),path=require('node:path'),vm=require('node:vm');
const root=path.resolve(process.argv[2]),out=path.resolve(process.argv[3]);
const text=n=>fs.readFileSync(path.join(root,n),'utf8');
const recipe=JSON.parse(text('OUTPUT_QUALIFICATION_DATA_INPUT_RECIPE.json'));
const files=Object.fromEntries(recipe.files.map(n=>[n,text(n)]));
const H=vm.runInNewContext(text('OUTPUT_QUALIFICATION_HASH_HELPERS.js')+'\n({utf8,sha1bytes,sha256bytes,fingerprint,hashEntries,buildGitTree,canon})');
const bindings=JSON.parse(files['BODY_BINDINGS.json']);
const rows=[...bindings.rows,...bindings.excluded_paths.map(n=>({path:n,...H.fingerprint(files[n])}))].sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
const verify=vm.runInNewContext(text('OUTPUT_QUALIFICATION_AUTHOR_DATA_CHECKER.js')+'\nverifyOutputQualification54Gate');
const result=verify(files,rows,H);
fs.writeFileSync(out,JSON.stringify(result,null,2)+'\n');
console.log(JSON.stringify({status:result.status,check_count:result.check_count,failed:result.failed,whole_input_count:result.whole_input_count,current_file_count:result.current_file_count}));
if(result.failed.length)process.exitCode=1;
