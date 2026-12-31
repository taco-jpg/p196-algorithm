// Pure metadata reproduction; no Python, network, or proof execution.
const fs=require('fs'),path=require('path');
const root=process.argv[2]||__dirname;
const pin=new Function(fs.readFileSync(path.join(root,'integrity.js'),'utf8')+';return pin;')();
const assess=new Function(fs.readFileSync(path.join(root,'check_schema.js'),'utf8')+';return assess;')();
const result=assess(JSON.parse(fs.readFileSync(path.join(root,'inputs.json'),'utf8')),pin);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
if(result.failed)process.exitCode=1;
