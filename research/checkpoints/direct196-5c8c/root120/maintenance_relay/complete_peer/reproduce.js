// Read-only review reproduction: node reproduce.js /path/to/packet
const fs=require('fs'),path=require('path');
const root=process.argv[2]||__dirname;
const pin=new Function(fs.readFileSync(path.join(root,'integrity.js'),'utf8')+';return pin;')();
const review=new Function(fs.readFileSync(path.join(root,'review.js'),'utf8')+';return review;')();
const input=JSON.parse(fs.readFileSync(path.join(root,'inputs.json'),'utf8'));
const result=review(input,pin);
process.stdout.write(JSON.stringify(result,null,2)+'\n');
if(result.failed)process.exitCode=1;
