import fs from 'node:fs';
const c=fs.readFileSync(new URL('./inspect_existing_tree.js',import.meta.url),'utf8');
const x=JSON.parse(fs.readFileSync(new URL('./inputs.json',import.meta.url),'utf8'));
console.log(JSON.stringify(new Function(c+';return inspectForward;')()(x.data,x.queries),null,2));
