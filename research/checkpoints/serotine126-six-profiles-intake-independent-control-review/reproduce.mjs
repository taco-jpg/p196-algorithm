import fs from 'node:fs';
import vm from 'node:vm';
const read=n=>fs.readFileSync(new URL(n,import.meta.url),'utf8');
const H=vm.runInNewContext(read('./evidence_utilities.js'));
const manifest=JSON.parse(read('./INPUTS_MANIFEST.json'));
let text='';
for(const p of manifest.parts){const s=read('./'+p.name),got=H.pin(s);if(got.bytes!==p.bytes||got.sha256!==p.sha256||got.git_blob_sha1!==p.git_blob_sha1)throw Error('INPUT_PART_IDENTITY');text+=s;}
const pin=H.pin(text);if(JSON.stringify(pin)!==JSON.stringify(manifest.complete_input_pin))throw Error('INPUT_WHOLE_IDENTITY');
const check=vm.runInNewContext(read('./check_controls.js'));
const result=check(JSON.parse(text),H);process.stdout.write(JSON.stringify(result,null,2)+'\n');if(result.checks_failed)process.exitCode=1;
