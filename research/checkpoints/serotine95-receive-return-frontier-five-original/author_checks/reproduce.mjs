import fs from "node:fs";
import {createRequire} from "node:module";
const require=createRequire(import.meta.url),{H}=require("./hash_runtime.cjs"),N=require("./receipt_numbers.cjs"),{checkReceiver}=require("./check_receiver.cjs");
const manifest=JSON.parse(fs.readFileSync(new URL("./INPUT_MANIFEST.json",import.meta.url),"utf8"));
let text="";
for(const row of manifest.parts){const part=fs.readFileSync(new URL("../"+row.path.replace(/^author_checks\//,"author_checks/"),import.meta.url),"utf8");const pin=H(part);if(pin.bytes!==row.bytes||pin.sha256!==row.sha256||pin.git_blob!==row.git_blob)throw Error("Input part pin");text+=part;}
if(JSON.stringify(H(text))!==JSON.stringify(manifest.input_pin))throw Error("Complete input pin");
const result=checkReceiver(JSON.parse(text),H,N);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
