import {readFileSync} from "node:fs";
const read=name=>readFileSync(new URL(name,import.meta.url),"utf8");
const names=["hash_runtime.cjs","check_source.cjs","check_current_source.cjs","check_binding.cjs","json_delta.cjs"];
const scripts=Object.fromEntries(names.map(name=>[name,read(name)]));
const module={exports:{}};
Function("module","exports",read("run_returned_runner.cjs"))(module,module.exports);
const result=module.exports(read("INPUTS_MANIFEST.json"),scripts,read);
console.log(JSON.stringify(result,null,2));
if(result.checks_failed||result.returned_artifact_failures)process.exitCode=1;
