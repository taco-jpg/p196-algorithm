export async function reproduce(readText) {
  const paths = ["AUTHOR_INPUTS.json","API_BINDINGS.json","check_source.cjs","hash_runtime.cjs","AUTHOR_CHECKS.json"];
  const bodies = Object.fromEntries(await Promise.all(paths.map(async p => [p, await readText(p)])));
  const hashModule={exports:{}};
  new Function("module",bodies["hash_runtime.cjs"])(hashModule);
  const checkModule={exports:{}};
  new Function("module",bodies["check_source.cjs"])(checkModule);
  const result=checkModule.exports.run(JSON.parse(bodies["AUTHOR_INPUTS.json"]),JSON.parse(bodies["API_BINDINGS.json"]),hashModule.exports.H);
  const saved=JSON.parse(bodies["AUTHOR_CHECKS.json"]);
  if(JSON.stringify(result)!==JSON.stringify(saved))throw new Error("Saved author result differs from reproduced result");
  if(result.failed!==0)throw new Error("Author source checks failed");
  return {status:"PASS",passed:result.passed,failed:result.failed,complete_inputs:JSON.parse(bodies["AUTHOR_INPUTS.json"]).references.length,
    native_execution:false,scalar_enumeration:false,result};
}
