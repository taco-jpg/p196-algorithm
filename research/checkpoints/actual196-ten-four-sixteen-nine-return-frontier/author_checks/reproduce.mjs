export async function reproduce(readText) {
  const names=["INPUTS_MANIFEST.json","hash_runtime.cjs","check_source.cjs","run_returned_runner.cjs"];
  const files={};for(const name of names)files[name]=await readText(name);
  const manifest=JSON.parse(files["INPUTS_MANIFEST.json"]);
  for(const part of manifest.parts)files[part.path]=await readText(part.path);
  const m={exports:{}};new Function("module",files["run_returned_runner.cjs"])(m);
  return m.exports.runReturned(name=>{if(!(name in files))throw Error("Missing returned file "+name);return files[name];});
}
