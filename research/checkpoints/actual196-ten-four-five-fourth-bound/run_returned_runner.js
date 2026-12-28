function runReturnedRunner(files) {
  const importLine = 'import { readFileSync } from "node:fs";\n';
  const code = files["reproduce.mjs"];
  if (!code || !code.startsWith(importLine)) throw new Error("Unexpected runner import");
  const reads = [], stdout = [], process = {exitCode:0};
  const readFileSync = (path,encoding) => {
    if (encoding !== "utf8" || typeof files[path] !== "string") throw new Error("Unavailable complete text: "+path);
    reads.push(path); return files[path];
  };
  new Function("readFileSync","console","process",code.slice(importLine.length))(
    readFileSync,{log:text=>stdout.push(String(text))},process
  );
  if (stdout.length !== 1) throw new Error("Unexpected returned runner output");
  return {exit_code:process.exitCode,read_paths:reads,report:JSON.parse(stdout[0])};
}
