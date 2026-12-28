"use strict";
function moduleFromText(text) {
  const module = { exports: {} };
  Function("module", "exports", text)(module, module.exports);
  return module.exports;
}
function runReturned(manifest, completeInputTexts, supportTexts, reproduceSource) {
  const checker = moduleFromText(supportTexts["check_source.cjs"]);
  const helpers = moduleFromText(supportTexts["runtime_helpers.cjs"]);
  const hash = moduleFromText(supportTexts["hash_runtime.cjs"]);
  const builder = moduleFromText(completeInputTexts[manifest.groups.current["build_runtime.cjs"]]);
  const sourceChecker = moduleFromText(completeInputTexts[manifest.groups.current["check_current_source_inputs.cjs"]]);
  const imports = reproduceSource.match(/^import .+;$/gm) || [];
  if (imports.length !== 5 || (reproduceSource.match(/export function reproduce/g) || []).length !== 1) {
    throw Error("Unexpected portable MJS entry shape");
  }
  const body = reproduceSource.replace(/^import .+;\n/gm, "").replace("export function reproduce", "function reproduce");
  const entry = Function("checker", "helpers", "hash", "builder", "sourceChecker", body + "\nreturn reproduce;")(
    checker, helpers, hash, builder, sourceChecker);
  return entry(manifest, completeInputTexts, supportTexts);
}
module.exports = { runReturned };
