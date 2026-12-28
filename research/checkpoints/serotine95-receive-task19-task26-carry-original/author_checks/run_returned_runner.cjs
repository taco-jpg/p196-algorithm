"use strict";
function runReturned(source, texts, artifacts) {
  const marker = "export function reproduce";
  if (source.split(marker).length !== 2) throw Error("Expected one exact exported entry point");
  const adapted = source.replace(marker, "function reproduce");
  const run = Function(adapted + "\nreturn reproduce;")();
  return run(texts, artifacts);
}
module.exports = {runReturned};
