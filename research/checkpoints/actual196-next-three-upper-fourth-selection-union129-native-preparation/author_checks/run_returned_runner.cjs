"use strict";
module.exports = function runReturned(files) {
  const outputs = [];
  const normalize = value => {
    const text = String(value).replace(/^file:\/\//, "");
    const out = [];
    for (const segment of text.split("/")) {
      if (!segment || segment === ".") continue;
      if (segment === "..") {
        if (!out.length) throw new Error("Path escapes returned packet");
        out.pop();
      } else out.push(segment);
    }
    return "/" + out.join("/");
  };
  const prefix = "/author_checks/";
  const read = value => {
    const normalized = normalize(value);
    if (!normalized.startsWith(prefix)) throw new Error("Read outside returned author packet");
    const key = normalized.slice(prefix.length);
    if (!Object.prototype.hasOwnProperty.call(files, key)) throw new Error("Missing complete returned file: " + key);
    return files[key];
  };
  const cache = Object.create(null);
  const requireReturned = name => {
    if (!["./hash_runtime.cjs", "./check_source.cjs"].includes(name)) throw new Error("Unapproved returned dependency");
    if (!cache[name]) {
      const module = { exports: {} };
      const body = read(prefix + name.slice(2));
      new Function("module", "exports", body)(module, module.exports);
      cache[name] = module.exports;
    }
    return cache[name];
  };
  const fs = { readFileSync: (name, encoding) => {
    if (encoding !== "utf8") throw new Error("Only complete UTF-8 reads are permitted");
    return read(name);
  }};
  const path = {
    join: (...parts) => normalize(parts.join("/")),
    dirname: name => normalize(name).replace(/\/[^/]*$/, "") || "/"
  };
  const fileURLToPath = name => normalize(name);
  const createRequire = () => requireReturned;
  const console = { log: value => outputs.push(String(value)) };
  let source = read(prefix + "reproduce.mjs");
  const imports = [
    'import fs from "node:fs";',
    'import path from "node:path";',
    'import { fileURLToPath } from "node:url";',
    'import { createRequire } from "node:module";'
  ];
  for (const line of imports) {
    if (!source.includes(line)) throw new Error("Unexpected returned MJS imports");
    source = source.replace(line, "");
  }
  if (!source.includes("export default result;")) throw new Error("Unexpected returned MJS export");
  source = source.replace("export default result;", "return result;").replaceAll("import.meta.url", "__moduleUrl");
  const result = new Function("fs", "path", "fileURLToPath", "createRequire", "console", "__moduleUrl", source)(
    fs, path, fileURLToPath, createRequire, console, "file:///author_checks/reproduce.mjs"
  );
  return { result, outputs, complete_returned_mjs_executed: true, candidate_program_invocations: 0 };
};
