"use strict";
module.exports = function runReturned(files) {
  const output = [];
  const normalize = value => {
    const parts = String(value).replace(/^file:\/\//,"").split("/"), stack = [];
    for (const part of parts) {
      if (!part || part === ".") continue;
      if (part === "..") { if (!stack.length) throw new Error("Escaping returned review"); stack.pop(); }
      else stack.push(part);
    }
    return "/" + stack.join("/");
  };
  const read = value => {
    const path = normalize(value);
    if (!path.startsWith("/review/")) throw new Error("Read outside returned review");
    const key = path.slice(8);
    if (!Object.prototype.hasOwnProperty.call(files,key)) throw new Error("Missing complete returned file: "+key);
    return files[key];
  };
  const modules = Object.create(null);
  const requireReturned = name => {
    if (!["./hash_runtime.cjs","./check_source.cjs","./check_report.cjs"].includes(name))
      throw new Error("Unexpected returned dependency");
    if (!modules[name]) {
      const module = { exports:{} };
      new Function("module","exports",read("/review/"+name.slice(2)))(module,module.exports);
      modules[name] = module.exports;
    }
    return modules[name];
  };
  const fs = { readFileSync:(name,encoding)=> {
    if (encoding !== "utf8") throw new Error("Only complete UTF-8 text is permitted");
    return read(name);
  }};
  const path = { join:(...parts)=>normalize(parts.join("/")),
    dirname:value=>normalize(value).replace(/\/[^/]*$/,"") || "/" };
  const fileURLToPath = value => normalize(value);
  const createRequire = () => requireReturned;
  const console = { log:value=>output.push(String(value)) };
  let source = read("/review/reproduce.mjs");
  for (const line of [
    'import fs from "node:fs";','import path from "node:path";',
    'import { fileURLToPath } from "node:url";','import { createRequire } from "node:module";'
  ]) {
    if (!source.includes(line)) throw new Error("Unexpected returned MJS import");
    source = source.replace(line,"");
  }
  if (!source.includes("export default result;")) throw new Error("Unexpected returned MJS export");
  source = source.replace("export default result;","return result;").replaceAll("import.meta.url","__moduleUrl");
  const result = new Function("fs","path","fileURLToPath","createRequire","console","__moduleUrl",source)(
    fs,path,fileURLToPath,createRequire,console,"file:///review/reproduce.mjs");
  return {result,output,complete_returned_mjs_executed:true};
};
