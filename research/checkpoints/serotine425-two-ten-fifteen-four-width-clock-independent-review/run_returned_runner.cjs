"use strict";
module.exports = async function runReturned(files) {
  const source = files["reproduce.mjs"];
  if (typeof source !== "string") throw Error("Missing complete returned MJS");
  const readText = async name => {
    if (typeof files[name] !== "string") throw Error("Missing complete returned file: "+name);
    return files[name];
  };
  return await new Function("readText",
    "return (async()=>{\n"+source.replace(/^export async function reproduce/m,"async function reproduce")+
    "\nreturn await reproduce(readText);\n})();")(readText);
};
