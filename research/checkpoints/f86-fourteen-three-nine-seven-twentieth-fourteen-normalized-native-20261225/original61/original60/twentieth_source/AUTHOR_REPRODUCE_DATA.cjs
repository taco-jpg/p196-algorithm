"use strict";
const fs=require("node:fs"),path=require("node:path");
const [packet,output]=process.argv.slice(2);
if(!packet||!output)throw new Error("Usage: node AUTHOR_REPRODUCE_DATA.cjs PACKET OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(packet,p),"utf8");
const recipe=JSON.parse(read("AUTHOR_DATA_INPUT_RECIPE.json")),files={};
for(const p of recipe.paths){if(p.startsWith("/")||p.split("/").includes(".."))throw new Error("Unsafe recipe path");files[p]=read(p);}
const H=new Function(files["AUTHOR_HASH_HELPERS.js"]+";return {fingerprint,canon,buildGitTree,utf8,sha1bytes};")();
const check=new Function(files["AUTHOR_DATA_CHECKER.js"]+";return verifySevenTwentiethPacket;")();
const report=check(files,H);fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");if(report.failed_count)process.exitCode=1;

