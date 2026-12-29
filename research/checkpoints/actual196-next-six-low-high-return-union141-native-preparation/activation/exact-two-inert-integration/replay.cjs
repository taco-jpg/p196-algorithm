"use strict";
const fs=require("fs"),path=require("path"),{create}=require("./prepare_inputs.cjs");
const read=n=>fs.readFileSync(path.join(__dirname,n),"utf8"),json=n=>JSON.parse(read(n));
const api=create({contract:json("INPUTS.json"),vector:json("GRAFT_VECTOR.json"),source_leaves:json("SOURCE_LEAVES.json"),scope_text:read("SOURCE_SCOPE.json")});
const mode=process.argv[2],input=process.argv[3];
if(!["integration","activation"].includes(mode)||!input)throw Error("Usage: node replay.cjs integration <base-metadata-or-delta.json> OR node replay.cjs activation <actual-integration-commit.json>");
let data=JSON.parse(fs.readFileSync(input,"utf8"));
if(mode==="integration"&&data.schema==="p196-exact-two-rebased-metadata-delta-v1"){
 const old=json("BASE_METADATA.json");
 if(data.reference_base_sha!==old.commit.sha)throw Error("Metadata reference differs");
 for(const [key,sha]of Object.entries(data.reused_subtrees))if(old[key].sha!==sha)throw Error("Changed reused subtree: "+key);
 data={...old,commit:data.commit,root_tree:data.root_tree,...data.review_directories};
}
process.stdout.write(JSON.stringify(api[mode](data),null,2)+"\n");
