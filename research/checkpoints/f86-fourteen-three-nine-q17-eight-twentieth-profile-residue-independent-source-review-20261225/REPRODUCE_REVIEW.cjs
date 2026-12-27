"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const base=path.resolve(process.argv[2]),out=process.argv[3];if(!out)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_ROOT REPORT.json");
const read=p=>{const q=path.resolve(base,p);if(!q.startsWith(base+path.sep))throw Error("outside review root");return fs.readFileSync(q,"utf8");};
const recipe=JSON.parse(read("REVIEW_INPUT_RECIPE.json")),files={};for(const r of recipe.ordered_current_inputs)files[r.input_path]=read(r.path);
const input={...JSON.parse(read(recipe.metadata)),files,parent_review_text:read(recipe.parent_review),author_reproduced_text:read(recipe.author_report),author_readback_text:read(recipe.author_readback)};
const H=vm.runInNewContext(read(recipe.hash_helper)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,hashEntries,buildGitTree})",{});
const verify=vm.runInNewContext(read(recipe.checker)+"\nverifyProfileResidueSource",{});const r=verify(input,H);fs.writeFileSync(out,H.canon(r)+"\n");if(r.failed.length)process.exitCode=1;
