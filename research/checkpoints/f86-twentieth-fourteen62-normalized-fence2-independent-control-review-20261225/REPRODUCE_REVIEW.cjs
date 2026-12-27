"use strict";
const fs=require("node:fs"),path=require("node:path"),vm=require("node:vm");
const root=process.argv[2],output=process.argv[3];if(!root||!output)throw Error("Usage: node REPRODUCE_REVIEW.cjs REVIEW_ROOT OUTPUT_JSON");
const read=p=>fs.readFileSync(path.join(root,p),"utf8"),json=p=>JSON.parse(read(p)),r=json("INPUT_RECIPE.json");
const H=vm.runInNewContext(read(r.hash_helpers)+"\n({fingerprint,canon,utf8,sha1bytes,sha256bytes,buildGitTree,hashEntries})"),evidence=json(r.evidence.anchors);evidence.tree=json(r.evidence.current_tree);evidence.prior_tree=json(r.evidence.prior_tree);
const take=(prefix,paths)=>Object.fromEntries(paths.map(p=>[p,read(prefix+"/"+p)])),prior_review_text=read("prior/INDEPENDENT_CONTROL_REVIEW.json");
const input={current:take("current",r.current),prior:take("prior",r.prior),context:take("context",r.context),references:take("references",r.references),prior_context:json("prior/CURRENT_ORIGINAL_CONTEXT.json"),prior_review:JSON.parse(prior_review_text),prior_review_text,prior_readback:json("prior/SOURCE_READBACK.json"),evidence};
const verify=vm.runInNewContext(read(r.checker)+"\nverifyNormalizedFourteen62Fence2"),report=verify(input,H);fs.writeFileSync(output,JSON.stringify(report,null,2)+"\n");if(report.failed.length)process.exitCode=1;
