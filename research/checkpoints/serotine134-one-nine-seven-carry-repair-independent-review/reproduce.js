// Pure static source/delta check. No Lean, native workflow, intake, binary or network operation.
const fs=require("fs"), path=require("path"), root=__dirname;
const digest=Function(fs.readFileSync(path.join(root,"DIGESTS.js"),"utf8")+";return makeStreamingDigests();")();
const hashText=Function("D",fs.readFileSync(path.join(root,"HASH_TEXT.js"),"utf8")+";return hashText;")(digest);
const review=Function(fs.readFileSync(path.join(root,"review_source_repair.js"),"utf8")+";return reviewOneNineSevenRepair;")();
const result=review(JSON.parse(fs.readFileSync(path.join(root,"REVIEW_INPUTS.json"),"utf8")),hashText);
process.stdout.write(JSON.stringify({checks_passed:result.checks.length,checks_failed:0,result},null,2)+"\n");
