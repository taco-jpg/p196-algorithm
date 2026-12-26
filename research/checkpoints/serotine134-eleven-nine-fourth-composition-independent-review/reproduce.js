// Static text/API checks only; no provider, native, intake, binary or network execution.
const fs=require("fs"),path=require("path"),read=n=>fs.readFileSync(path.join(__dirname,n),"utf8");
const D=Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H=Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const check=Function(read("verify_composition.js")+";return reviewFourthComposition;")();
const result=check(JSON.parse(read("REVIEW_INPUTS.json")),H);
process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.checks_failed)process.exitCode=1;
