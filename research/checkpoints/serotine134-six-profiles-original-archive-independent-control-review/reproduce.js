// Static text, hash and exact-delta checks only. No candidate program, network, archive, native or intake invocation.
const fs=require("fs"),path=require("path"),root=__dirname;
const read=n=>fs.readFileSync(path.join(root,n),"utf8");
const D=Function(read("DIGESTS.js")+";return makeStreamingDigests();")();
const H=Function("D",read("HASH_TEXT.js")+";return hashText;")(D);
const regions=Function(read("PYTHON_REGIONS.js")+";return pythonRegions;")();
const verify=Function(read("verify_archive_controls.js")+";return verifySixProfilesArchive;")();
const result=verify(JSON.parse(read("REVIEW_INPUTS.json")),H,regions);
process.stdout.write(JSON.stringify(result,null,2)+"\n");
if(result.checks_failed)process.exitCode=1;
