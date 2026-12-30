const fs=require("fs"),assert=require("assert");
const read=p=>fs.readFileSync(p,"utf8"),json=p=>JSON.parse(read(p));
const build=Function(read("BUILD.js")+"return buildSevenFourCorridor;")();
const out=build(json("BUILD_INPUT.json"));
assert.strictEqual(out.source,read("SevenFourFollowingCorridor.lean"));
assert.strictEqual(out.audit,read("SevenFourFollowingCorridorAudit.lean"));
assert.deepStrictEqual(out.metadata,json("METADATA.json"));
const check=Function(read("AUTHOR.js")+"return checkSevenFourCorridor;")();
assert.deepStrictEqual(check(json("AUTHOR_INPUT.json")),json("AUTHOR_REPORT.json"));
if(process.argv.includes("--linear")){
 const linear=Function(read("LINEAR_RUNNER.js")+"return runLinearAuthor;")();
 assert.deepStrictEqual(linear(json("LINEAR_INPUT.json")),json("LINEAR_REPORT.json"));
}
console.log("PASS source reproduction; native Lean compilation remains a separate required gate.");
