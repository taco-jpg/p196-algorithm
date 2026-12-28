const fs=require("node:fs"),path=require("node:path"),base=__dirname;
const read=p=>fs.readFileSync(path.join(base,p),"utf8");
const buildInput=JSON.parse(read("BUILD_INPUT.json"));
const built=new Function("input",read("BUILD.js"))(buildInput);
const H=new Function(buildInput.engine+"return H;")();
for(const [kind,p] of [["source","MatchedEightFutureObstruction.lean"],["audit","ImportedAudit.lean"]]){
 if(read(p)!==built[kind])throw Error(kind+" literal reproduction differs");
}
const author=new Function("input",read("AUTHOR_CHECK.js"))(JSON.parse(read("AUTHOR_INPUT.json")));
const saved=JSON.parse(read("AUTHOR_REPORT.json"));
if(JSON.stringify(author)!==JSON.stringify(saved))throw Error("author report differs");
const linear=new Function("input",read("LINEAR_CHECK.js"))(JSON.parse(read("LINEAR_INPUT.json")));
if(JSON.stringify(linear)!==JSON.stringify(JSON.parse(read("LINEAR_REPORT.json"))))throw Error("linear report differs");
console.log(JSON.stringify({status:author.status,source:H.textPin(built.source),audit:H.textPin(built.audit),checks:author.check_count,native_calls:0}));
