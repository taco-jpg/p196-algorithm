const fs=require("fs"),path=require("path");
const base=process.argv[2]||__dirname,read=p=>fs.readFileSync(path.join(base,p),"utf8");
const m=JSON.parse(read("INPUT_PARTS.json"));
const input=JSON.parse(m.parts.sort((a,b)=>a.order-b.order).map(x=>read(x.path)).join(""));
const report=new Function("input",read("review.js")+";return review(input);")(input);
const out=JSON.stringify(report,null,2);
if(out!==read("REPORT.json"))throw Error("Selected report mismatch");
process.stdout.write(out);
