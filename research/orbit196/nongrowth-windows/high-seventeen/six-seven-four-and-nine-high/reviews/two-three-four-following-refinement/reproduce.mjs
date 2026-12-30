import fs from "node:fs";
const root=process.argv[2]||".";
const code=fs.readFileSync(root+"/check_review.js","utf8");
const input=JSON.parse(fs.readFileSync(root+"/REVIEW_INPUTS.json","utf8"));
const expected=fs.readFileSync(root+"/INDEPENDENT_REVIEW.json","utf8");
const actual=new Function("input",code)(input);
if(actual!==expected)throw new Error("whole independent report mismatch");
process.stdout.write(JSON.stringify({whole_report_identical:true,checks:JSON.parse(actual).checks,findings:JSON.parse(actual).findings})+"\n");
