import fs from "node:fs";
const root=process.argv[2]||".";
const code=fs.readFileSync(root+"/build_packet.js","utf8");
const input=JSON.parse(fs.readFileSync(root+"/BUILD_INPUTS.json","utf8"));
const result=new Function("input",code)(input);
const names={source:"ThreeGrowingSixSixteenSevenFollowing.lean.txt",audit:"ImportedAudit.lean.txt",metadata:"ENDPOINTS.json",data:"LOCAL_BALANCES.json",provenance:"PROVENANCE.json",report:"AUTHOR_REPORT.json"};
for(const [key,name]of Object.entries(names)){
 const expected=fs.readFileSync(root+"/"+name,"utf8");
 if(result[key]!==expected)throw new Error("whole output mismatch: "+name);
}
process.stdout.write(JSON.stringify({whole_outputs_identical:true,checks:JSON.parse(result.report).checks,findings:JSON.parse(result.report).findings})+"\n");
