"use strict";
const fs=require("fs"),path=require("path"),vm=require("vm");
const [root,out]=process.argv.slice(2);
if(!root||!out)throw new Error("Usage: node REPRODUCE_DATA.cjs PACKET REPORT.json");
const read=p=>fs.readFileSync(path.join(root,p),"utf8");
const recipe=JSON.parse(read("DATA_INPUT_RECIPE.json")),scope={};vm.createContext(scope);
vm.runInContext(read(recipe.hash_helpers)+"\nglobalThis.H={fingerprint,canon};",scope);
const files={};for(const row of recipe.ordered_inputs){const body=read(row.file),got=scope.H.fingerprint(body);
  for(const k of ["bytes","sha256","git_blob_sha1","mode"])if(got[k]!==row[k])throw new Error(row.file+" "+k);files[row.file]=body;}
vm.runInContext(read(recipe.checker)+"\nglobalThis.verify=verifyCase60Compatibility;",scope);
const report=scope.verify(files,scope.H),text=JSON.stringify(report,null,2)+"\n";
fs.writeFileSync(out,text);
if(text!==read(recipe.output))throw new Error("Complete DATA report differs");
process.stdout.write(JSON.stringify({status:report.status,check_count:report.check_count,failed:report.failed,whole_report_equal:true})+"\n");
if(report.failed)process.exitCode=1;
