export function reproduce(files){
 const moduleOf=s=>{const m={exports:{}};new Function("module",s)(m);return m.exports;};
 const H=moduleOf(files["hash_runtime.cjs"]).H;
 const M=JSON.parse(files["INPUTS.json"]);
 const refs=files.references||{};
 const inputChecks=[];
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const p of M.references){const t=refs[p.id];const h=typeof t==="string"?H(t):null;
  inputChecks.push({name:"complete ordinary input "+p.id,pass:!!h&&["bytes","sha256","git_blob"].every(k=>h[k]===p[k])});}
 const metadataText=files["ACTUAL_METADATA.json"],mh=H(metadataText);
 inputChecks.push({name:"complete actual metadata",pass:["bytes","sha256","git_blob"].every(k=>mh[k]===M.metadata_pin[k])});
 if(inputChecks.some(x=>!x.pass))return {passed:inputChecks.filter(x=>x.pass).length,failed:inputChecks.filter(x=>!x.pass).length,checks:inputChecks};
 const metadata=JSON.parse(metadataText);
 function resolve(x){
  if(Array.isArray(x))return x.map(resolve);
  if(x&&typeof x==="object"){
   if(x.__ordinary_text)return {...x.metadata,content:refs[x.__ordinary_text]};
   if(x.__metadata_file)return metadata;
   return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,resolve(v)]));
  }return x;
 }
 const I=resolve(M.input_template),R=JSON.parse(files["CONTROL_REVIEW.json"]);
 const current=moduleOf(files["check_current.cjs"]).run(I,H);
 const contract=moduleOf(files["check_report.cjs"]).run(R,I,H,M);
 const replayChecks=[
  {name:"returned current results equal saved current checks",pass:equal(current,JSON.parse(files["CURRENT_CHECKS.json"]))},
  {name:"returned report contract equals saved checks",pass:equal(contract,JSON.parse(files["REPORT_CONTRACT_CHECKS.json"]))}
 ];
 const checks=[...inputChecks,...current.checks,...contract.checks,...replayChecks];
 return {schema:"p196-current-control-returned-reproduction-v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
  current:{passed:current.passed,failed:current.failed},report_contract:{passed:contract.passed,failed:contract.failed},
  input_pin_checks:inputChecks.length,comparison_checks:replayChecks.length,original_invocations:0,parser_invocations:0,native_invocations:0,checks};
}
// CLI_ONLY
if(process.argv[1]&&import.meta.url===new URL("file://"+process.argv[1]).href){
 const fs=await import("node:fs/promises"),path=await import("node:path");
 const root=path.dirname(process.argv[1]),refDir=process.argv[2];
 if(!refDir)throw new Error("Supply a directory containing complete immutable ordinary input files R001.txt etc.");
 const names=["hash_runtime.cjs","INPUTS.json","ACTUAL_METADATA.json","CONTROL_REVIEW.json","check_current.cjs","check_report.cjs","CURRENT_CHECKS.json","REPORT_CONTRACT_CHECKS.json"];
 const files=Object.fromEntries(await Promise.all(names.map(async n=>[n,await fs.readFile(path.join(root,n),"utf8")])));
 const M=JSON.parse(files["INPUTS.json"]);
 files.references=Object.fromEntries(await Promise.all(M.references.map(async p=>[p.id,await fs.readFile(path.join(refDir,p.id+".txt"),"utf8")])));
 const result=reproduce(files);process.stdout.write(JSON.stringify(result,null,2)+"\n");if(result.failed)process.exitCode=1;
}
