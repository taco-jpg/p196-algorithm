
function buildOffsetPairSupportFiles(baseline,facts,targets){
 const B=x=>typeof x==="string"?x:x.content,changes=[];
 function R(path,raw,a,b,count=1){if(a===b||raw.split(a).length-1!==count)throw Error("Exact support replacement "+path+" "+a.slice(0,60));changes.push({path,from:a,to:b,count});return raw.split(a).join(b);}
 let workflow=B(baseline.files["workflow.template.yml"]);
 for(const [a,b]of [
 ["Serotine91 Zero Following Three Reviewed Modules","Serotine91 Offset Seven And E17 Wrap Two Reviewed Modules"],
 ["research/serotine91-zero-following-three-verify-20261224",facts.branch],
 [baseline.directory,facts.directory],
 [".github/workflows/serotine91-zero-following-three.yml",facts.workflow_path],
 ["serotine91-zero-following-three","serotine91-offset-seven-wrap-two"],
 ["r91-zero-following-three",facts.temp_prefix],
 ["prepare_zero_following.py",facts.preparer],
 ["zero_following_three_gate.py",facts.driver],
 ["Validate exact Foundation and RepeatZero receipts then prepare three new targets with four full endpoints","Validate exact Foundation RepeatZero and Incoming receipts then prepare two new full1 targets"],
 ["Compile three new targets replay each same object and audit each complete endpoint","Compile two new targets replay each same object and audit both complete endpoints"]
 ])workflow=R("workflow.template.yml",workflow,a,b,workflow.split(a).length-1);
 let exporter=B(baseline.files["export_console_evidence.py"]);
 const match=exporter.match(/ALLOWLIST = \(\n([\s\S]*?)\n\)/);if(!match)throw Error("Literal exporter allowlist missing");
 const oldRows=[...match[1].matchAll(/^    \("([^"]+)", (\d+)\),$/gm)].map(m=>[m[1],Number(m[2])]);
 if(oldRows.length!==62)throw Error("Original literal 62-member exporter scope differs");
 const oldTargets=JSON.parse(B(baseline.files["input.json"])).modules.map(x=>x.module.split(".").pop());
 const general=oldRows.filter(([path])=>!oldTargets.some(t=>path.includes(t)));
 const targetRows=[];
 for(let index=0;index<targets.length;index++){
  const short=targets[index].row.module.split(".").pop();
  for(const [path,limit]of oldRows.filter(([path])=>path.includes(oldTargets[0]))){
   let name=path.split(oldTargets[0]).join(short).replace("/modules/00-","/modules/"+String(index).padStart(2,"0")+"-");
   targetRows.push([name,limit]);
  }
 }
 const rows=[...general.slice(0,6),["r91-zero-following-three-prepare/packet/provenance/INCOMING_COPY_RECEIPT.json",131072],...general.slice(6,12),...targetRows,...general.slice(12)].map(([p,n])=>[p.split("r91-zero-following-three").join(facts.temp_prefix),n]);
 if(rows.length!==48||new Set(rows.map(x=>x[0])).size!==48)throw Error("Exact 48-member new evidence scope required");
 const newList="ALLOWLIST = (\n"+rows.map(([p,n])=>"    ("+JSON.stringify(p)+", "+n+"),").join("\n")+"\n)";
 exporter=R("export_console_evidence.py",exporter,match[0],newList);
 exporter=R("export_console_evidence.py",exporter,"Read only the literal three-new-module evidence allowlist and emit bounded exact bytes.","Read only the literal two-new-module evidence allowlist and emit bounded exact bytes.");
 exporter=R("export_console_evidence.py",exporter,"P196_R91_ZERO_FOLLOWING_THREE_BYTES_V1","P196_R91_OFFSET_SEVEN_WRAP_TWO_BYTES_V1");
 let outcome=B(baseline.files["save_job_outcomes.py"]);
 outcome=R("save_job_outcomes.py",outcome,"p196-zero-following-three-original-job-outcomes-v1","p196-offset-seven-wrap-two-original-job-outcomes-v1");
 return {workflow_template:workflow,exporter,outcome,allowlist:rows,changes};
}
