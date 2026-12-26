
function buildSeventeenPairSupport(base, facts) {
 const changes=[];
 function edit(path,text,from,to,count){
  const actual=text.split(from).length-1;
  if(count!==undefined&&actual!==count)throw Error(path+": count "+actual+" for "+from);
  if(actual===0)throw Error(path+": absent exact text "+from);
  const positions=[];for(let start=0;;){const i=text.indexOf(from,start);if(i<0)break;positions.push(i);start=i+from.length;}
  changes.push({path,from,to,count:actual,positions});
  return text.split(from).join(to);
 }
 let wf=base["workflow.template.yml"];
 wf=edit("workflow.template.yml",wf,"Serotine91 Offset Seven And E17 Wrap Two Reviewed Modules","Serotine91 Seventeen Nine Following Two Reviewed Modules",1);
 wf=edit("workflow.template.yml",wf,"offset-seven-wrap-two","seventeen-nine-following-two");
 wf=edit("workflow.template.yml",wf,"prepare_offset_pair.py","prepare_seventeen_nine_pair.py",1);
 wf=edit("workflow.template.yml",wf,"offset_seven_wrap_two_gate.py","seventeen_nine_following_two_gate.py",2);
 wf=edit("workflow.template.yml",wf,"Validate exact Foundation RepeatZero and Incoming receipts then prepare two new full1 targets","Validate exact Foundation RepeatZero and Incoming receipts then prepare full1 and full3 targets",1);
 wf=edit("workflow.template.yml",wf,"Compile two new targets replay each same object and audit both complete endpoints","Compile two new targets replay each same object and audit four complete endpoints",1);
 let ex=base["export_console_evidence.py"];
 ex=edit("export_console_evidence.py",ex,"P196_R91_OFFSET_SEVEN_WRAP_TWO_BYTES_V1","P196_R91_SEVENTEEN_NINE_FOLLOWING_TWO_BYTES_V1",1);
 ex=edit("export_console_evidence.py",ex,"r91-offset-seven-wrap-two","r91-seventeen-nine-following-two");
 ex=edit("export_console_evidence.py",ex,"ElevenFiveFourSeventeenNineIncoming","ElevenFiveFourSeventeenNineFollowing");
 ex=edit("export_console_evidence.py",ex,"ElevenFiveFourTenSevenIncoming","ElevenFiveFourSeventeenNineIncoming");
 let outcome=base["save_job_outcomes.py"];
 outcome=edit("save_job_outcomes.py",outcome,"p196-offset-seven-wrap-two-original-job-outcomes-v1","p196-seventeen-nine-following-two-original-job-outcomes-v1",1);
 return{workflow_template:wf,exporter:ex,outcome,changes,status:"DATA_ONLY_DRAFT_PENDING_EXACT_REPAIRED_SOURCES_AND_REVIEW"};
}
