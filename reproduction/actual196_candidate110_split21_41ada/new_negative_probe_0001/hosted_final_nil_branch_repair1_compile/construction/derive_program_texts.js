function deriveProgramTexts(state, donor, jobs, H) {
  const s=JSON.parse(JSON.stringify(state)), records=[];
  function put(path,raw){s.raw[path]=raw;s.files[path]={path,mode:"100644",...H.pinText(raw)};}
  for(const job of jobs){
    const original=donor[job.path];if(typeof original!=="string")throw Error("Missing donor "+job.path);
    let body=original;const operations=[];
    for(const edit of job.edits){
      if(edit.before===edit.after)continue;
      const offsets=[];let at=0;
      while((at=body.indexOf(edit.before,at))!==-1){offsets.push(at);at+=edit.before.length;}
      if(edit.expected!==null&&offsets.length!==edit.expected)throw Error(job.path+": "+edit.label+": expected "+edit.expected+", observed "+offsets.length);
      if(offsets.length===0)continue;
      const output_offsets=offsets.map((x,i)=>x+i*(edit.after.length-edit.before.length));
      body=body.split(edit.before).join(edit.after);
      operations.push({...edit,count:offsets.length,input_offsets:offsets,output_offsets});
    }
    let inverse=body;
    for(const op of [...operations].reverse())for(const at of [...op.output_offsets].reverse()){
      if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Inverse location "+job.path);
      inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);
    }
    if(inverse!==original)throw Error("Exact inverse "+job.path);
    put(job.path,body);
    const record={schema:"p196-NN22-final-nil-repair1-program-derivation-v1",path:job.path,donor_commit:s.config.donor.commit,donor_path:s.config.donor.prefix+"/"+job.path,donor:H.pinText(original),current:H.pinText(body),operations,operation_count:operations.length,substitution_count:operations.reduce((n,x)=>n+x.count,0),exact_forward:true,exact_inverse:true,program_invocations:0,source_only:true};
    put("derivations/"+job.path.replaceAll("/","__")+".json",JSON.stringify(record,null,2)+"\n");
    s.program_derivations.push(record);records.push(record);
  }
  return {state:s,records};
}
return {deriveProgramTexts};
