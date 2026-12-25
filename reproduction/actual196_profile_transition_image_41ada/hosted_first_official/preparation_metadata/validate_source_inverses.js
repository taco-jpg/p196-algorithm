function checkImageHostedDerivatives(rows, sha256Text) {
  let checks=0; const results=[];
  function need(ok, message){if(!ok) throw new Error(message);checks++;}
  for(const row of rows){
    let forward=row.parent;
    for(const [i,e] of row.edits.entries()){
      need(sha256Text(forward).sha256===e.before_sha256,row.name+" before "+i);
      const positions=[];let at=0;
      while(true){const p=forward.indexOf(e.old,at);if(p<0)break;positions.push(p);at=p+e.old.length;}
      need(positions.length===e.count&&JSON.stringify(positions)===JSON.stringify(e.positions),row.name+" occurrences "+i);
      for(const p of positions.slice().reverse())forward=forward.slice(0,p)+e.new+forward.slice(p+e.old.length);
      need(sha256Text(forward).sha256===e.after_sha256,row.name+" after "+i);
    }
    need(forward===row.source,row.name+" forward");
    let reverse=row.source;
    for(let i=row.edits.length-1;i>=0;i--){const e=row.edits[i];
      need(sha256Text(reverse).sha256===e.after_sha256,row.name+" inverse after "+i);
      for(const p of e.result_positions.slice().reverse()){
        need(reverse.slice(p,p+e.new.length)===e.new,row.name+" inverse occurrence "+i);
        reverse=reverse.slice(0,p)+e.old+reverse.slice(p+e.new.length);
      }
      need(sha256Text(reverse).sha256===e.before_sha256,row.name+" inverse before "+i);
    }
    need(reverse===row.parent,row.name+" inverse");
    results.push({name:row.name,operations:row.edits.length,replacements:row.edits.reduce((a,e)=>a+e.count,0),parent_sha256:sha256Text(row.parent).sha256,result_sha256:sha256Text(row.source).sha256,exact_forward:true,exact_inverse:true});
  }
  return {schema:"p196-image-hosted-source-inverse-readback-v1",status:"PASS_SOURCE_TEXT_ONLY",check_count:checks,results,subject_program_calls:0,freezer_calls:0,compiler_calls:0,checker_calls:0,proof_calls:0};
}
