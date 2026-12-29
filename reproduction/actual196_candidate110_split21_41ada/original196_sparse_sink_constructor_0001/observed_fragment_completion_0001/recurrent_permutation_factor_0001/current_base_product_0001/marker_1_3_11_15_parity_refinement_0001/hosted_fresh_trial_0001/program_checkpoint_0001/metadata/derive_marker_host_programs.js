function deriveMarkerHostPrograms(donor, constructor, H) {
  "use strict";
  const swaps=[
    ["Symbol13Or14Parity","Marker1_3_11_15Parity"],
    ["symbol13Or14Parity","marker1_3_11_15Parity"],
    ["symbol13_or14_parity","marker_1_3_11_15_parity"],
    ["symbol13-or14-parity","marker-1-3-11-15-parity"],
    ["SYMBOL13_OR14","MARKER_1_3_11_15"],
    ["symbol13-or14 parity","marker1-3-11-15 parity"]
  ];
  const order=["transport/cohort_common.py","transport/product_archive_parts.py","hosted_controls.py","source/startup_preflight.mjs","source/run_fresh_trial_once.mjs","run_hosted.py","transport/run_custody.py","owned_result_reader/observe_pointer.js","owned_result_reader/read_manifest.js","workflow.yml.template"];
  const output={},rows=[],pinChanges=[];
  const equalPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  for(const path of order){
    const before=donor[path];if(typeof before!=="string")throw Error("Missing donor "+path);
    let current=before;const operations=[];
    const edit=(from,to)=>{
      if(from===to)return;
      const positions=[];for(let p=0;;){const at=current.indexOf(from,p);if(at<0)break;positions.push(at);p=at+from.length;}
      if(!positions.length)return;
      const beforePin=H.describe(current);
      current=current.split(from).join(to);
      operations.push({from,to,occurrences:positions.length,before_utf16_positions:positions,before:beforePin,after:H.describe(current)});
    };
    for(const [a,b] of swaps)edit(a,b);
    for(const c of pinChanges){edit(c.before.sha256,c.after.sha256);edit(c.before.git_blob,c.after.git_blob);}
    let inverse=current;
    for(const op of operations.slice().reverse()){
      const positions=op.before_utf16_positions.map((p,i)=>p+i*(op.to.length-op.from.length));
      for(let i=positions.length-1;i>=0;i--){const p=positions[i];if(inverse.slice(p,p+op.to.length)!==op.to)throw Error("Inverse span "+path);inverse=inverse.slice(0,p)+op.from+inverse.slice(p+op.to.length);}
      if(!equalPin(H.describe(inverse),op.before))throw Error("Inverse intermediate "+path);
    }
    if(inverse!==before)throw Error("Inverse whole "+path);
    const b=H.describe(before),a=H.describe(current);
    rows.push({path,donor:b,current:a,changed:current!==before,operations,forward_exact:true,inverse_exact:true});
    output[path]=current;pinChanges.push({path,before:b,after:a});
  }
  output["source/marker_1_3_11_15_parity_product.mjs"]=constructor;
  return {output,rows,pinChanges,swaps,programs:rows.length,literal_edits:rows.reduce((n,r)=>n+r.operations.length,0),literal_substitutions:rows.reduce((n,r)=>n+r.operations.reduce((t,o)=>t+o.occurrences,0),0),source_only:true,subject_calls:0};
}
