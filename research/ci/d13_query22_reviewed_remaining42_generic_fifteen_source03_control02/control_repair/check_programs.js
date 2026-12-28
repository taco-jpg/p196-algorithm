function checkSource03Control02Programs(input,hash) {
 const checks=[]; const ck=(name,pass)=>checks.push({name,pass:!!pass});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const allowed=new Map();
 for(const k of ["package","branch","workflow_path","output_prefix","report_prefix","guard","copy_operation_id","adjacent_copy_operation_id"]) allowed.set(input.baseline_configuration[k],input.configuration[k]);
 for(const k of ["selected_hosted_helper","selected_adjacent_helper","publication_helper"]) allowed.set(input.programs[k].baseline.sha256,input.programs[k].source.sha256);
 let regions=0;
 for(const [k,p] of Object.entries(input.programs)){
  ck(k+":baseline identity",eq(hash(p.baseline_text),{sha256:p.baseline.sha256,bytes:p.baseline.bytes}));
  ck(k+":current identity",eq(hash(p.current_text),{sha256:p.source.sha256,bytes:p.source.bytes}));
  let forward=p.baseline_text;
  for(const [i,r] of p.delta.regions.entries()){ck(k+":region "+i+" before",forward.slice(r.index,r.index+r.before.length)===r.before);ck(k+":region "+i+" declared identity",allowed.get(r.before)===r.after);forward=forward.slice(0,r.index)+r.after+forward.slice(r.index+r.before.length);regions++;}
  ck(k+":full forward",forward===p.current_text);
  let reverse=p.current_text;
  for(const r of [...p.delta.regions].reverse()){if(reverse.slice(r.index,r.index+r.after.length)!==r.after)throw Error("Reverse region "+k);reverse=reverse.slice(0,r.index)+r.before+reverse.slice(r.index+r.after.length);}
  ck(k+":full inverse",reverse===p.baseline_text);
 }
 ck("eight programs",Object.keys(input.programs).length===8);
 ck("same42 records",eq(input.targets,input.baseline_targets)&&Object.keys(input.targets).length===42);
 ck("same42 order",input.target_order.length===42&&new Set(input.target_order).size===42);
 const selectors=Object.values(input.targets).reduce((n,t)=>n+(t.audit_names||t.audit_endpoints||t.endpoints||[]).length,0);
 ck("same72 selectors",selectors===72);
 ck("accepted1004 plus42 equals1046",input.accepted_file_count===1004&&input.expected_file_count===1046&&Object.keys(input.expected_files).length===1046);
 ck("expected file serialization",eq(hash(JSON.stringify(input.expected_files)),input.expected_files_hash));
 const required="PREPARED_NEW_TARGETS_ONLY_PENDING_STRICT_BUILD_REPLAY_AUDIT";
 ck("gate operative status literal preserved",input.programs.gate.current_text.includes("assert c['status'] == '"+required+"'"));
 ck("status-only intended repair",input.status_repair.operation?.value===required||input.status_repair.operation?.after===required);
 ck("all originals closed",input.closed_source03.counts.log===1&&input.closed_source03.counts.carrier===0&&input.closed_source03.counts.decode===0);
 ck("native acceptance zero",Array.isArray(input.closed_source03.accepted_targets)&&input.closed_source03.accepted_targets.length===0);
 ck("fresh guard differs",input.configuration.guard!==input.baseline_configuration.guard);
 ck("fresh branch differs",input.configuration.branch!==input.baseline_configuration.branch);
 ck("fresh parent is actual receipt",input.configuration.parent===input.closed_source03.receipt);
 ck("no operations invoked",Object.values(input.operations).every(x=>x===0));
 return {schema:"p196.remaining42-source03-control02-program-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAIL_SOURCE_ONLY",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,regions,selector_probe:selectors,executed_program_bodies:false,original_calls:0};
}
