function deriveControls(baselineSource, baselineWorkflow, config, textPin) {
  const sourceGroups=[],workflowGroups=[];
  function apply(text,groups,id,before,after,expectedCount) {
    const count=text.split(before).length-1;
    if(count!==expectedCount)throw Error(id+" occurrence count "+count);
    const oldPositions=[];let cursor=0;
    while((cursor=text.indexOf(before,cursor))>=0){oldPositions.push(cursor);cursor+=before.length;}
    const next=text.split(before).join(after);
    const newPositions=[];cursor=0;
    while((cursor=next.indexOf(after,cursor))>=0){newPositions.push(cursor);cursor+=after.length;}
    if(newPositions.length!==expectedCount)throw Error(id+" inverse count");
    groups.push({id,before,after,count,old_positions_utf16:oldPositions,new_positions_utf16:newPositions,whole_before:textPin(text),whole_after:textPin(next)});
    return next;
  }
  let s=baselineSource;
  s=apply(s,sourceGroups,"publisher_description",'"""Preserve exact successful Sixth03 single-module native-result artifacts as immutable Git objects only."""','"""Preserve exact successful PrefixClock single-module native-result artifacts as immutable Git objects only."""',1);
  s=apply(s,sourceGroups,"publisher_branch_workflow_and_temp","e8-sixth03-carry624-native01-first-result-collector01",config.slug,3);
  s=apply(s,sourceGroups,"original_run","ORIGINAL_RUN = 52173257909","ORIGINAL_RUN = "+config.producer.run,1);
  s=apply(s,sourceGroups,"original_job","ORIGINAL_JOB = 161333094714","ORIGINAL_JOB = "+config.producer.job,1);
  s=apply(s,sourceGroups,"original_head",'ORIGINAL_HEAD = "0dee579d163d21e6ef60b6fa015dbfbff981211e"','ORIGINAL_HEAD = "'+config.producer.head+'"',1);
  const oldExpected='EXPECTED = {\n    18002476681: (359, "c654780baa61b6c63a787edd8159c42eae642e5698c84ecf4eb15d3f65f313e5", "original_upload_receipt"),\n    18002532410: (114386171, "ceaebf6ed36ae9a4f719fc717b3faec4ca4929eaa5d34eaec306eca669f9f0aa", "original_output"),\n}';
  const newExpected="EXPECTED = {\n"+config.acquisition_order.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
  s=apply(s,sourceGroups,"exact_two_original_artifacts",oldExpected,newExpected,1);
  s=apply(s,sourceGroups,"exact_output_prefix",'PREFIX = "reports/research/EightSixth03Carry624Native01/52173257909"','PREFIX = "'+config.original_prefix+'"',1);
  s=apply(s,sourceGroups,"original_producer_branch",'assert original["head_branch"] == "research/e8-hosted-sixth03-carry624-01"','assert original["head_branch"] == "'+config.producer.branch+'"',1);
  s=apply(s,sourceGroups,"original_producer_workflow",'assert original["path"] == ".github/workflows/research-e8-hosted-sixth03-carry624-01.yml"','assert original["path"] == "'+config.producer.workflow+'"',1);
  s=apply(s,sourceGroups,"explicit_receipt_first_order","        for aid in sorted(EXPECTED):","        for aid in ("+config.acquisition_order.map(a=>a.id).join(", ")+"):",1);
  const currentSourcePin=textPin(s);
  let w=baselineWorkflow;
  w=apply(w,workflowGroups,"workflow_description","name: E8 immutable original successful Sixth03 single-module native result publication","name: E8 immutable original successful PrefixClock single-module native result publication",1);
  w=apply(w,workflowGroups,"collector_identity","e8-sixth03-carry624-native01-first-result-collector01",config.slug,8);
  w=apply(w,workflowGroups,"publisher_checkout_path","e8_sixth03_carry624_native01_first_result_collector01_v1","e8_prefix_clock_crop623_native01_first_result_collector01_v1",4);
  w=apply(w,workflowGroups,"publisher_byte_binding","assert p.stat().st_size == 15176","assert p.stat().st_size == "+currentSourcePin.bytes,1);
  w=apply(w,workflowGroups,"publisher_sha_binding","e51b01e4c36eff5f37dfa175a22b3e9d200ac44b81e06173471b2aab6fb80e79",currentSourcePin.sha256,1);
  function undo(text,groups){let t=text;for(const g of [...groups].reverse()){if(t.split(g.after).length-1!==g.count)throw Error("Inverse "+g.id);t=t.split(g.after).join(g.before);}return t;}
  if(undo(s,sourceGroups)!==baselineSource||undo(w,workflowGroups)!==baselineWorkflow)throw Error("Whole reverse restoration");
  return {source:s,workflow:w,source_pin:currentSourcePin,workflow_pin:textPin(w),source_groups:sourceGroups,workflow_groups:workflowGroups,reverse_source_exact:true,reverse_workflow_exact:true};
}
