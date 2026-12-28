function deriveSeventhNativeResultCollector(input,G){
  const groups={publisher:[],workflow:[]};
  function edit(role,text,label,before,after){
    if(before===after||!before)throw Error("empty edit "+label);
    const positions=[];let at=0;while((at=text.indexOf(before,at))>=0){positions.push(at);at+=before.length;}
    if(!positions.length)throw Error("absent literal "+label);
    const out=text.split(before).join(after);
    groups[role].push({label,before,after,count:positions.length,positions_utf16:positions,before_source:G.textPin(text),after_source:G.textPin(out)});
    return out;
  }
  const c=input.config,a=c.archives;
  let p=input.baseline_publisher,w=input.baseline_workflow;
  p=edit("publisher",p,"documented_subject",'Preserve exact successful Sixth03 single-module native-result artifacts as immutable Git objects only.','Preserve exact successful Seventh SOURCE02 native02 artifacts as immutable Git objects only.');
  p=edit("publisher",p,"collector_namespace","e8-sixth03-carry624-native01-first-result-collector01","e8-seventh-carry625-native02-first-result-collector01");
  p=edit("publisher",p,"producer_run","ORIGINAL_RUN = 52173257909","ORIGINAL_RUN = "+c.producer.run);
  p=edit("publisher",p,"producer_job","ORIGINAL_JOB = 161333094714","ORIGINAL_JOB = "+c.producer.job);
  p=edit("publisher",p,"producer_head",'ORIGINAL_HEAD = "0dee579d163d21e6ef60b6fa015dbfbff981211e"','ORIGINAL_HEAD = "'+c.producer.head+'"');
  const oldExpected='EXPECTED = {\n    18002476681: (359, "c654780baa61b6c63a787edd8159c42eae642e5698c84ecf4eb15d3f65f313e5", "original_upload_receipt"),\n    18002532410: (114386171, "ceaebf6ed36ae9a4f719fc717b3faec4ca4929eaa5d34eaec306eca669f9f0aa", "original_output"),\n}';
  const newExpected='EXPECTED = {\n'+a.map(x=>'    '+x.id+': ('+x.bytes+', "'+x.sha256+'", "'+x.label+'"),').join('\n')+'\n}';
  p=edit("publisher",p,"exact_archive_tuple",oldExpected,newExpected);
  p=edit("publisher",p,"immutable_output_prefix",'PREFIX = "reports/research/EightSixth03Carry624Native01/52173257909"','PREFIX = "'+c.output_prefix+'"');
  p=edit("publisher",p,"producer_branch_guard",'assert original["head_branch"] == "research/e8-hosted-sixth03-carry624-01"','assert original["head_branch"] == "'+c.producer.branch+'"');
  p=edit("publisher",p,"producer_workflow_guard",'assert original["path"] == ".github/workflows/research-e8-hosted-sixth03-carry624-01.yml"','assert original["path"] == "'+c.producer.workflow+'"');
  const pp=G.textPin(p);
  w=edit("workflow",w,"documented_subject","E8 immutable original successful Sixth03 single-module native result publication","E8 immutable original successful Seventh SOURCE02 native02 result publication");
  w=edit("workflow",w,"collector_namespace","e8-sixth03-carry624-native01-first-result-collector01","e8-seventh-carry625-native02-first-result-collector01");
  w=edit("workflow",w,"publisher_directory","e8_sixth03_carry624_native01_first_result_collector01_v1","e8_seventh_carry625_native02_first_result_collector01_v1");
  w=edit("workflow",w,"publisher_byte_guard","assert p.stat().st_size == 15176","assert p.stat().st_size == "+pp.bytes);
  w=edit("workflow",w,"publisher_digest_guard","e51b01e4c36eff5f37dfa175a22b3e9d200ac44b81e06173471b2aab6fb80e79",pp.sha256);
  return {publisher:p,workflow:w,pins:{publisher:pp,workflow:G.textPin(w)},groups};
}
