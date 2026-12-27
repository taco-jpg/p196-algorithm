function deriveCollector(baselineSource,baselineWorkflow,config,hashText){
 const sourceSteps=[
 ["source_description",'"""Preserve exact completed PhaseElevenCarrySixthSource04 source-preparation artifacts as immutable Git objects only."""','"""Preserve exact completed CropClockRepair02Source source-preparation artifacts as immutable Git objects only."""',1],
 ["collector_identity","e8-phase-eleven-carry-sixth-source04-first-source-collector",config.token,3],
 ["original_run","52020076086","52032784452",2],
 ["original_job","160842146564","160883014226",1],
 ["original_head","5d7153e90e4458afef99c8fa6ba3364a3030b2e4","1ea0899ffa720ddca629568b3cbd4427533a28d5",1],
 ["selected_artifact_pair",'EXPECTED = {\n    17940595730: (9609176, "eabfbcdd354c86377014475989e43ca2ca2d462a6de70fdfb1dd3dedc706e0a9", "original_output"),\n    17940207103: (492, "54173a7912484b78952b11f046bc4dc434b2a3515e5c8d4916b24c66af01c5c0", "original_upload_receipt"),\n}', 'EXPECTED = {\n    17945870386: (8133875, "9527cdd9225d9027f357d84a2cb78519e9175c25f56933d8d3e4fb008ac6e19e", "original_output"),\n    17945631090: (484, "01c619109e0caf38bc97f9a9fa2292415bbb51a7da0c22fe9a7ed8faf8a17b16", "original_upload_receipt"),\n}',1],
 ["output_prefix","reports/research/EightPhaseElevenCarrySixthSource04/52032784452",config.output_prefix,1],
 ["producer_identity","e8-phase-eleven-carry-sixth-source-prepare04","e8-cropclock-repair02-source-prepare01",2]];
 function apply(text,steps){const records=[];for(const[id,from,to,count]of steps){const actual=text.split(from).length-1;if(actual!==count)throw Error(id+" count "+actual);const before=hashText(text),positions=[];for(let at=text.indexOf(from);at>=0;at=text.indexOf(from,at+from.length))positions.push(at);const revised_positions=positions.map((at,i)=>at+i*(to.length-from.length));text=text.split(from).join(to);records.push({id,from,to,count,positions,revised_positions,before,after:hashText(text)});}return{text,records};}
 const s=apply(baselineSource,sourceSteps),sp=hashText(s.text),wfSteps=[
 ["workflow_title","PhaseElevenCarrySixthSource04","CropClockRepair02Source",1],
 ["workflow_branch","research/e8-phase-eleven-carry-sixth-source04-first-source-collector",config.branch,2],
 ["workflow_collector_identity","e8-phase-eleven-carry-sixth-source04-first-source-collector",config.token,5],
 ["workflow_control_directory","e8_phase_eleven_carry_sixth_source04_first_source_collector_v1","e8_cropclock_repair02_source_first_collector01_v1",4],
 ["source_byte_guard","assert p.stat().st_size == 13021","assert p.stat().st_size == "+sp.bytes,1],
 ["source_sha256_guard","adce30c4d610afd1e82f5cbb3a4be89efdd1d7d4ff58ed42ed96a681fc2646d1",sp.sha256,1]];
 const w=apply(baselineWorkflow,wfSteps);
 function inverse(text,records){for(const r of [...records].reverse()){for(const at of [...r.revised_positions].reverse()){if(text.slice(at,at+r.to.length)!==r.to)throw Error("inverse region "+r.id);text=text.slice(0,at)+r.from+text.slice(at+r.to.length);}}return text;}
 if(inverse(s.text,s.records)!==baselineSource||inverse(w.text,w.records)!==baselineWorkflow)throw Error("Whole inverse mismatch");
 return{source:s.text,workflow:w.text,inverse:{schema:"e8-cropclock-repair02-first-source-collector-exact-inverses-v1",coordinate_rule:"Sequential counted replacements with complete occurrence offsets; reverse groups and occurrence positions in descending order.",source:{original:hashText(baselineSource),revised:sp,groups:s.records,group_count:s.records.length},workflow:{original:hashText(baselineWorkflow),revised:hashText(w.text),groups:w.records,group_count:w.records.length},whole_forward_exact:true,whole_inverse_exact:true,algorithm_changes:0,limit_changes:0}};
}
