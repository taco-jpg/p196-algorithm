function reviewRemaining16Source03ProgramBindings(input,H,G){
 const checks=[],ck=(label,value)=>{checks.push({label,pass:!!value});if(!value)throw Object.assign(Error(label),{checks});},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),programs=input.programs;
 ck("eight complete reviewed roles",Object.keys(programs).length===8);
 for(const [role,p]of Object.entries(programs)){for(const which of["baseline","current"]){const q=H(p[which].text);ck(role+" "+which+" full SHA/bytes",q.sha256===p[which].pin.sha256&&q.bytes===p[which].pin.bytes);ck(role+" "+which+" Git blob",G(p[which].text)===p[which].pin.blob);}ck(role+" delta exact current pin",eq(p.delta.body.current,p.current.pin));ck(role+" preserved first construction forward/inverse",p.delta.body.whole_forward_exact===true&&p.delta.body.whole_inverse_exact===true&&p.delta.body.consumer_invocations===0);ck(role+" exact region cardinality",p.delta.body.edits.length===p.delta.body.region_count);}
 ck("26 total identity/source hash regions",Object.values(programs).reduce((n,p)=>n+p.delta.body.region_count,0)===26);
 const wrapper=programs.wrapper,first=wrapper.baseline.text.indexOf("\ndef "),gate=programs.gate.current.text;
 ck("entire wrapper function suffix literal",first>=0&&wrapper.baseline.text.slice(first)===wrapper.current.text.slice(wrapper.current.text.indexOf("\ndef ")));
 ck("gate current source03 first target hash",gate.includes(input.source.current.sha256)&&!gate.includes(input.metadata.SOURCE_RECORDS.baseline.body.targets[0].source.sha256));
 for(const role of["publication_helper","selected_hosted_helper","selected_adjacent_helper"])ck("wrapper binds current "+role,wrapper.current.text.includes(programs[role].current.pin.sha256));
 ck("gate binds current publication helper",gate.includes(programs.publication_helper.current.pin.sha256));
 ck("current helper binds current inventory blob",programs.publication_helper.current.text.includes(input.metadata.SOURCE_INVENTORY.current.pin.blob));
 ck("literal current selected_count producer is16",/["']selected_count["']\s*:\s*16\b/.test(programs.publication_helper.current.text));
 ck("CPU1200 unchanged",input.limits.cpu_seconds===1200);ck("wall1210 unchanged",input.limits.wall_seconds===1210);ck("8GiB unchanged",input.limits.address_space_bytes===8589934592);ck("one thread unchanged",input.limits.threads===1);
 ck("projection19 already sealed and adopted",input.projection.checks.total===19&&input.projection.checks.passed===19);
 ck("all operative counts exact16/21/438/1056/1072/247/441/13",eq(input.counts,{targets:16,audits:21,accepted_modules:438,accepted_files:1056,staged_files:1072,accepted_project_dependencies:247,total_import_edges:441,toolchain_roots:13}));
 ck("source/API251 reused without replay",input.source.source_api_predicates_adopted===251);ck("all publication and native actions remain0",Object.values(input.operations).every(x=>x===0));
 return{schema:"P196_REMAINING16_SOURCE03_PROGRAM_BINDING_CHECKS_V1",status:"PASS",checks,total:checks.length,passed:checks.filter(x=>x.pass).length,adopted_projection_checks:19,adopted_baseline_program_checks:273,source_api_checks_adopted:251,prior_whole_forward_inverse_construction_repeated:false,consumer_invocations:0,source_execution:0};
}