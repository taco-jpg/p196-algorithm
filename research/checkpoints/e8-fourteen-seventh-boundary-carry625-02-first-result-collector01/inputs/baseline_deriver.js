(function(input,G){
 const c=input.config,b=input.baseline,groups={publisher:[],workflow:[]};
 const ppin=G.textPin(b.publisher),wpin=G.textPin(b.workflow);
 if(ppin.git_blob!=="90a78faf317447cf865bfe870c74e661572b48cd"||wpin.git_blob!=="4462d74e04ea3d2e93848b85cfaf7498c2e22ce6")throw Error("Wrong executed baseline");
 if(!/^[a-z0-9_-]+$/.test(c.namespace)||!/^research\/[a-z0-9/_-]+$/.test(c.control_directory)||!/^reports\/research\/[A-Za-z0-9/_-]+$/.test(c.output_prefix))throw Error("Unsafe namespace");
 if(c.archives.length!==2||new Set(c.archives.map(a=>a.id)).size!==2||!c.archives.every(a=>Number.isSafeInteger(a.id)&&a.id>0&&Number.isSafeInteger(a.bytes)&&a.bytes>0&&/^[a-f0-9]{64}$/.test(a.sha256)))throw Error("Incomplete exact archives");
 if(c.archives[0].label!=="original_upload_receipt"||c.archives[1].label!=="original_output")throw Error("Receipt-first selection required");
 if(!Number.isSafeInteger(c.producer.run)||!Number.isSafeInteger(c.producer.job)||c.producer.attempt!==1||!/^[a-f0-9]{40}$/.test(c.producer.head)||!["success","failure"].includes(c.producer.conclusion))throw Error("Incomplete terminal producer");
 function edit(role,s,label,before,after){if(before===after)return s;const at=[];let i=-1;while((i=s.indexOf(before,i+1))>=0)at.push(i);if(!at.length)throw Error("Absent literal "+label);const out=s.split(before).join(after);groups[role].push({label,before,after,count:at.length,positions_utf16:at,before_source:G.textPin(s),after_source:G.textPin(out)});return out;}
 let p=b.publisher,w=b.workflow;
 p=edit("publisher",p,"subject_description","Preserve exact successful Seventh SOURCE02 native02 artifacts as immutable Git objects only.","Preserve exact "+c.subject+" artifacts as immutable Git objects only.");
 p=edit("publisher",p,"collector_identity","e8-seventh-carry625-native02-first-result-collector01",c.namespace);
 p=edit("publisher",p,"producer_run","ORIGINAL_RUN = 52311659576","ORIGINAL_RUN = "+c.producer.run);
 p=edit("publisher",p,"producer_job","ORIGINAL_JOB = 161783518394","ORIGINAL_JOB = "+c.producer.job);
 p=edit("publisher",p,"producer_head",'ORIGINAL_HEAD = "6943a54be7ce42ae67cb85a8715a9ad84e04de1d"','ORIGINAL_HEAD = "'+c.producer.head+'"');
 const oldExpected=b.publisher.match(/^EXPECTED = \{\n[\s\S]*?^\}/m)?.[0];if(!oldExpected)throw Error("Missing exact archive block");
 const expected="EXPECTED = {\n"+c.archives.map(a=>'    '+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 p=edit("publisher",p,"exact_original_archive_tuples",oldExpected,expected);
 p=edit("publisher",p,"immutable_original_prefix",'PREFIX = "reports/research/EightPhaseNineSeventhCarry625Native02/52311659576"','PREFIX = "'+c.output_prefix+'"');
 p=edit("publisher",p,"producer_branch",'assert original["head_branch"] == "research/e8-hosted-phase-nine-seventh-carry625-02"','assert original["head_branch"] == "'+c.producer.branch+'"');
 p=edit("publisher",p,"producer_workflow",'assert original["path"] == ".github/workflows/research-e8-hosted-phase-nine-seventh-carry625-02.yml"','assert original["path"] == "'+c.producer.workflow+'"');
 if(c.producer.conclusion==="failure"){p=edit("publisher",p,"exact_failed_producer", 'original["conclusion"] == "success"','original["conclusion"] == "failure"');p=edit("publisher",p,"exact_failed_original_job",'jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "failure"');}
 if(c.archives[0].id>c.archives[1].id)p=edit("publisher",p,"receipt_first_acquisition_only","for aid in sorted(EXPECTED):","for aid in ["+c.archives.map(a=>a.id).join(", ")+"]:");
 const current=G.textPin(p);
 w=edit("workflow",w,"subject_description","E8 immutable original successful Seventh SOURCE02 native02 result publication","E8 immutable original "+c.subject+" result publication");
 w=edit("workflow",w,"collector_identity","e8-seventh-carry625-native02-first-result-collector01",c.namespace);
 w=edit("workflow",w,"publisher_directory","research/ci/e8_seventh_carry625_native02_first_result_collector01_v1",c.control_directory);
 w=edit("workflow",w,"publisher_byte_guard","assert p.stat().st_size == 15197","assert p.stat().st_size == "+current.bytes);
 w=edit("workflow",w,"publisher_digest_guard","e1d855541878b35cb9c4dcc609b03d41253b84b2e3d777cc827abaecf0c29e5b",current.sha256);
 return {publisher:p,workflow:w,pins:{publisher:current,workflow:G.textPin(w)},groups,baseline:{publisher:ppin,workflow:wpin},acquisition_order:c.archives.map(a=>a.id)};
})
