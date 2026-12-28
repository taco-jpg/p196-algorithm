(function(c,baseP,baseW,currentP,currentW,generated,G){
 const checks=[];const check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
 check("reproduction publisher exact",generated.publisher===currentP);
 check("reproduction workflow exact",generated.workflow===currentW);
 check("entire publisher inverse exact",generated.inverse_publisher===baseP);
 check("entire workflow inverse exact",generated.inverse_workflow===baseW);
 check("current publisher pin",G.textPin(currentP).git_blob===generated.publisher_pin.git_blob);
 check("current workflow pin",G.textPin(currentW).git_blob===generated.workflow_pin.git_blob);
 check("exact successful source producer",currentP.includes('ORIGINAL_RUN = '+c.producer.run)&&currentP.includes('ORIGINAL_JOB = '+c.producer.job)&&currentP.includes('ORIGINAL_HEAD = "'+c.producer.commit+'"'));
 check("receipt acquired before original output",currentP.includes('for aid in ('+c.originals[0].id+', '+c.originals[1].id+'):'));
 for(const a of c.originals){check("artifact identity "+a.id,currentP.includes(a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'")'));check("artifact metadata provenance "+a.id,a.name.includes(String(c.producer.run)));}
 check("branch exact",currentP.includes('BRANCH = "'+c.branch+'"')&&currentW.includes('branches: ['+c.branch+']'));
 check("workflow exact",currentP.includes('WORKFLOW = "'+c.workflow+'"'));
 check("producer branch exact",currentP.includes('original["head_branch"] == "'+c.producer.branch+'"'));
 check("producer workflow exact",currentP.includes('original["path"] == "'+c.producer.workflow+'"'));
 check("producer success required",currentP.includes('original["status"] == "completed" and original["conclusion"] == "success"'));
 check("run attempt exactly one",currentP.includes('original["run_attempt"] == 1')&&currentP.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 check("never repeat collector",currentP.includes('prior["total_count"] == len(prior["workflow_runs"]) == 1'));
 check("raw ZIP retained before expansion",currentP.indexOf('OPAQUE_ORIGINAL_ARCHIVE_PRESERVED')<currentP.indexOf('with zipfile.ZipFile'));
 check("raw directory retained before unchanged expansion guards",currentP.indexOf('generated_original_archive_directory_observation')<currentP.indexOf('assert 0 < len(infos) <= 10000'));
 check("unchanged CPU/memory/wall",currentP.includes('(600, 600)')&&currentP.includes('(1024**3, 1024**3)')&&currentP.includes('ITIMER_REAL, 1200')&&currentW.includes('1260s python3'));
 check("unchanged ZIP expansion caps",currentP.includes('MAX_EXPANDED = 512 * 1024**2')&&currentP.includes('MAX_MEMBER = 64 * 1024**2'));
 check("no symlink/traversal/encrypted members",currentP.includes('kind in (0, stat.S_IFREG, stat.S_IFDIR)')&&currentP.includes('".." not in rel.parts')&&currentP.includes('not info.flag_bits & 1'));
 check("writes only immutable blob/tree objects",currentP.includes('assert path in ("/git/blobs", "/git/trees")'));
 check("zero proof/intake/helper/commit/ref actions required",currentW.includes("r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0"));
 check("publisher hash bound by workflow",currentW.includes(generated.publisher_pin.sha256)&&currentW.includes('p.stat().st_size == '+generated.publisher_pin.bytes));
 check("current full source remains uncompiled",c.actual_source_freeze===null&&c.native_result===null);
 check("originals unrequested",c.originals_status==="UNREQUESTED_ROOT_EXCLUSIVE");
 return {schema:"p196.e8.fifth02-source-collector-author-static.v1",status:"PASS",checks,check_count:checks.length,scope:"metadata-only original source preservation",genuine_peer_review:false};
})