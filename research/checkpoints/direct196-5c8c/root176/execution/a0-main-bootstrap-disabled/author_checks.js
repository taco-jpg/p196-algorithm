return function(I,H) {
 const checks=[];const check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const compare=I.git.compare,rows=I.tree_rows,commit=I.git.commit;
 check("exact candidate tree",commit.tree.sha===I.candidate_tree);
 check("exact sole observed-main parent",JSON.stringify(commit.parents.map(x=>x.sha))===JSON.stringify([I.base]));
 check("exact ahead one-commit comparison",compare.status==="ahead"&&compare.total_commits===1&&compare.ahead_by===1&&compare.behind_by===0);
 check("exact31 changed files",compare.files.length===31);
 for(const row of rows){const f=compare.files.find(x=>x.filename===row.path);check("actual path/blob "+row.path,!!f&&f.status==="added"&&f.sha===row.sha);}
 check("native activation path absent",!rows.some(x=>x.path.endsWith("/ACTIVATION.json")));
 check("all modes ordinary text",rows.every(x=>x.mode==="100644"));
 const conf=JSON.parse(I.files["ACTIVATION.disabled.json.txt"].raw);
 check("actor and task absent",conf.enabled===false&&conf.task===null&&conf.approved_task_id===null&&conf.required_actor.owner===null&&conf.required_actor.agentNumber===null);
 check("authentic receipt and owner review absent",conf.claim_receipt_pin===null&&conf.owner_task_review_pin===null);
 check("fresh bootstrap peer pending",conf.bootstrap_review_pin===null);
 check("runner hash unchanged",conf.approved_runner_sha256===H.pin(I.original.runner.raw).sha256);
 check("workflow digest exact",conf.approved_workflow_sha256===H.pin(I.files["p196-direct196-a0-core124.yml.txt"].raw).sha256);
 check("four actions unchanged",JSON.stringify(conf.required_leaf_actions)===JSON.stringify(JSON.parse(I.original.config.raw).required_leaf_actions));
 check("resource limits unchanged",JSON.stringify(conf.limits)===JSON.stringify(JSON.parse(I.original.config.raw).limits));
 return {schema:"p196.a0.main-bootstrap.author-static-checks.v1",status:"PASS",passed:checks.length,failed:0,checks,native_actions:0,ref_actions:0,task_claims:0};
};
