return function buildTerminalSupplementalTransfer(H,predecessorText,closedText,intentText,producerRootText){
 const need=(x,m)=>{if(!x)throw Error(m);},copy=x=>JSON.parse(JSON.stringify(x));
 const same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]);
 const pinExpect=(raw,p,label)=>need(same(H.pin(raw),p),"Whole source input "+label);
 pinExpect(predecessorText,{git_blob:"0c2447d511dd8e568b2b11bb656b6470ff201b4f",bytes:2120747,sha256:"1e7cf08fea35a528ffa3f34e479fb539928a9c369eec057af054c5b1f3a2349d"},"accepted expected-head SOURCE");
 pinExpect(closedText,{git_blob:"efaafda2e7a6eedfbe9116d914abe5e2183e17cd",bytes:20962,sha256:"c8cf5b92fa583b943f4b2ab0fe4b1a4bd252c9d638427fa177215e5c19da4946"},"closed original intake");
 pinExpect(intentText,{git_blob:"2d734c1936ba57ac78260d7be6bfbda66544071c",bytes:1058,sha256:"c6bd19d235017f5aefa923181eefa18a4c4a2d85f5f9194519410654cf87eaab"},"closed first intent");
 pinExpect(producerRootText,{git_blob:"174ebb921626d8b1bd21a5888e83f375eb415a10",bytes:2641,sha256:"3a7bcfbe7cfd140ba5203f5b2ab8b815614167719abafe6aa576e8839e82f48b"},"historical producer SOURCE");
 const prior=JSON.parse(predecessorText),closed=JSON.parse(closedText),intent=JSON.parse(intentText),producer=JSON.parse(producerRootText);
 const before=Object.fromEntries(prior.records.map(r=>[r.path,r])),after={},spans={};
 for(const r of prior.records)need(same(H.pin(r.complete_utf8),r.identity),"Whole prior inline "+r.path);
 const oldParent="967017e7d603d287f13bd6fe2b1be6b1aba20c4b",parent="682d49d01b369983335b0ed353319161e884b9f0";
 const oldRun=52378968694,oldJob=162014234564,run=52441574576,job=162225651832,artifactId=18129955145;
 const controller="bae9e5842ea58076f1ebaaca102e8846daa67429";
 need(closed.run.id===run&&closed.run.run_attempt===1&&closed.run.head_sha===controller&&closed.run.status==="completed"&&closed.run.conclusion==="failure","Exact terminal native run");
 need(closed.budget.closed===true&&closed.budget.original_LOG_consumed===1&&closed.budget.original_ZIP_consumed===1&&same(closed.intent,H.pin(intentText)),"Closed original1ZIP1LOG remains immutable");
 const jobs=closed.job_provider.jobs.filter(x=>x.id===job);need(jobs.length===1,"Unique original job");const j=jobs[0];
 need(j.run_id===run&&j.name==="native"&&j.status==="completed"&&j.conclusion==="failure","Exact failed original job");
 const arts=closed.artifact_metadata.artifacts.filter(x=>x.id===artifactId);need(arts.length===1,"Unique original artifact");const a=arts[0];
 need(a.size_in_bytes===3418570&&a.digest==="sha256:2ad0069c131996429921e65e7a2debab706d1c6c1ab7647f2e095ac084d963bf"&&a.workflow_run.id===run&&a.workflow_run.head_sha===controller&&a.expired===false,"Exact supplied artifact");
 need(intent.run===run&&intent.attempt===1&&intent.job===job&&intent.controller===controller&&intent.maximum_original_requests.job_LOG===1&&intent.maximum_original_requests.artifact_ZIP===1,"Original intent never reopened");
 const steps=j.steps.map(x=>({name:x.name,conclusion:x.conclusion}));
 need(steps.length>0&&steps.length<=32&&new Set(steps.map(x=>x.name)).size===steps.length&&j.steps.every(x=>x.status==="completed"),"All actual step outcomes retained");
 const branch="maintenance/subject-migration-evidence-custody-"+run+"-"+artifactId+"-full-originals-control1";
 const action="TRANSFER_SINGLE_SUPPLEMENTAL_TERMINAL_ARCHIVE_DATA_ONLY";
 const scope={
  schema:"p196.native-terminal-archive.supplemental-transfer-scope.v1",
  repository:"taco-jpg/p196-algorithm",run_id:run,attempt:1,job_id:job,controller,artifact_id:artifactId,
  closed_prior_intent:H.pin(intentText),closed_prior_acquisition:H.pin(closedText),prior_budget_closed:true,
  original_ZIP_prior_acquisitions:1,original_LOG_prior_acquisitions:1,
  maximum_supplemental_ZIP_acquisitions:1,maximum_supplemental_LOG_acquisitions:0,
  cumulative_maximum_original_ZIP_acquisitions:2,cumulative_maximum_original_LOG_acquisitions:1,
  reuse_of_prior_authority:false,reset_of_prior_budget:false,automatic_retry:false,native_acceptance:false
 };
 const scopeText=JSON.stringify(scope),pythonScope="json.loads("+JSON.stringify(scopeText)+")";
 const textOf=p=>after[p]?.complete_utf8??before[p].complete_utf8;
 const edit=(path,oldText,newText,count=1)=>{
  let raw=textOf(path);need(raw.split(oldText).length-1===count,"Exact owned preimage count "+path);
  let from=0;for(let n=0;n<count;n++){const at=raw.indexOf(oldText,from);need(at>=0,"Exact current source span");
   (spans[path]??=[]).push({at,old_text:oldText,new_text:newText});raw=raw.slice(0,at)+newText+raw.slice(at+oldText.length);from=at+newText.length;}
  after[path]={path,identity:H.pin(raw),complete_utf8:raw};
 };
 const set=(path,value)=>{const raw=typeof value==="string"?value:JSON.stringify(value,null,2)+"\n";after[path]={path,identity:H.pin(raw),complete_utf8:raw};};
 const helper="source/collect_native_zip.py",tests="source/test_original_custody.py",workflow="source/original-evidence-custody.yml";
 edit(helper,'"""DATA-only, Root-bound single-original-ZIP custody. No target tool is invoked."""','"""DATA-only, Root-bound supplemental terminal-archive custody. No target tool is invoked."""');
 edit(helper,'PARENT = "'+oldParent+'"','PARENT = "'+parent+'"');
 edit(helper,'CURRENT_EXECUTOR, CURRENT_FENCE = "301", 28','CURRENT_EXECUTOR, CURRENT_FENCE = "301", 31');
 edit(helper,'BRANCH = RUN_ID = ATTEMPT = JOB_ID = CONTROLLER = SOURCE_CANDIDATE = None','SUPPLEMENTAL_TRANSFER_CONTEXT = '+pythonScope+'\nBRANCH = RUN_ID = ATTEMPT = JOB_ID = CONTROLLER = SOURCE_CANDIDATE = None');
 edit(helper,'                and authorization.get("action") == "COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"\n                and authorization.get("original_zip_prior_acquisitions") == 0\n                and authorization.get("maximum_original_zip_acquisitions") == 1',
 '                and authorization.get("action") == "'+action+'"\n'+
 '                and type(authorization.get("original_zip_prior_acquisitions")) is int\n'+
 '                and authorization.get("original_zip_prior_acquisitions") == 1\n'+
 '                and type(authorization.get("maximum_original_zip_acquisitions")) is int\n'+
 '                and authorization.get("maximum_original_zip_acquisitions") == 2\n'+
 '                and encode(authorization.get("supplemental_transfer")) == encode(SUPPLEMENTAL_TRANSFER_CONTEXT)');
 edit(tests,'        self.assertEqual(C.PARENT, "'+oldParent+'")','        self.assertEqual(C.PARENT, "'+parent+'")');
 edit(tests,'        branch = "maintenance/subject-migration-evidence-custody-52378968694-18103984997-full-originals-control1"','        branch = "'+branch+'"');
 edit(tests,'            for parents in ([], ["682d49d01b369983335b0ed353319161e884b9f0"],','            for parents in ([], ["967017e7d603d287f13bd6fe2b1be6b1aba20c4b"],');
 const ownedAuth=[
 '        # Exercise the exact production authorization predicate with owned data.',
 '        # These synthetic values issue no real Root authority or original call.',
 '        authorization = {',
 '            "authorizer_task": "/root",',
 '            "action": "'+action+'",',
 '            "original_zip_prior_acquisitions": 1,',
 '            "maximum_original_zip_acquisitions": 2,',
 '            "supplemental_transfer": copy.deepcopy(C.SUPPLEMENTAL_TRANSFER_CONTEXT),',
 '            "current_executor": C.CURRENT_EXECUTOR,',
 '            "current_fence": C.CURRENT_FENCE,',
 '            "reference": "OWNED_SYNTHETIC_SCOPE_NOT_A_GENUINE_GRANT",',
 '        }',
 '        actual_activation_guard("ROOT_AUTHORIZATION", authorization=authorization)',
 '        for field, wrong in (',
 '                ("action", "COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"),',
 '                ("original_zip_prior_acquisitions", 0),',
 '                ("original_zip_prior_acquisitions", True),',
 '                ("maximum_original_zip_acquisitions", 1),',
 '                ("maximum_original_zip_acquisitions", 3),',
 '                ("maximum_original_zip_acquisitions", True),',
 '                ("current_executor", "someone-else"),',
 '                ("current_fence", C.CURRENT_FENCE - 1),',
 '                ("reference", ""), ("supplemental_transfer", None)):',
 '            with self.subTest(supplemental_authorization=field, wrong=wrong):',
 '                changed = copy.deepcopy(authorization)',
 '                changed[field] = wrong',
 '                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):',
 '                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)',
 '        for field, wrong in (',
 '                ("prior_budget_closed", False),',
 '                ("original_ZIP_prior_acquisitions", 0),',
 '                ("original_LOG_prior_acquisitions", 0),',
 '                ("maximum_supplemental_ZIP_acquisitions", 2),',
 '                ("maximum_supplemental_LOG_acquisitions", 1),',
 '                ("cumulative_maximum_original_ZIP_acquisitions", 1),',
 '                ("cumulative_maximum_original_LOG_acquisitions", 0),',
 '                ("reuse_of_prior_authority", True),',
 '                ("reset_of_prior_budget", True),',
 '                ("automatic_retry", True), ("native_acceptance", True),',
 '                ("artifact_id", 1), ("run_id", 1), ("attempt", 2),',
 '                ("closed_prior_intent", None), ("closed_prior_acquisition", None),',
 '                ("original_ZIP_prior_acquisitions", True)):',
 '            with self.subTest(cumulative_scope=field, wrong=wrong):',
 '                changed = copy.deepcopy(authorization)',
 '                changed["supplemental_transfer"][field] = wrong',
 '                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):',
 '                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)',
 '        for field in ("closed_prior_intent", "closed_prior_acquisition"):',
 '            changed = copy.deepcopy(authorization)',
 '            changed["supplemental_transfer"][field]["sha256"] = "0" * 64',
 '            with self.subTest(closed_history=field):',
 '                with self.assertRaisesRegex(C.Stop, "^ROOT_AUTHORIZATION$"):',
 '                    actual_activation_guard("ROOT_AUTHORIZATION", authorization=changed)',
 ''
 ].join("\n");
 edit(tests,'        self.assertEqual(C.PARENT, "'+parent+'")',ownedAuth+'\n        self.assertEqual(C.PARENT, "'+parent+'")');
 const priorEvidence=[
  {role:"closed-native-original-intake",...H.pin(closedText)},
  {role:"closed-native-original-intent",...H.pin(intentText)},
  {role:"current-native-producer-Root-source",...H.pin(producerRootText)}
 ];
 edit(workflow,"name: Collect one frozen FULL original evidence ZIP (DATA only)","name: Transfer one terminal native archive under new supplemental authority (DATA only)");
 edit(workflow,oldParent,parent,2);
 edit(workflow,'assert request["authorization"]["current_fence"] == 28','assert request["authorization"]["current_fence"] == 31');
 edit(workflow,'assert request["authorization"]["assembly_fence"] == 26','assert request["authorization"]["assembly_fence"] == 29');
 edit(workflow,'          assert request["authorization"]["original_zip_prior_acquisitions"] == 0\n          assert request["authorization"]["maximum_original_zip_acquisitions"] == 1',
 '          assert request["authorization"]["action"] == "'+action+'"\n'+
 '          assert type(request["authorization"]["original_zip_prior_acquisitions"]) is int and request["authorization"]["original_zip_prior_acquisitions"] == 1\n'+
 '          assert type(request["authorization"]["maximum_original_zip_acquisitions"]) is int and request["authorization"]["maximum_original_zip_acquisitions"] == 2\n'+
 '          assert json.dumps(request["authorization"]["supplemental_transfer"], sort_keys=True) == json.dumps('+pythonScope+', sort_keys=True)');
 edit(workflow,'(52378968694, 1, 162014234564, "native")','('+run+', 1, '+job+', "native")');
 edit(workflow,'assert subject["controller"] == "ebdd86588eabbf104fcd10306562d1d2b7cc68ab"','assert subject["controller"] == "'+controller+'"');
 edit(workflow,'final-integrated-migration-52378968694-1',a.name);
 const oldPriorLine=before[workflow].complete_utf8.split("\n").find(x=>x.trim().startsWith('assert subject["prior_evidence"] == '));
 need(oldPriorLine,"Old complete prior evidence assertion");
 edit(workflow,oldPriorLine,'          assert subject["prior_evidence"] == json.loads('+JSON.stringify(JSON.stringify(priorEvidence))+')');
 edit(workflow,'print("source/hash/AST/request preflight passed; original ZIP calls still zero")','print("source/hash/AST/request preflight passed; supplemental ZIP calls still zero; prior1ZIP1LOG remains closed")');
 edit(workflow,"      - name: Reserve and collect the single original ZIP","      - name: Reserve and transfer the single supplemental original ZIP");
 const input=JSON.parse(before["templates/input.json"].complete_utf8);
 Object.assign(input,{run_id:run,attempt:1,job_id:job,job_name:j.name,controller,head_branch:closed.run.head_branch,
  run_conclusion:closed.run.conclusion,job_conclusion:j.conclusion,expected_steps:steps,
  artifact:{id:a.id,name:a.name,bytes:a.size_in_bytes,sha256:a.digest.slice(7),created_at:a.created_at},prior_evidence:priorEvidence});
 const opaque=JSON.parse(before["templates/opaque-original-backup.json"].complete_utf8);
 Object.assign(opaque,{original_run_id:run,original_attempt:1,original_artifact_id:a.id,original_artifact_bytes:a.size_in_bytes,original_artifact_sha256:a.digest.slice(7),
  original_expires_at:a.expires_at,destination_artifact:"p196-opaque-original-"+run+"-"+a.id,enabled:false,root_authorization_reference:null});
 input.opaque_original_backup=copy(opaque);
 set("templates/opaque-original-backup.json",opaque);set("templates/input.json",input);
 const request=JSON.parse(before["templates/request.json"].complete_utf8);
 Object.assign(request,{branch,control_parent:parent,enabled:false,input:copy(input),independent_source_review:null});
 Object.assign(request.authorization,{action,assembly_fence:29,current_fence:31,original_zip_prior_acquisitions:1,maximum_original_zip_acquisitions:2,supplemental_transfer:copy(scope),reference:null});
 set("templates/request.json",request);
 const tokenValues={
  UNBOUND_FULL_CONTROL_BRANCH:branch,
  UNBOUND_FULL_RUN_CONCLUSION:JSON.stringify(closed.run.conclusion),
  UNBOUND_FULL_JOB_CONCLUSION:JSON.stringify(j.conclusion),
  UNBOUND_FULL_ARTIFACT:"json.loads("+JSON.stringify(JSON.stringify(input.artifact))+")",
  UNBOUND_FULL_EXPECTED_STEPS:"json.loads("+JSON.stringify(JSON.stringify(steps))+")",
  UNBOUND_FULL_ORIGINAL_EXPIRY:JSON.stringify(a.expires_at)
 };
 let rendered=after[workflow].complete_utf8;const renderSpans=[];
 for(const[token,value]of Object.entries(tokenValues)){const expected=token==="UNBOUND_FULL_CONTROL_BRANCH"?3:1;need(rendered.split(token).length-1===expected,"Exact terminal token count "+token);
  let from=0;for(let n=0;n<expected;n++){const at=rendered.indexOf(token,from);renderSpans.push({at,old_text:token,new_text:value});rendered=rendered.slice(0,at)+value+rendered.slice(at+token.length);from=at+value.length;}}
 set("derived/exact-terminal-workflow.yml",rendered);
 const review=JSON.parse(before["templates/Root-review.json"].complete_utf8);
 Object.assign(review,{actual_source_read:null,evidence:null,reviewer_task:null,status:null,
  qualification:"Inactive Root-only SOURCE_CONTROL for the exact failed native continuation run"+run+"/1/job"+job+" and artifact"+artifactId+". This is a NEW supplemental transfer after the original1ZIP1LOG intake closed. It may add at most one ZIP and zero LOG only under fresh authority; cumulative maximum2ZIP1LOG. Fresh seed682d and one expected-head update, current assembly29/transport31. Original native failure and zero inherited replay credit remain. No grant or actual controller is issued by SOURCE."});
 review.subject={source:after[helper].identity,workflow:after["derived/exact-terminal-workflow.yml"].identity,tests:after[tests].identity,input:null};
 set("templates/Root-review.json",review);
 const manifest=JSON.parse(before["templates/control-manifest.json"].complete_utf8);
 manifest.activation=null;manifest.files[".github/workflows/original-evidence-custody.yml"]=after["derived/exact-terminal-workflow.yml"].identity;
 manifest.files["controls/collect_native_zip.py"]=after[helper].identity;manifest.files["controls/test_original_custody.py"]=after[tests].identity;
 manifest.files["controls/independent-source-review.json"]=null;manifest.files["controls/request.json"]=null;
 manifest.qualification="Inactive six-leaf template selecting the exact terminal-rendered workflow, current supplemental authorization predicate and owned22-method fixture source. Root must issue genuinely new SOURCE_CONTROL/request/authority and perform an independent ACTUAL review before a single expected-head activation. Earlier authority stays closed; complete actual22 results remain required before original acquisition. All original acquisition/claim/publication/archive methods and limits remain literal.";
 set("templates/control-manifest.json",manifest);
 return {schema:"p196.native-terminal-archive.supplemental-transfer-build.v1",before,after,spans,renderSpans,tokenValues,scope,parent,branch,action,input,opaque,priorEvidence,
  evidence:{predecessor:H.pin(predecessorText),closed_intake:H.pin(closedText),closed_intent:H.pin(intentText),producer_Root_SOURCE:H.pin(producerRootText)},
  fixed_target:{run_id:run,attempt:1,job_id:job,controller,controller_tree:closed.run.head_commit.tree_id,source_candidate:input.source_candidate,source_tree:input.source_tree,head_branch:input.head_branch,artifact:input.artifact,original_expires_at:a.expires_at,run_conclusion:closed.run.conclusion,job_conclusion:j.conclusion,expected_steps:steps},
  active_limits:copy(request.limits),native_observation:copy(closed.observed_failure),
  genuine_authority:null,actual_controller:null,activation:null,actual22:null,new_original_requests:0};
};
