return function checkSupplementalTransfer(H,I){
 const checks=[],models=[],check=(ok,label)=>{checks.push({label,pass:!!ok});if(!ok)throw Error(label);};
 const sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),same=(a,b)=>["bytes","sha256","git_blob"].every(k=>a?.[k]===b?.[k]),clone=x=>JSON.parse(JSON.stringify(x));
 for(const [name,raw,pin]of I.inputs)check(same(H.pin(raw),pin),"Whole input "+name);
 const b=I.built,m=I.metadata,a=m.after,c=I.correspondence,prior=JSON.parse(I.predecessor),closed=JSON.parse(I.closed);
 check(prior.records.length===33,"All33 predecessor records");
 for(const r of prior.records)check(same(H.pin(r.complete_utf8),r.identity),"Whole predecessor "+r.path);
 const rb=new Function(I.executableBuilder)()(H,I.predecessor,I.closed,I.intent,I.producer);check(eq(rb,b),"Exact executable builder replay");
 const oldDocs=Object.fromEntries(["contract.json","instantiation-recipe.json","source-manifest.json","rendering-contract.json","activation-race-proof.json","full-role-expectations.json"].map(p=>[p,JSON.parse(b.before[p].complete_utf8)]));
 check(eq(new Function(I.metadataBuilder)()(H,rb,oldDocs,I.closed,H.pin(I.predecessorIndex)),m),"Exact metadata builder replay");
 check(Object.keys(a).length===15&&c.pairs.length===15,"Exactly15 current pairs");
 let n=0;
 for(const p of c.pairs){
  check(same(H.pin(p.before.complete_utf8),p.before.identity),"Whole before "+p.path);
  check(same(H.pin(p.after.complete_utf8),p.after.identity),"Whole after "+p.path);
  check(p.before.complete_utf8===b.before[p.path].complete_utf8&&p.after.complete_utf8===a[p.path].complete_utf8,"Exact selected pair "+p.path);
  check(!/[^\x00-\x7f]/.test(p.before.complete_utf8+p.after.complete_utf8),"ASCII offsets "+p.path);
  let s=p.before.complete_utf8;
  for(const [j,d]of p.forward.entries()){check(s.slice(d.at,d.at+d.old_text.length)===d.old_text,"Forward "+p.path+"#"+j);s=s.slice(0,d.at)+d.new_text+s.slice(d.at+d.old_text.length);}
  check(s===p.after.complete_utf8,"Complete forward "+p.path);
  for(const [j,d]of p.inverse.entries()){check(s.slice(d.at,d.at+d.old_text.length)===d.old_text,"Inverse "+p.path+"#"+j);s=s.slice(0,d.at)+d.new_text+s.slice(d.at+d.old_text.length);}
  check(s===p.before.complete_utf8,"Complete inverse "+p.path);
  check(eq(p.inverse,p.forward.slice().reverse().map(d=>({at:d.at,old_text:d.new_text,new_text:d.old_text}))),"Inverse definition "+p.path);
  if(p.json_changes){
   const d=JSON.parse(p.before.complete_utf8);
   for(const x of p.json_changes){const ks=x.path.split("/").slice(1).map(k=>k.replaceAll("~1","/").replaceAll("~0","~"));let o=d;for(const k of ks.slice(0,-1))o=o[k];const k=ks.at(-1);check(Object.hasOwn(o,k)===x.old_present&&(!x.old_present||eq(o[k],x.old_value)),"JSON preimage "+p.path+x.path);if(x.new_present)o[k]=x.new_value;else delete o[k];}
   check(eq(d,JSON.parse(p.after.complete_utf8)),"Complete JSON changes "+p.path);
  }
  n+=p.forward.length;
 }
 check(n===33&&c.forward_span_count===33&&c.inverse_span_count===33,"33 spans each direction");
 let w=a["source/original-evidence-custody.yml"].complete_utf8;
 for(const [j,d]of c.terminal_render.forward.entries()){check(w.slice(d.at,d.at+d.old_text.length)===d.old_text,"Render forward "+j);w=w.slice(0,d.at)+d.new_text+w.slice(d.at+d.old_text.length);}
 check(w===a["derived/exact-terminal-workflow.yml"].complete_utf8,"Exact terminal workflow");
 for(const [j,d]of c.terminal_render.inverse.entries()){check(w.slice(d.at,d.at+d.old_text.length)===d.old_text,"Render inverse "+j);w=w.slice(0,d.at)+d.new_text+w.slice(d.at+d.old_text.length);}
 check(w===a["source/original-evidence-custody.yml"].complete_utf8&&c.terminal_render.forward.length===8,"Complete8-token inverse");
 const reg=(s,re)=>{const ms=[...s.matchAll(re)];return Object.fromEntries(ms.map((x,i)=>[x[1],s.slice(x.index,ms[i+1]?.index??s.length)]));};
 const hp="source/collect_native_zip.py",tp="source/test_original_custody.py",oh=b.before[hp].complete_utf8,h=a[hp].complete_utf8,ot=b.before[tp].complete_utf8,t=a[tp].complete_utf8;
 const hr=reg(h,/^(?:    )?def ([A-Za-z0-9_]+)\(/gm),ohr=reg(oh,/^(?:    )?def ([A-Za-z0-9_]+)\(/gm);
 check(Object.keys(hr).length===33&&eq(Object.keys(hr),Object.keys(ohr)),"All33 production declarations");
 for(const k of Object.keys(hr))check(k==="validate_inputs"?hr[k]!==ohr[k]:hr[k]===ohr[k],"Production region "+k);
 const tr=reg(t,/^    def (test_[A-Za-z0-9_]+)\(/gm),otr=reg(ot,/^    def (test_[A-Za-z0-9_]+)\(/gm);
 check(Object.keys(tr).length===22&&eq(Object.keys(tr),Object.keys(otr)),"All22 fixture names");
 for(const k of Object.keys(tr))check(k==="test_08_exact_repository_original_and_publication_scope"?tr[k]!==otr[k]:tr[k]===otr[k],"Fixture method "+k);
 check(t.slice(0,t.indexOf("    def test_01"))===ot.slice(0,ot.indexOf("    def test_01")),"Fixture imports/extractors/fakeGit literal");
 check(h.slice(h.indexOf("BRANCH = RUN_ID"),h.indexOf("class Stop"))===oh.slice(oh.indexOf("BRANCH = RUN_ID"),oh.indexOf("class Stop")),"All unrelated constants, limits and endpoint classes literal");
 const contextLine=h.split("\n").find(x=>x.startsWith("SUPPLEMENTAL_TRANSFER_CONTEXT = json.loads("));
 const ctx=JSON.parse(JSON.parse(contextLine.slice("SUPPLEMENTAL_TRANSFER_CONTEXT = json.loads(".length,-1)));
 check(eq(ctx,b.scope),"Exact supplemental constant");
 for(const x of ['type(authorization.get("original_zip_prior_acquisitions")) is int','authorization.get("original_zip_prior_acquisitions") == 1','type(authorization.get("maximum_original_zip_acquisitions")) is int','authorization.get("maximum_original_zip_acquisitions") == 2','encode(authorization.get("supplemental_transfer")) == encode(SUPPLEMENTAL_TRANSFER_CONTEXT)',b.action])check(hr.validate_inputs.includes(x),"Production authorization "+x);
 check(t.includes('actual_activation_guard("ROOT_AUTHORIZATION", authorization=authorization)'),"Actual extracted guard fixture");
 for(const x of ['("original_zip_prior_acquisitions", True)','("maximum_original_zip_acquisitions", True)','("prior_budget_closed", False)','("maximum_supplemental_LOG_acquisitions", 1)','("closed_prior_intent", None)','("closed_prior_acquisition", None)'])check(t.includes(x),"Typed/history fixture negative "+x);
 const doc=p=>JSON.parse(a[p].complete_utf8),q=doc("templates/request.json"),inp=doc("templates/input.json"),op=doc("templates/opaque-original-backup.json"),review=doc("templates/Root-review.json"),cm=doc("templates/control-manifest.json"),ct=doc("contract.json"),recipe=doc("instantiation-recipe.json"),mf=doc("source-manifest.json"),exp=doc("full-role-expectations.json");
 check(eq(q.input,inp)&&eq(inp.opaque_original_backup,op),"Exact INPUT/capability copies");
 check(q.enabled===false&&q.authorization.reference===null&&q.independent_source_review===null,"Request inert");
 check(op.enabled===false&&op.root_authorization_reference===null&&op.retention_days===1,"Opaque capability inert");
 check(op.git_export_authorized===false&&op.native_acceptance_authorized===false,"No export/native grant");
 check(review.status===null&&review.reviewer_task===null&&review.actual_source_read===null&&review.subject.input===null&&cm.activation===null,"Root controls remain null");
 check(eq(q.authorization.supplemental_transfer,b.scope)&&q.authorization.original_zip_prior_acquisitions===1&&q.authorization.maximum_original_zip_acquisitions===2,"Exact cumulative scope");
 check(q.authorization.assembly_fence===29&&q.authorization.current_fence===31&&q.control_parent===b.parent&&q.branch===b.branch,"Current29/31 exact parent/branch");
 check(eq(q.limits,b.active_limits)&&q.limits.regular_members===null,"Full64 exact bounds");
 check(inp.run_id===52441574576&&inp.attempt===1&&inp.job_id===162225651832&&inp.controller==="bae9e5842ea58076f1ebaaca102e8846daa67429","Exact failed target");
 check(inp.source_candidate==="00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1"&&inp.source_tree==="cf93856c95ce7cdbc468fee77003b0610adbdadd","Exact original mathematical source");
 const job=closed.job_provider.jobs.find(x=>x.id===inp.job_id),art=closed.artifact_metadata.artifacts.find(x=>x.id===inp.artifact.id);
 check(inp.run_conclusion==="failure"&&inp.job_conclusion==="failure"&&inp.head_branch===closed.run.head_branch,"Original failure preserved");
 check(inp.expected_steps.length===21&&eq(inp.expected_steps,job.steps.map(x=>({name:x.name,conclusion:x.conclusion}))),"Complete21 step outcomes");
 check(new Set(inp.expected_steps.map(x=>x.name)).size===21,"21 unique step names");
 for(const [name,outcome]of [["Run the actual complete final verifier","failure"],["Check all five complete literal type and axiom audits freshly","skipped"]])check(inp.expected_steps.find(x=>x.name===name)?.conclusion===outcome,"Retained "+name);
 check(inp.artifact.id===18129955145&&inp.artifact.bytes===3418570&&inp.artifact.bytes===art.size_in_bytes&&"sha256:"+inp.artifact.sha256===art.digest&&inp.artifact.created_at===art.created_at,"Exact artifact ID/size/digest/time");
 check(op.original_expires_at===art.expires_at&&inp.artifact.bytes<=8388608,"Expiry and metadata-size envelope");
 check(inp.prior_evidence.length===3&&inp.prior_evidence.every(x=>x.bytes<=2097152),"Three bounded prior descriptors");
 for(const [i,key]of ["closed","intent","producer"].entries())check(same(inp.prior_evidence[i],H.pin(I[key])),"Prior evidence exact "+key);
 check(closed.budget.closed===true&&closed.budget.original_ZIP_consumed===1&&closed.budget.original_LOG_consumed===1,"Original1ZIP1LOG closed");
 check(closed.original_ZIP.contents_extracted===false&&closed.original_ZIP.provider_file_id==="file_00000000f3909212b582734bfcb840e5","Original ZIP file-only custody retained");
 check(ct.original_budget.maximum_additional_ZIP===1&&ct.original_budget.maximum_additional_LOG===0&&ct.original_budget.cumulative_maximum_ZIP===2&&ct.original_budget.cumulative_maximum_LOG===1,"Explicit additional and cumulative ceilings");
 check(eq(ct.bounds,oldDocs["contract.json"].bounds)&&eq(recipe.unchanged_bounds,ct.bounds),"All numerical resource bounds literal");
 check(exp.reported_expected_regular_files===58&&exp.actual_original_inventory===null&&exp.actual_profile_fit===null&&exp.regular_members_predicate===null,"Reported58 is nonoperative expectation");
 for(const [label,d]of [["contract",ct],["recipe",recipe],["manifest",mf]])check(Object.values(d.actual).every(x=>x===null),"All current actuals null "+label);
 check(ct.native_failure.exit_code===124&&ct.native_failure.wall_timeout_seconds===18480&&ct.native_failure.five_fresh_audits==="skipped"&&ct.native_failure.native_acceptance===false,"Native failure qualification");
 for(const [key,path]of Object.entries({source:hp,tests:tp,workflow:"derived/exact-terminal-workflow.yml"}))check(same(review.subject[key],a[path].identity),"Root review join "+key);
 for(const [key,path]of Object.entries({"controls/collect_native_zip.py":hp,"controls/test_original_custody.py":tp,".github/workflows/original-evidence-custody.yml":"derived/exact-terminal-workflow.yml"}))check(same(cm.files[key],a[path].identity),"Control join "+key);
 for(const [key,path]of Object.entries({helper:hp,tests:tp,workflow:"source/original-evidence-custody.yml",expected_rendered_workflow:"derived/exact-terminal-workflow.yml",contract:"contract.json",recipe:"instantiation-recipe.json",rendering:"rendering-contract.json",activation_exclusion:"activation-race-proof.json",expected_roles:"full-role-expectations.json"}))check(same(mf[key],a[path].identity),"Manifest join "+key);
 for(const [p,pin]of Object.entries(recipe.templates))check(same(pin,a[p].identity),"Recipe template join "+p);
 const wf=a["derived/exact-terminal-workflow.yml"].complete_utf8,ow=b.before["derived/exact-terminal-workflow.yml"].complete_utf8;
 const matches=(s,re)=>[...s.matchAll(re)].map(x=>x[1]);
 check(eq(matches(wf,/uses: ([^\r\n]+)/g),matches(ow,/uses: ([^\r\n]+)/g)),"All action revisions literal");
 check(eq(matches(wf,/timeout-minutes: ([0-9]+)/g),matches(ow,/timeout-minutes: ([0-9]+)/g)),"All workflow timeout bounds literal");
 for(const x of ["github.event.created == false","github.event.before == '"+b.parent+"'","github.event.deleted == false","github.event.forced == false","github.run_attempt == 1","refs/heads/"+b.branch])check(wf.includes(x),"Exact event guard "+x);
 for(const x of ['request["control_parent"] == "'+b.parent+'"','request["authorization"]["current_fence"] == 31','request["authorization"]["assembly_fence"] == 29',b.action,'request["authorization"]["supplemental_transfer"]'])check(wf.includes(x),"Exact workflow request guard "+x);
 check(!wf.includes("UNBOUND_FULL_")&&Object.keys(b.tokenValues).length===6,"Six token kinds fully rendered");
 check(wf.includes('python3 -I -B controls/test_original_custody.py')&&wf.includes("45s")&&wf.includes("690s")&&wf.includes("170s"),"22 actual fixtures and existing process bounds remain required");
 check(hr.main.indexOf("collector.durable_claim()")<hr.main.indexOf("collector.fresh_metadata()")&&hr.main.indexOf("collector.fresh_metadata()")<hr.main.indexOf("collector.download_original()"),"Claim before metadata before ZIP");
 const model=x=>!!x&&typeof x==="object"&&!Array.isArray(x)&&x.authorizer_task==="/root"&&x.action===b.action&&Number.isInteger(x.original_zip_prior_acquisitions)&&x.original_zip_prior_acquisitions===1&&Number.isInteger(x.maximum_original_zip_acquisitions)&&x.maximum_original_zip_acquisitions===2&&eq(x.supplemental_transfer,b.scope)&&x.current_executor==="301"&&x.current_fence===31&&typeof x.reference==="string"&&!!x.reference.trim();
 const own={...clone(q.authorization),reference:"OWNED_SYNTHETIC_MODEL_NOT_GENUINE_AUTHORITY"};
 const test=(label,x,want)=>{const got=model(x);models.push({label,expected:want,observed:got,pass:got===want});check(got===want,"Qualified JS model "+label);};
 test("complete scope",own,true);
 for(const [k,v]of [["action","COLLECT_SINGLE_ORIGINAL_ZIP_DATA_ONLY"],["original_zip_prior_acquisitions",0],["original_zip_prior_acquisitions",true],["maximum_original_zip_acquisitions",1],["maximum_original_zip_acquisitions",3],["maximum_original_zip_acquisitions",true],["current_executor","other"],["current_fence",28],["reference",""],["supplemental_transfer",null]])test(k+"="+JSON.stringify(v),{...clone(own),[k]:v},false);
 for(const [k,v]of [["prior_budget_closed",false],["original_ZIP_prior_acquisitions",0],["original_LOG_prior_acquisitions",0],["maximum_supplemental_ZIP_acquisitions",2],["maximum_supplemental_LOG_acquisitions",1],["cumulative_maximum_original_ZIP_acquisitions",1],["cumulative_maximum_original_LOG_acquisitions",0],["reuse_of_prior_authority",true],["reset_of_prior_budget",true],["automatic_retry",true],["native_acceptance",true],["artifact_id",1],["run_id",1],["attempt",2],["closed_prior_intent",null],["closed_prior_acquisition",null],["original_ZIP_prior_acquisitions",true]]){const x=clone(own);x.supplemental_transfer[k]=v;test("context "+k+"="+JSON.stringify(v),x,false);}
 for(const k of ["closed_prior_intent","closed_prior_acquisition"]){const x=clone(own);x.supplemental_transfer[k].sha256="0".repeat(64);test("tampered "+k,x,false);}
 return {schema:"p196.supplemental-terminal-archive.author-checks.v1",status:"PASS_STATIC_SOURCE_ONLY",checks_count:checks.length,checks,qualified_JS_models:models,model_qualification:"JavaScript source models only; no Python, grants, requests or native execution.",production_regions:33,unchanged_production_regions:32,Python_methods:22,unchanged_Python_methods:21,pairs:15,forward_spans:33,inverse_spans:33,terminal_render_spans:8,actual_Python:null,original_requests:0,authority:null,controller:null,activation:null,actual_archive_fit:null,native_acceptance:false};
};