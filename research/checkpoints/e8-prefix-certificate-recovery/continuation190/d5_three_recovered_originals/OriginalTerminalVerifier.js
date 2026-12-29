function verifyD5ThreeTerminals(I,H) {
 const E=I.extraction,R=I.priorNine,D=I.derivation,P=I.priorProvider;
 const checks=[],reviews=[],classifications=[],workers={},reused=[];
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const pin=x=>({git_blob:x.git_blob||x.git_blob_sha,bytes:x.bytes,sha256:x.sha256});
 const ck=(v,n)=>{checks.push({check:n,pass:!!v});if(!v)throw Error(n);};
 const fixed=[
 ["d5bulk03","P196_Root190_d5bulk03_Terminal_18169022705.zip",264558,"f83d3751f67ede037d761ad3cabcf43baf274ce6de19f14b5c97a34c1066eb6d",55360],
 ["d5bulk04","P196_Root190_d5bulk04_Terminal_18170235589.zip",277498,"dc6371a2fb7ac946b96ef07152a542378dc0fa4a1d01bc4a12979f267f22bf97",70720],
 ["d5bulk05","P196_Root190_d5bulk05_Terminal_18167773801.zip",296486,"d9db6b58c376c0159c91c656c5a1b3e79bca7ac403cf8b0daf87630e03089522",88128]];
 ck(E.groups.length===3&&P.records.length===12&&P.distinct_finite_indices===11328,"Exact three fresh archives and admitted12/11328");
 ck(R.check_counts.total===4474&&R.check_counts.failures===0,"Reuse closed4474 prior-nine authority without old stage re-audit");
 const bodies={};
 for(const [git,x] of Object.entries(E.complete_original_text_bodies_by_git)){ck(same(H.textPin(x.complete_body),pin(x.pin))&&git===x.pin.git_blob,"Exact archive text "+git);bodies[git]=x.complete_body;}
 const body=(g,p)=>{const f=g.retained_text_members.find(x=>x.relative===p);if(!f)throw Error(p);return {pin:pin(f),text:bodies[f.git_blob]};};
 const read=(g,p)=>JSON.parse(body(g,p).text);
 const frozenText=R.complete_original_bodies_by_git[R.frozen_plan.git_blob].complete_body;
 ck(same(H.textPin(frozenText),pin(R.frozen_plan)),"Exact retained frozen plan");
 const frozen=JSON.parse(frozenText);
 const edits=[
 ['"Publication preserves zero old proof/original-artifact operations"','"Original archived SCOPE preserves zero old proof/original-artifact operations"'],
 ['"No hidden sorry or failed audit in published logs"','"No hidden sorry or failed audit in original archive logs"'],
 ["publication:{commit:publication.commit,prefix:publication.prefix,manifest:publication.manifest}","recovery:publication,original_successful_publication:null"]];
 for(let gi=0;gi<3;gi++){
  const g=E.groups[gi],[group,name,size,sha,start]=fixed[gi],q=R.original_worker_qualifications[group];
  ck(g.group===group&&g.archive.name===name&&g.archive.bytes===size&&g.archive.sha256===sha&&g.selected_start===start,"Exact Root-reserved archive "+group);
  ck(g.member_count===g.complete_member_catalog.length&&new Set(g.complete_member_catalog.map(x=>x.relative)).size===g.member_count,"Complete unique original member census "+group);
  for(const f of g.retained_text_members)ck(g.complete_member_catalog.some(x=>same(x,f)),"Retained member binding "+group+"/"+f.relative);
  ck(q.status==="EXACT_ORIGINAL_WORKER_COMMON_QUALIFIED"&&q.check_count===1362&&q.checks.every(x=>x.pass),"Reuse original qualified worker "+group);
  for(const [path,v] of Object.entries(q.complete_original_files))ck(same(body(g,path).pin,pin(v.pin)),"Unchanged prior-audited common bytes "+group+"/"+path);
  reused.push({group,common_checks:1362,checks_rerun:0,authority:q});
  const scope=read(g,"SCOPE.json"),job=read(g,"JOB.json"),native=read(g,"NATIVE_PLAN.json"),summary=read(g,"SUMMARY.json"),state=read(g,"PUBLICATION_STATE.json"),pending=read(g,"PUBLICATION_PENDING.json"),intent=read(g,"PUBLICATION_INTENT.json");
  ck(scope.group===group&&scope.old_compile===0&&scope.old_replay===0&&scope.original_artifact_requests===0,"Original SCOPE zero prior operations "+group);
  ck(job.GITHUB_RUN_ID==="52552874764"&&job.GITHUB_RUN_ATTEMPT==="1"&&job.GITHUB_SHA==="64712ef55a1a37ba9eccfba9e67ca4a79dc6ed75"&&job.GITHUB_REPOSITORY==="taco-jpg/p196-algorithm","Original run/activation "+group);
  ck(same(native.modules,frozen.groups[group])&&native.modules.length===16,"Exact sixteen planned targets "+group);
  ck(summary.group===group&&summary.P196_verdict==="UNDECIDED"&&summary.complete!==true,"Retain incomplete summary "+group);
  ck(same(summary.results.map(x=>x.module),native.modules.slice(0,summary.results.length).map(x=>x.module)),"Summary is exact ordered plan prefix "+group);
  const selected=native.modules.find(x=>x.module===g.selected_module),src=body(g,g.source_member);
  ck(same(selected,g.target)&&selected.short===g.selected_short&&!P.records.some(x=>x.module===selected.module),"Exact fresh target outside prior12 "+group);
  ck(same(src.pin,pin(selected.source_pin)),"Actual original source pin "+group);
  const imports=[...src.text.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  ck(same(imports,["P196.NeutralNineCap.EightBulkDepthChainProduction.Depth5","P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"]),"Original source imports "+group);
  ck(src.text.includes("theorem valid (hI : D2Inverse) : ValidRange (sourceCheck5 hI) "+start+" 1024 :="),"Original universal sourceCheck5 public header "+group);
  ck([...src.text.matchAll(/^private theorem checked_\d+ /gm)].length===4&&[...src.text.matchAll(/ValidRange\.join/g)].length===3&&!/\bsorry\b|\badmit\b|^\s*axiom\s/m.test(src.text),"Original four-block/three-join source without new axioms "+group);
  const target={...selected,original_source_record:{range:{start,count:1024,end_exclusive:start+1024},private_decisions:4,typed_joins:3,imports}};
  const view={schema:"p196.actual-zip-byte-index-view.v1",files:g.complete_member_catalog,old_compile:scope.old_compile,old_replay:scope.old_replay,original_artifact_requests:scope.original_artifact_requests};
  let current=D.variants[group].body;
  ck(same(H.textPin(current),pin(D.variants[group].pin)),"Frozen original23 worker "+group);
  for(const [a,b] of edits){ck(current.split(a).length===2,"Unique custody-only verifier edit "+group+"/"+a);current=current.replace(a,b);}
  let inverse=current;for(const [a,b] of [...edits].reverse())inverse=inverse.replace(b,a);
  ck(inverse===D.variants[group].body,"Whole verifier inverse "+group);
  workers[group]={pin:H.textPin(current),complete_body:current,edits,whole_inverse:true,parent:D.variants[group].pin};
  const recovery={kind:"RECOVERED_ORIGINAL_TERMINAL_ZIP_NO_NEW_SNAPSHOT",archive:g.archive,selected_module_sequence:native.modules.indexOf(selected)+1,source_member:g.source_member,object_member:g.object_member,last_successful_publication:state.snapshots.at(-1),publication_state:body(g,"PUBLICATION_STATE.json").pin};
  const hashes=Object.fromEntries(g.complete_member_catalog.map(f=>[f.git_blob,pin(f)]));
  const review=new Function("manifest","target","bodies","hashes","nativePin","restorePin","runtime","publication",current)(view,target,bodies,hashes,q.native_pin,q.receipt_pin,q.runtime,recovery);
  ck(review.checks.length===23&&review.checks.every(x=>x.pass),"All23 fresh original source/stage/type/axiom checks "+group);
  const controller=new Function("summary","target","object","result",D.unchanged_controller6.body)(summary,target,g.actual_object,review.result);
  ck(controller.checks.length===6&&controller.checks.every(x=>x.pass),"All6 original controller checks "+group);
  ck(same(pin(g.actual_object),pin(controller.row.object))&&review.result.object.bytes===g.actual_object.bytes&&review.result.object.sha256===g.actual_object.sha256,"Actual original object/gate/controller identity "+group);
  const carrier=JSON.parse(g.object_transport.complete_body);
  ck(same(H.textPin(g.object_transport.complete_body),pin(g.object_transport.pin))&&same(pin(carrier.original),pin(g.actual_object))&&carrier.schema==="p196.original-object-transport.v1"&&carrier.encoding==="zlib-base64"&&g.object_transport.decoded_equal_original===true,"Supported exact local original-object transport "+group);
  const driver=body(g,"evidence/"+selected.short+"/driver.log").text.trim().split("\n").map(JSON.parse);
  ck(driver.length===4&&driver.slice(0,3).every((x,i)=>x.module===selected.short&&x.stage===review.result.stages[i].stage&&x.status==="PASS"&&x.exit_code===0&&x.seconds===review.result.stages[i].seconds)&&driver[3].module===target.module&&driver[3].status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&same(driver[3].object,review.result.object),"Original driver three-stage and object summary "+group);
  for(const hb of g.retained_text_members.filter(x=>x.relative.startsWith("evidence/"+selected.short+"/")&&x.relative.endsWith(".heartbeat.json"))){
   const v=JSON.parse(bodies[hb.git_blob]),name=hb.relative.split("/").at(-1).replace(".heartbeat.json","");
   const s=review.result.stages.find(x=>x.stage===name);
   ck(!!s&&v.pid===s.pid&&v.terminal===false&&v.elapsed_seconds>=0&&v.elapsed_seconds<=s.seconds,"Original nonterminal heartbeat binding "+group+"/"+name);
  }
  ck(state.snapshots.every(x=>x.label!==selected.short)&&state.sequence===state.snapshots.length&&state.parent===state.snapshots.at(-1).commit,"No invented successful publication for fresh PASS "+group);
  ck(intent.prefix===state.snapshots.at(-1).prefix&&pending.status==="ALL_COMPLETED_DIAGNOSTICS_PUBLISHED"&&pending.paths.length===0,"Keep earlier intent/pending as stale publication state "+group);
  const run=g.original_control_functions.run,clean=g.original_control_functions.cleanup_module;
  ck(H.textPin(body(g,"controls/controller.py").text).git_blob==="6e916ea9f2aeae9d6df65df52296305e19824257","Original Controller08 bytes "+group);
  ck(run.includes('for index,row in enumerate(ROWS):')&&run.indexOf('with driver_log.open("xb") as out:')<run.indexOf("driver=subprocess.Popen")&&run.indexOf('summary["results"].append(result);save(ROOT/"SUMMARY.json",summary)')<run.indexOf('publish_or_retain(row["short"]'),"Sequential controller creates driver evidence before invocation "+group);
  ck(!/unlink|rmtree|remove\(/.test(clean)&&g.original_control_functions.all_diagnostics.includes('"evidence"'),"Cleanup preserves evidence and terminal collection includes it "+group);
  const tail=[];
  for(let i=summary.results.length;i<native.modules.length;i++){
   const row=native.modules[i],ev=g.complete_member_catalog.filter(f=>f.relative.startsWith("evidence/"+row.short+"/")),obj=row.module.replaceAll(".","/")+".olean";
   const outs=g.complete_member_catalog.filter(f=>f.relative==="new_objects/"+obj||f.relative==="diagnostic_objects/"+obj);
   ck(ev.length===0&&outs.length===0&&!summary.results.some(x=>x.module===row.module),"No later driver/stage/result/object in complete terminal census "+group+"/"+row.short);
   tail.push({module_sequence:i+1,module:row.module,source_pin:row.source_pin,status:"NOT_REACHED_BY_NATIVE_DRIVER_IN_COMPLETE_TERMINAL_CENSUS",mathematical_status:"UNVERIFIED_NO_FAILURE_OR_ACCEPTANCE_CLAIM",evidence_members:[],native_output_members:[],source_staging_does_not_imply_execution:true});
  }
  for(const old of summary.results.filter(x=>x.module!==selected.module)){
   const prev=P.records.find(x=>x.module===old.module);
   if(prev)ck(same(pin(old.source_pin),pin(prev.source))&&same(pin(old.object),pin(prev.object)),"Prior admitted source/object unchanged, no old stage audit "+group+"/"+old.module);
   else ck(old.status==="STRICT_BUILD_FAILED_NO_ACCEPTANCE"&&/Source05(1264|4336)Count001024$/.test(old.module),"Only two already-preserved old failures "+group+"/"+old.module);
  }
  reviews.push({target,review,controller,actual_source:src,object_carrier:g.object_transport});
  classifications.push({group,completed_summary_count:summary.results.length,old_admitted_results:summary.results.filter(x=>P.records.some(y=>y.module===x.module)).length,old_failed_results:summary.results.filter(x=>x.status==="STRICT_BUILD_FAILED_NO_ACCEPTANCE").map(x=>x.module),new_PASS_module:selected.module,new_native_module_sequence:native.modules.indexOf(selected)+1,last_published_sequence:state.sequence,unattempted_tail:tail,complete_original_summary:body(g,"SUMMARY.json"),complete_original_publication_state:body(g,"PUBLICATION_STATE.json"),stale_pending_not_new_status:body(g,"PUBLICATION_PENDING.json")});
 }
 ck(reviews.length===3&&classifications.reduce((n,x)=>n+x.unattempted_tail.length,0)===34,"Exactly three new PASS modules and34 later unattempted targets");
 const fresh=reviews.map(x=>x.review.range);
 for(const r of fresh)ck(P.records.every(x=>r.end_exclusive<=x.range.start||r.start>=x.range.end_exclusive),"Fresh range avoids prior coverage "+r.start);
 const ranges=[...P.records.map(x=>x.range),...fresh].sort((a,b)=>a.start-b.start);
 ck(ranges.every((r,i)=>!i||ranges[i-1].end_exclusive<=r.start),"All proposed coverage ranges disjoint");
 const count=ranges.reduce((n,r)=>n+r.count,0);
 ck(count===14400&&P.distinct_finite_indices+3072===count,"Only3072 fresh indices extend11328 to14400");
 return {schema:"p196.d5-three-original-terminal-native-audit.v1",status:"CLOSED_ORIGINAL_THREE_PASS_PENDING_ROOT_ADMISSION",checks,workers,complete_native_reviews:reviews,classifications,common_reused:reused,counts:{native:69,controller:18,supplementary:checks.length,total:checks.length+87,reused_common_checks:4086,reused_common_checks_rerun:0,new_modules:3,new_endpoints:3,new_stages:9,new_indices:3072,proposed_modules:15,proposed_indices:count,remaining_indices:382470-count,unattempted_targets:34},original_extraction:I.extraction_pin,prior_admission:I.prior_admission_pin,prior_provider:I.prior_provider_pin,prior_nine_index:I.prior_nine_index_pin,old_native_stages_reaudited:0,native_invocations:0,original_requests:0,ref_mutations:0,P196:"UNRESOLVED"};
}
