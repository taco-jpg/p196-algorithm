const fs=require('fs'),path=require('path'),crypto=require('crypto');
const [gate,review]=process.argv.slice(2);if(!gate||!review)throw Error('gate and genuine review directories required');
const T=(d,p)=>fs.readFileSync(path.join(d,p),'utf8'),J=(d,p)=>JSON.parse(T(d,p));
const fp=s=>{const b=Buffer.from(s,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob_sha1:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==='object'?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const ensure=(v,m)=>{if(!v)throw Error(m);};
const H=new Function(T(path.join(__dirname,'../three-f3-current-review'),'INDEPENDENT_HASH_HELPERS.js')+';return {fingerprint,utf8,sha1bytes,hashEntries,buildGitTree,canon};')();
const readback=J(review,'readback/SOURCE_READBACK.json'),meta=J(review,'ROOT_ACTUAL_REVIEW_METADATA.json');
const whole=readback.complete_whole_reads||readback.complete_readbacks,reviewRows=[];
ensure(whole.length===(gate.endsWith('three-f3')?13:28),'Unexpected review file count');
for(const r of whole){const b=fp(T(review,r.path));ensure(['bytes','sha256','git_blob_sha1'].every(k=>b[k]===r[k]),'Review whole body '+r.path);reviewRows.push({path:r.path,...b,mode:'100644',whole_body_read:true});}
ensure(eq(meta.commit,readback.actual_raw_commit),'Actual review raw commit differs');
ensure(eq(meta.commit.parents.map(x=>x.sha),[readback.review.sole_parent]),'Review sole parent');
ensure(H.buildGitTree(reviewRows,H).sha===(readback.review.packet_tree||readback.review.packet),'Complete review packet identity');
ensure(meta.diff.files.length===reviewRows.length&&meta.diff.files.every(x=>x.status==='added'&&x.filename.startsWith(readback.review.root+'/')),'Whole exact review delta');
ensure(meta.diff.files.every(x=>reviewRows.some(r=>x.filename===readback.review.root+'/'+r.path&&x.sha===r.git_blob_sha1)),'Actual review delta bindings');
ensure(eq(meta.readback.parents.map(x=>x.sha),[meta.commit.sha])&&meta.readback_diff.files.length===2&&meta.readback_diff.files.every(x=>x.status==='added'),'Actual readback sole ancestry/delta');
for(const r of meta.readback_diff.files)ensure(fp(T(review,'readback/'+r.filename.split('/').at(-1))).git_blob_sha1===r.sha,'Whole sidecar identity');
const kind=gate.endsWith('three-f3')?'three':'four';
let reproduced;
if(kind==='three'){
 const recipe=J(review,'REVIEW_INPUTS.json'),files=Object.fromEntries(recipe.exact_order.map(p=>[p,T(gate,p)]));
 const E=J(review,'ACTUAL_GIT_EVIDENCE.json');
 const result=new Function(T(review,'INDEPENDENT_DATA_CHECKER.js')+';return verifyFence3Independent;')()(files,E,H);
 ensure(eq(result,J(review,'INDEPENDENT_DATA_CHECKS.json')),'Exact independent f3 report reproduction');
 ensure(result.failed.length===0&&result.check_count===7302,'Independent f3 checks failed');
 const a=J(review,'AUTHOR_REPRODUCTION.json'),root=J(gate,'ROOT_BOUNDED_PREPARATION.json');
 ensure(a.exact&&a.checks===2469&&a.failed.length===0&&root.exact_author_report===2469&&root.failed===0,'Existing exact bounded author reproduction');
 const saved=fp(T(gate,'FENCE3_DATA_CHECKS.json'));ensure(eq(saved,a.saved_report_pin),'Whole bounded author report identity');
 reproduced={schema:1,status:'PASS_EXACT_CURRENT_REVIEW_REPRODUCTION',independent_records:7302,author_records:2469,independent_failed:[],author_failed:0,full_independent_report_exact:true,full_author_report_exact:true,candidate_execution:0};
}else{
 const recipe=J(review,'INDEPENDENT_DATA_INPUT_RECIPE.json'),index=J(review,'INDEPENDENT_DATA_CHECKS.json');
 const recorded=index.parts.flatMap(x=>J(review,x.path)).filter(x=>x.id.startsWith('whole_current_text_')).map(x=>x.id.slice('whole_current_text_'.length));
 ensure(recorded.length===45&&new Set(recorded).size===45&&eq(recorded.slice().sort(),recipe.current_files.slice().sort()),'Exact full 45-file input membership');
 const orderAdapter={schema:1,qualification:'The published recipe lists the 45 current files as a sorted inventory. The checker emits Object.entries order. Restore the recorded whole-current-body order from the complete published records; no body, checker or test changes.',initial_attempt:'ROOT_INDEPENDENT_REPRODUCTION_ATTEMPT.json',exact_input_order:recorded,all_input_bodies_identical:true,candidate_changes:0};
 fs.writeFileSync(path.join(review,'ROOT_INPUT_ORDER_ADAPTER.json'),JSON.stringify(orderAdapter,null,2)+'\n');
 const current=Object.fromEntries(recorded.map(p=>[p,T(gate,p)])),rf=Object.fromEntries(reviewRows.map(r=>[r.path,T(review,r.path)]));
 reproduced=new Function(T(review,'REPRODUCE_INDEPENDENT_REVIEW.js')+';return reproduceFence4Review;')()(current,rf);
 fs.writeFileSync(path.join(review,'ROOT_INDEPENDENT_REPRODUCTION_ATTEMPT.json'),JSON.stringify(reproduced,null,2)+'\n'); console.log(JSON.stringify({reproduction:reproduced}));
 ensure(reproduced.status==='PASS_EXACT_CURRENT_REVIEW_REPRODUCTION'&&reproduced.independent_records===8580&&reproduced.author_records===97,'Independent f4 reproduction failed');
}
fs.writeFileSync(path.join(review,'ROOT_INDEPENDENT_REPRODUCTION.json'),JSON.stringify(reproduced,null,2)+'\n');
const M=J(gate,'METADATA.json'),prep=J(gate,'ROOT_BOUNDED_PREPARATION.json'),pins=J(gate,'gate_pins.json');
const rows=J(gate,'ROOT_CURRENT_ROWS.json'),texts={};for(const r of rows)if(fs.existsSync(path.join(gate,r.path)))texts[r.path]=T(gate,r.path);
const live=J(gate,'LIVE_LAUNCH_OBSERVATION.json');ensure(live.claim.expiresAt>Date.now(),'Live lease expired before authentication');
const admission=kind==='three'?'ROOT_NATIVE_ACCEPTANCE.json':'accepted_seven/ROOT_NATIVE_ACCEPTANCE.json';
const baseline=kind==='three'?'original50':'prior/five_actual';
const c={kind,texts,review_text:T(review,'INDEPENDENT_CONTROL_REVIEW.json'),review_binding:fp(T(review,'INDEPENDENT_CONTROL_REVIEW.json')),candidate:M.commit,packet:M.packet,rows,
 review_commit:meta.commit,expected_review_commit:readback.review.commit,expected_review_tree:readback.review.tree,
 original_admission_binding:kind==='three'?{bytes:22137,sha256:'0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380'}:{bytes:27015,sha256:'76698ca876b09e815f42ac4c479d9579be658dbf1e89139eb18a81d2e8a8c51f'},
 original_runtime:J(gate,baseline+'/gate_pins.json').runtime,
 inverse:{whole_forward_inverse:prep.failed===0,controller:prep.inverses[kind==='three'?'CONTROLLER_DELTA.json':'CURRENT_CONTROLLER_DELTA.json'],workflow:prep.inverses[kind==='three'?'WORKFLOW_DELTA.json':'CURRENT_WORKFLOW_DELTA.json']},
 live_claim:live.claim,observed_at_ms:live.observed_at_ms,unused_branch:live.branch,
 independent_checks:{status:reproduced.status,failed_count:0,check_count:reproduced.independent_records,author_check_count:reproduced.author_records,author_report_exact_reproduced:reproduced.full_author_report_exact},
 expected_independent_check_count:kind==='three'?7302:8580,review_reads:reviewRows,expected_review_file_count:kind==='three'?13:28};
const report=new Function(T(__dirname,'ROOT_FINAL_CONTROL_CHECKER.cjs')+';return verifyRootNativeControl;')()(c,fp);
report.current_independent_reproduction=reproduced;
report.genuine_review={commit:meta.commit.sha,tree:meta.commit.tree.sha,root:readback.review.root,report:fp(c.review_text),full_files:reviewRows.length,readback_commit:meta.readback.sha};
report.live_checked_at_ms=Date.now();report.whole_readback=true;report.preparation_report=fp(T(gate,'ROOT_BOUNDED_PREPARATION.json'));
fs.writeFileSync(path.join(gate,'ROOT_FINAL_CONTROL_AUTHENTICATION.json'),JSON.stringify(report,null,2)+'\n');
fs.writeFileSync(path.join(review,'ROOT_REVIEW_BODY_BINDINGS.json'),JSON.stringify(reviewRows,null,2)+'\n');
console.log(JSON.stringify({status:report.status,kind,checks:report.check_count,failed:report.failed,independent:reproduced.independent_records,whole_review:reviewRows.length,whole_critical:Object.keys(texts).length,live_fence:live.claim.fence}));
if(report.failed.length)process.exitCode=1;
