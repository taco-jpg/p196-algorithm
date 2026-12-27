const fs=require('fs'),path=require('path'),crypto=require('crypto'),vm=require('vm'),zlib=require('zlib');
const B=path.resolve(__dirname,'..'),g=path.join(B,'root-departure-zero54-fence2-native'),p=path.join(g,'packet'),v=path.join(B,'root-departure-zero54-fence2-control-review'),r=path.join(v,'review');
const T=(d,n)=>fs.readFileSync(path.join(d,n),'utf8'),J=(d,n)=>JSON.parse(T(d,n));
const fp=s=>{const b=Buffer.isBuffer(s)?s:Buffer.from(s,'utf8');return{bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob_sha1:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex')};};
const ensure=(v,m)=>{if(!v)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const auth=J(g,'ROOT_CURRENT_SOURCE_AUTHENTICATION.json'),git=J(g,'ROOT_ACTUAL_GIT.json'),rb=J(v,'ROOT_PUBLICATION_READBACK.json');
ensure(auth.candidate===git.candidate.sha&&auth.packet===git.packet.sha&&auth.whole_count===324,'Root exact current candidate');
ensure(rb.publication.commit==='a475927e835bbaf4f9bf3cd6d49c77cbb0a5e66c'&&rb.readbacks.length===16&&rb.exact_delta.files.length===16&&rb.exact_delta.files.every(x=>x.status==='added'),'Complete genuine sixteen-file review');
const reads=rb.readbacks.map(x=>{const b=fp(T(r,x.path));ensure(['bytes','sha256','git_blob_sha1'].every(k=>b[k]===x[k]),'Whole review '+x.path);return{...x,whole_body_read:true};});
const enc=J(r,'DATA_REPORT_ENCODING.json'),encoded=fs.readFileSync(path.join(r,enc.file)),gz=Buffer.from(encoded.toString().trim(),'base64'),raw=zlib.gunzipSync(gz,{maxOutputLength:4000000});
for(const k of ['bytes','sha256','git_blob_sha1'])ensure(fp(encoded)[k]===enc.encoded[k]&&fp(gz)[k]===enc.gzip[k]&&fp(raw)[k]===enc.raw[k],'Independent encoded identity '+k);
ensure(raw.equals(fs.readFileSync(path.join(v,'ROOT_REPRODUCED_INDEPENDENT_DATA.json'))),'Root complete21257 independent report exact');
ensure(T(g,'ROOT_AUTHOR_DATA_CHECKS.json')===T(p,'AUTHOR_DATA_CHECKS.json'),'Root complete11540 author report exact');
const ind=JSON.parse(raw),ar=J(g,'ROOT_AUTHOR_REPRODUCTION.json');ensure(ind.check_count===21257&&ind.failed.length===0&&ar.check_count===11540&&ar.whole_report_exact,'Complete independent and author checks');
const texts=Object.fromEntries(Object.keys(auth.whole_bodies).map(n=>[n,T(p,n)]));
for(const [n,b]of Object.entries(auth.whole_bodies))ensure(['bytes','sha256','git_blob_sha1'].every(k=>fp(texts[n])[k]===b[k]),'Current whole input '+n);
const rows=J(p,'SOURCE_MANIFEST.json').rows.map(x=>({...x}));for(const n of ['SOURCE_MANIFEST.json','BODY_BINDINGS.json','gate_pins.json'])rows.push({path:n,mode:'100644',...fp(texts[n])});rows.sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
ensure(rows.length===2870,'Complete2870 current rows');
const inverses=[];
for(const [name,current]of [['CONTROLLER_DELTA.json','run_gate.py'],['WORKFLOW_DELTA.json','WORKFLOW.yml'],['AUTHORITY_FENCE_DELTA.json','run_gate.py']]){
 const d=J(p,name),old=texts[d.baseline_file||d.before_file];let forward=old;
 for(const x of d.groups){ensure(forward.split(x.before).length-1===x.occurrences,'Forward occurrences '+name+'/'+x.label);forward=forward.split(x.before).join(x.after);}
 ensure(forward===texts[current],'Whole forward '+name);let back=forward;
 for(const x of [...d.groups].reverse()){ensure(back.split(x.after).length-1===x.occurrences,'Inverse occurrences '+name+'/'+x.label);back=back.split(x.after).join(x.before);}
 ensure(back===old,'Whole inverse '+name);inverses.push(d.groups.length);
}
const cfg=J(p,'CONFIG_DELTA.json'),old=J(p,cfg.before_file),cur=J(p,cfg.after_file);delete old[cfg.excluded_map_key];delete cur[cfg.excluded_map_key];const forward=structuredClone(old);
for(const x of cfg.groups){ensure(Object.hasOwn(forward,x.key)===x.had_before&&(!x.had_before||same(forward[x.key],x.before)),'Config precondition '+x.key);if(x.had_after)forward[x.key]=x.after;else delete forward[x.key];}
const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==='object'?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x;
ensure(same(canonical(forward),canonical(cur)),'Whole config forward');for(const x of [...cfg.groups].reverse()){if(x.had_before)forward[x.key]=x.before;else delete forward[x.key];}ensure(same(canonical(forward),canonical(old)),'Whole config inverse');ensure(same(inverses,[9,8,1])&&cfg.groups.length===16,'Exact current inverse counts');
const live=J(g,'LIVE_LAUNCH_OBSERVATION.json'),review=T(r,'INDEPENDENT_CONTROL_REVIEW.json'),fn=vm.runInNewContext(T(__dirname,'ROOT_DEPARTURE54_CONTROL_CHECKER.cjs')+';verifyRootNativeControl;',Object.create(null),{timeout:10000});
const c={kind:'departure54',texts,rows,candidate:git.candidate,packet:git.packet,review_text:review,review_binding:{bytes:555326,sha256:'5a744486d925c48213c8dff52c954a9dd53ba1415837ee912969db1490e4b5eb',git_blob_sha1:'64b8c553bb9b38345a38aba6ca2f7c1da39a6ed9'},review_commit:git.review_commit,expected_review_commit:'a475927e835bbaf4f9bf3cd6d49c77cbb0a5e66c',expected_review_tree:'bd275f6e77a4e1ec3b93484eed067347b3c98db5',review_reads:reads,expected_review_file_count:16,original_admission_binding:{bytes:37108,sha256:'195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c'},original_runtime:JSON.parse(texts['original53/gate_pins.json']).runtime,inverse:{whole_forward_inverse:true,controller:9,workflow:8,config:16},live_claim:live.claim,unused_branch:live.branch,observed_at_ms:live.observed_at_ms,independent_checks:{status:ind.status,failed_count:ind.failed.length,check_count:ind.check_count,author_check_count:11540,author_report_exact_reproduced:true},expected_independent_check_count:21257};
const result=fn(c,fp);result.review_binding=fp(review);result.review_commit=git.review_commit.sha;result.candidate=auth.candidate;result.reproduction={independent:21257,author:11540,both_whole_reports_exact:true,root_own_invocations:true,raw_independent_report:enc.raw,raw_report_git_upload_claimed:false};result.root_review_readback={files:16,bytes:reads.reduce((a,x)=>a+x.bytes,0),raw_parent_and_exact_delta:true};result.extra_inverse_checks={authority:1,full_controller:9,workflow:8,config:16,all_forward_inverse_exact:true};
fs.writeFileSync(path.join(g,'ROOT_FINAL_CONTROL_AUTHENTICATION.json'),JSON.stringify(result,null,2)+'\n');fs.writeFileSync(path.join(g,'ROOT_REVIEW_BODY_BINDINGS.json'),JSON.stringify({schema:1,review:git.review_commit.sha,rows:reads},null,2)+'\n');console.log(JSON.stringify({status:result.status,checks:result.check_count,failed:result.failed}));process.exitCode=result.failed.length?1:0;
