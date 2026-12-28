/* Independent recorded-evidence inspection only. No native process is executed. */
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto'),zlib=require('node:zlib');
function identity(v){const b=Buffer.isBuffer(v)?v:Buffer.from(v,'utf8');return {bytes:b.length,sha256:crypto.createHash('sha256').update(b).digest('hex'),git_blob:crypto.createHash('sha1').update(Buffer.concat([Buffer.from('blob '+b.length+'\0'),b])).digest('hex')};}
function reviewFull26(files){
 const {hparse,examples}=Function(files['independent/TYPE_AND_IDENTITY.js']+';return {hparse,examples};')();
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.computed_git_blob),near=(a,b)=>Math.abs(a-b)<1e-9;
 const check=(group,name,ok,details)=>records.push({group,name,pass:!!ok,...(ok||details===undefined?{}:{details})});
 const get=q=>{if(!(q in files))throw Error('Missing '+q);return files[q];},parse=q=>JSON.parse(get(q));
 const manifest=parse('custody/ORIGINAL_TEXT_MANIFEST.json'),bm=parse('custody/BINARY_MANIFEST.json'),allRuns=manifest.runs,runs=[allRuns[1]],oldRun=allRuns[0];
 const original=(run,relative)=>{const x=manifest.files.find(x=>x.run===run&&x.relative_path===relative);if(!x)throw Error('Missing original '+run+'/'+relative);return get(x.member);};
 const obj=(run,relative)=>JSON.parse(original(run,relative));
 const plans=runs.map(n=>obj(n,'NATIVE_PLAN.json')),results=runs.map(n=>obj(n,'NATIVE_RESULT.json')),inputs=runs.map(n=>obj(n,'INPUT.json'));
 const moduleName='P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing',name='three_growing_nine_small_following';
 const sourcePath='sources/'+moduleName.replaceAll('.','/')+'.lean',sources=runs.map(n=>original(n,sourcePath)),audits=runs.map(n=>original(n,'audit/ImportedAudit.lean'));
 const spec=parse('references/PRIOR_SOURCE_REVIEW.json'),oldSource=original(oldRun,sourcePath),delta=spec.delta,oldResult=obj(oldRun,'NATIVE_RESULT.json'),oldPlan=obj(oldRun,'NATIVE_PLAN.json');
 const binding={review:identity(get('references/PRIOR_SOURCE_REVIEW.json')),index:{git_blob:'1148adfa1ac1dedef3f711bcb592fea4f1d28d0d'}};
 check('complete originals','46 text occurrences36 unique bodies',manifest.files.length===46&&manifest.unique_bodies===36&&eq(allRuns,['three-growing-nine26-native','full26-scalar-repair-native']));
 for(const x of manifest.files)check('original identities',x.run+'/'+x.relative_path,same(identity(get(x.member)),x));
 check('prior source review','exact21 independent source review reused',identity(get('references/PRIOR_SOURCE_REVIEW.json')).git_blob==='6af70ccddd3f80910e483ccfffa7c2c99a30610a'&&spec.status==='SOURCE_REVIEW_PASS_NATIVE_NOT_RUN'&&spec.check_count===21&&spec.checks.length===21&&spec.checks.every(x=>x.pass)&&spec.native_calls===0);
 check('prior source review','exact complete checker retained but not executed',identity(get('references/PRIOR_SOURCE_CHECKER.js')).git_blob==='1c395575f627bf32aa7511af549af87f93b56acd');
 check('source selection','all three complete review bodies match actual originals',spec.source_bodies.old===oldSource&&spec.source_bodies.selected===sources[0]&&spec.source_bodies.audit===audits[0]&&same(identity(oldSource),spec.original)&&same(identity(sources[0]),spec.source)&&same(identity(audits[0]),spec.audit));
 check('source selection','selected exact source and unchanged audit',identity(sources[0]).git_blob==='473db49da1ad5141fe19de491722a8e9ba62d7ea'&&identity(audits[0]).git_blob==='eae7201cd7ddd54f5493890387b9ec1b7471dda1'&&original(oldRun,'audit/ImportedAudit.lean')===audits[0]);
 const h=hparse(sources[0],name),oh=hparse(oldSource,name),ex=examples(audits[0]);
 const literalHeader=(s,n)=>{const start=s.indexOf('theorem '+n+'\n');return s.slice(start,s.indexOf(':=',start)).trimEnd();};
 check('full26 interface','complete original public header literal',literalHeader(sources[0],name)===literalHeader(oldSource,name)&&eq(h.header,oh.header)&&h.args.length===26);
 check('full26 interface','complete unspecialized imported type',ex.length===1&&eq(h.groups,ex[0].groups)&&eq(h.result,ex[0].result));
 const stop=ex[0].proof.findIndex(x=>x==='example'||x==='#'),proof=stop<0?ex[0].proof:ex[0].proof.slice(0,stop);
 check('full26 interface','all26 applications in exact order',eq(proof,['by','exact',moduleName+'.'+name,...h.args]));
 check('full26 interface','one exact axiom query and no weaker check',audits[0].includes('#print axioms '+moduleName+'.'+name)&&(audits[0].match(/#print axioms/g)||[]).length===1&&!audits[0].includes('#check')&&!audits[0].includes('/--'));
 check('proof inverse','two exact proof-only edit regions',delta.edits.length===2&&delta.public_headers_changed===0&&delta.old_private_headers_changed===0&&delta.old_private_bodies_changed===0&&delta.imports_options_changed===0&&delta.native_calls===0);
 const [insert,replace]=delta.edits;
 check('proof inverse','one literal insertion anchor',insert.before===''&&insert.anchor_before==='theorem '+name+'\n'&&oldSource.split(insert.anchor_before).length===2&&sources[0].split(insert.after).length===2);
 check('proof inverse','three original helper bodies remain literal',sources[0].slice(0,sources[0].indexOf(insert.after))===oldSource.slice(0,oldSource.indexOf(insert.anchor_before))&&Array.from(oldSource.slice(0,oldSource.indexOf(insert.anchor_before)).matchAll(/private theorem (\w+)/g),m=>m[1]).join(',')==='back_bit,growing_balance,column_constraints');
 check('proof inverse','nine inserted private helpers',(insert.after.match(/private theorem /g)||[]).length===9);
 let forward=oldSource.replace(insert.anchor_before,insert.after+insert.anchor_before);
 check('proof inverse','old public proof uniquely identified',forward.split(replace.before).length===2&&replace.before.length>0);
 forward=forward.replace(replace.before,replace.after);
 check('proof inverse','complete forward reconstruction',forward===sources[0]);
 let backward=sources[0];
 check('proof inverse','replacement public proof uniquely identified',backward.split(replace.after).length===2);
 backward=backward.replace(replace.after,replace.before).replace(insert.after,'');
 check('proof inverse','complete inverse reconstruction',backward===oldSource);
 check('proof inverse','original import options namespace retained',eq(sources[0].match(/^(?:import|set_option|namespace|open|end) .+$/gm),oldSource.match(/^(?:import|set_option|namespace|open|end) .+$/gm)));
 const header=literalHeader(sources[0],name);
 check('precise mathematical scope','three SAME growing maps and full widths',header.includes('(hf : Admissible L f)')&&header.includes('(ha : Admissible (L+1) a)')&&header.includes('(he : Admissible (L+2) e)')&&['hFG','hAG','hEG','hFA','hAE','hED'].every(n=>h.args.includes(n)));
 check('precise mathematical scope','unchanged previous/current/small premises',header.includes('f (i-1)=0')&&header.includes('a (i-1)=0')&&header.includes('e (i-1)=8')&&header.includes('f i=9')&&header.includes('d i=9')&&header.includes('d (i+1)≤1'));
 check('precise mathematical scope','all three following alternatives retained',header.includes('(f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9)')&&['(f (i+1)=0 →','(f (i+1)=1 →','(f (i+1)=9 →'].every(x=>header.includes(x)));
 check('precise mathematical scope','free zero-arm reflected equality retained',header.includes('d (i+1)=backCarry e (L+2) (i+1)')&&header.includes('backCarry a (L+1) (i+1)=0'));
 check('precise mathematical scope','no actual-orbit/clock/selector claim',!header.includes('orbit196')&&!header.includes('Palindrome')&&!header.includes('Classical.choose'));
 check('old failure custody','exact complete old result and peer source binding',identity(original(oldRun,'NATIVE_RESULT.json')).git_blob==='d33f42f2a2a49781e59f8bbaabf4606955af9090'&&eq(oldResult,spec.old_result)&&same(oldResult.source,identity(oldSource))&&same(oldResult.audit,identity(audits[0])));
 check('old failure custody','one failed call only and no products',oldResult.status==='FAILED_OR_INCOMPLETE'&&oldResult.native_calls===1&&oldResult.results.length===1&&oldResult.retained_products.length===0&&oldResult.results[0].output_products.length===0&&manifest.files.filter(x=>x.run===oldRun&&/attempts\/[0-9]+\/RESULT.json$/.test(x.relative_path)).length===1);
 const ox=oldResult.results[0],opre=obj(oldRun,'attempts/01/PRELAUNCH.json'),oafter=obj(oldRun,'attempts/01/CONTEXT_AFTER.json'),oproc=obj(oldRun,'attempts/01/PROCESS_OUTCOME.json');
 check('old failure custody','original stage/process/logs complete',eq(ox,obj(oldRun,'attempts/01/RESULT.json'))&&Object.entries(oproc).every(([n,v])=>eq(ox[n],v))&&ox.stdout===original(oldRun,'attempts/01/stdout')&&ox.stderr===original(oldRun,'attempts/01/stderr')&&ox.stdout===''&&ox.stderr==='');
 check('old failure custody','exact active-limit signal outcome',ox.status==='FAILED'&&ox.exit_code===-9&&ox.limit_reason==='MODULE_ACTIVE_LIMIT'&&ox.kill_sent===true&&near(ox.active_seconds,179.83499757299978)&&near(ox.cleanup_seconds,0.016326891998687643)&&ox.axiom_reports.length===0);
 check('old failure custody','recorded post-context and clean process vacancy',same(ox.context_after,identity(original(oldRun,'attempts/01/CONTEXT_AFTER.json')))&&eq(opre.context,oafter.records)&&oafter.error===null&&ox.group_vacancy_checked&&ox.cleanup_error===null&&ox.remaining_group_members.length===0&&ox.remaining_live_group_members.length===0);
 check('old failure custody','original command/input/plan bound',eq(ox.argv,oldPlan.jobs[0].argv)&&same(ox.input_identity,identity(oldSource))&&same(oldResult.plan,identity(original(oldRun,'NATIVE_PLAN.json')))&&same(oldResult.runner,identity(original(oldRun,'RUN_NATIVE.py'))));
 check('old failure custody','unknown internal stall remains unknown',spec.prior_failure.internal_stalled_declaration==='UNKNOWN'&&spec.prior_failure.actual_result===identity(original(oldRun,'NATIVE_RESULT.json')).git_blob&&spec.prior_failure.independent_review==='810a0153d4a095383610a8e62376aaf8a38710de'&&spec.prior_failure.retained_charge===true);
 const history=plans[0].prior_native_history,activation=obj(runs[0],'ACTIVATION.json');
 check('separate budget authorization','changed-proof allowance explicitly authorized',activation.authorized&&activation.prior_costs_remain_charged&&activation.original177_group_not_reset&&eq(activation.prior_native_history,history)&&inputs[0].fresh_separate_allowance===true&&activation.source_specification_review===binding.review.git_blob);
 check('separate budget authorization','full old active/cleanup debit remains',history.original_source===identity(oldSource).git_blob&&history.original_result===identity(original(oldRun,'NATIVE_RESULT.json')).git_blob&&near(history.original_failed_active_seconds,ox.active_seconds)&&near(history.original_cleanup_seconds,ox.cleanup_seconds)&&history.original_scope_exhausted&&history.costs_remain_charged_separately&&history.internal_stalled_declaration==='UNKNOWN');
 check('separate budget authorization','zero applies only to newly selected proof scope',history.changed_proof&&history.source_header_and_audit_unchanged&&history.selected_repair_prior_native_calls===0&&plans[0].charged_active_before===0&&plans[0].charged_cleanup_before===0&&plans[0].correction===null&&plans[0].continuation_mode==='full');
 const foundation=original(runs[0],'sources/P196/Foundations/LychrelDigitSums.lean');
 check('minimal context','exact complete Foundation body',identity(foundation).git_blob==='8a865176625283648a8a20dd2411ed77670eb0a2');
 const runner=original(runs[0],'RUN_NATIVE.py'),donor=get('references/PREVIOUS_REVIEWED_RUNNER.py');
 check('runner reuse','same complete runner across attempts',runs.every(n=>original(n,'RUN_NATIVE.py')===runner)&&identity(runner).git_blob==='8faafe2caa7cc1436428e3d7253973a776f61b0f');
 check('runner reuse','literal previously reviewed run-phase',runner.slice(runner.indexOf("assert sys.argv[1]=='run'"))===donor.slice(donor.indexOf("assert sys.argv[1]=='run'")));
 check('runner reuse','no support or prior module proof calls',runner.includes("spent=float(I.get('charged_active_before',0))")&&runner.includes('if not ok:break')&&runner.includes("assert not (B/'attempts').exists(),'No implicit retry'"));
 let totalActive=0,totalCleanup=0,actualCalls=0;const allProducts=[],stageSummary=[];
 for(let n=0;n<runs.length;n++){
  const run=runs[n],p=plans[n],r=results[n],i=inputs[n],a=obj(run,'ACTIVATION.json'),pub=obj(run,'ACTIVATION_PUBLICATION.json');
  check('input bindings',run+' literal source/audit',i.source===sources[n]&&i.audit===audits[n]&&same(p.source,identity(sources[n]))&&same(p.audit,identity(audits[n])));
  check('input bindings',run+' prior review',p.peer_review===binding.review.git_blob&&p.peer_index===binding.index.git_blob);
  check('input bindings',run+' exact result bindings',same(r.plan,identity(original(run,'NATIVE_PLAN.json')))&&same(r.runner,identity(runner))&&same(r.activation,identity(original(run,'ACTIVATION.json')))&&same(r.source,p.source)&&same(r.audit,p.audit));
  check('activation',run+' owner and exact published authority',a.authorized&&eq(a.task,p.task)&&eq(r.task,p.task)&&a.task.agentNumber===365&&a.task.fence===1&&a.plan_git_blob===identity(original(run,'NATIVE_PLAN.json')).git_blob&&a.runner_git_blob===identity(runner).git_blob&&a.selected_source===identity(sources[n]).git_blob&&a.selected_audit===identity(audits[n]).git_blob);
  check('activation',run+' literal publication acknowledgement',pub.literal_readback&&same(pub,identity(original(run,'ACTIVATION.json'))));
  check('activation',run+' new preparation retains same allocation',p.activation===false&&eq(p.bounds,{module_active_seconds:180,module_cleanup_seconds:5,replay_seconds:30,sampled_group_rss_bytes:3221225472,address_space_bytes:8589934592})&&eq(a.allocation,{active_seconds:180,cleanup_seconds:5,replay_seconds:30}));
  check('minimal context',run+' two nodes one project edge',p.source_nodes===2&&p.source_edges===1&&eq(Array.from(sources[n].matchAll(/^import\s+(P196\.[A-Za-z0-9_.]+)\s*$/gm),m=>m[1]),['P196.Foundations.LychrelDigitSums'])&&foundation.startsWith('import Std'));
  check('minimal context',run+' three support metadata records',p.support.length===3&&eq(p.support.map(x=>x.extension),['lean','olean','ilean']));
  for(let k=0;k<3;k++)check('support identities',run+'/'+p.support[k].extension,same(p.support[k].origin,p.support[k].destination)&&same(p.support[k].origin,plans[0].support[k].origin));
  check('support identities',run+' exact Foundation pair',p.support[0].origin.git_blob==='8a865176625283648a8a20dd2411ed77670eb0a2'&&p.support[1].origin.git_blob==='63f80c5d3211e3835241337b7622593246519fb3'&&p.support[2].origin.git_blob==='2b9c09be7e4e93f2ec15efe01ef1b66dab81e8b4');
  check('runtime',run+' three pinned binary descriptors',p.runtime.length===3&&p.runtime.map(x=>x.sha256).join(',')==='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023,4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9,2ab605c74c78f9ba4431a7b5305a4b28a9071d8a826f223eb14fe5530f78e14d');
  check('native plan',run+' exact three jobs/full26',eq(p.jobs.map(x=>x.kind),['compile','official_default_replay','full_imported_audit'])&&eq(p.primary_arities,[26])&&eq(p.public_endpoints,i.expected));
  check('native plan',run+' official default exact-module replay',eq(p.jobs[1].argv,[p.runtime.find(x=>x.role==='checker').path,i.module]));
  for(const j of [p.jobs[0],p.jobs[2]])check('native plan',run+'/'+j.id+' strict command flags',eq(j.argv.slice(1,5),['-j1','-DautoImplicit=false','-DwarningAsError=true','-DElab.async=false'])&&j.argv[0]===p.runtime.find(x=>x.role==='compiler').path);
  check('native plan',run+' isolated frozen objects',p.environment.LEAN_PATH===p.cwd+'/objects'&&p.environment.LEAN_SYSROOT===p.runtime[0].path.replace(/\/bin\/lean$/,'')&&r.support_native_calls===0&&r.old_witness_native_calls===0);
  check('cost continuity',run+' previous attempts remain charged',near(p.charged_active_before,totalActive)&&near(p.charged_cleanup_before,totalCleanup)&&near(r.charged_active_before,totalActive)&&near(r.charged_cleanup_before,totalCleanup));
  let kept=[],localActive=0,localCleanup=0;
  for(let k=0;k<r.results.length;k++){
   const x=r.results[k],job=p.jobs[k],rel='attempts/'+x.id+'/',pre=obj(run,rel+'PRELAUNCH.json'),after=obj(run,rel+'CONTEXT_AFTER.json'),started=obj(run,rel+'STARTED.json'),proc=obj(run,rel+'PROCESS_OUTCOME.json');
   check('stage originals',run+'/'+x.id+' complete original result',eq(x,obj(run,rel+'RESULT.json'))&&Object.entries(proc).every(([n,v])=>eq(x[n],v)));
   check('stage originals',run+'/'+x.id+' exact argv/environment',eq(pre.job,job)&&eq(x.argv,job.argv)&&eq(x.environment,p.environment)&&x.cwd===p.cwd);
   check('stage originals',run+'/'+x.id+' plan/activation/start chain',same(pre.plan,identity(original(run,'NATIVE_PLAN.json')))&&same(pre.activation,identity(original(run,'ACTIVATION.json')))&&same(started.prelaunch,identity(original(run,rel+'PRELAUNCH.json'))));
   check('stage originals',run+'/'+x.id+' process group/claim interval',started.pid>0&&started.pgid===started.pid&&Date.parse(started.wall_start_utc)>=a.task.updatedAt&&Date.parse(started.wall_start_utc)<a.task.expiresAt);
   check('stage originals',run+'/'+x.id+' complete logs/identities',x.stdout===original(run,rel+'stdout')&&x.stderr===original(run,rel+'stderr')&&same(x.stdout_identity,identity(x.stdout))&&same(x.stderr_identity,identity(x.stderr)));
   const expected=[...p.support.flatMap(y=>[{role:'support_origin',identity:y.origin},{role:'support_destination',identity:y.destination}]),...p.runtime.map(y=>({role:'runtime',identity:{path:y.path,bytes:y.bytes,sha256:y.sha256,git_blob:y.git_blob}})),{role:'source',identity:p.source},{role:'audit',identity:p.audit},...kept.map(y=>({role:'retained_product',identity:y}))];
   check('full context',run+'/'+x.id+' exact prelaunch context',eq(pre.context,expected)&&pre.context.length===11+kept.length);
   check('full context',run+'/'+x.id+' exact post-context',same(x.context_after,identity(original(run,rel+'CONTEXT_AFTER.json')))&&after.error===null&&eq(pre.context,after.records));
   check('resource ledger',run+'/'+x.id+' cumulative input',near(pre.spent_before,totalActive+localActive)&&near(pre.cleanup_before,totalCleanup+localCleanup));
   localActive+=x.active_seconds;localCleanup+=x.cleanup_seconds;
   check('resource ledger',run+'/'+x.id+' cumulative output',near(x.cumulative_active_seconds,totalActive+localActive)&&near(x.cumulative_cleanup_seconds,totalCleanup+localCleanup));
   check('resource ledger',run+'/'+x.id+' caps/sampled maxima',x.cumulative_active_seconds<=180&&x.cumulative_cleanup_seconds<=5&&x.sampled_peak_group_rss_bytes<=3221225472&&x.sampled_peak_group_virtual_bytes<=8589934592&&x.rss_sample_count>0);
   check('resource ledger',run+'/'+x.id+' clean recorded exit',x.limit_reason===null&&x.exception===null&&x.group_vacancy_checked&&x.cleanup_error===null&&x.remaining_group_members.length===0&&x.remaining_live_group_members.length===0&&!x.kill_sent);
   const reports=Array.from(x.stdout.matchAll(/^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/gm),m=>[m[1],m[2]||'']);
   const axioms=[...new Set(reports.flatMap(y=>y[1].split(',').map(z=>z.trim()).filter(Boolean)))].sort();
   check('actual axioms',run+'/'+x.id+' literal reports',eq(reports,x.axiom_reports)&&eq(axioms,x.observed_axioms)&&eq(reports.map(y=>y[0]),k===1?[]:p.public_endpoints));
   check('actual axioms',run+'/'+x.id+' standard axioms only',eq(axioms,k===1?[]:['Classical.choice','Quot.sound','propext'])&&!x.stdout.includes('sorryAx')&&!x.stderr.includes('sorryAx'));
   check('accepted actual stages',x.id+' error-free rc0 complete outputs',x.exit_code===0&&x.status==='PASS'&&eq(x.output_products.map(y=>y.path),job.outputs)&&!/(?:\berror:|\bwarning:)/.test(x.stdout+x.stderr));
   if(k===1)check('same object replay','full successful pair retained, default invocation',kept.length===2&&same(pre.input,kept[0])&&same(x.input_identity,kept[0])&&x.active_seconds<=30&&x.stdout===''&&x.stderr==='');
   else{const b=k===0?sources[n]:audits[n];check('actual input',run+'/'+x.id+' exact selected source/audit',same(pre.input,identity(b))&&same(x.input_identity,identity(b)));}
   allProducts.push(...x.output_products.map(y=>({run,stage:x.id,stage_status:x.status,...y})));if(x.status==='PASS')kept.push(...x.output_products);actualCalls++;
   stageSummary.push({run,stage:x.id,status:x.status,exit_code:x.exit_code,active_seconds:x.active_seconds,cleanup_seconds:x.cleanup_seconds,peak_rss:x.sampled_peak_group_rss_bytes});
  }
  check('run totals',run+' exact per-run and cumulative totals',near(r.active_seconds,localActive)&&near(r.cleanup_seconds,localCleanup)&&near(r.cumulative_scope_active_seconds,totalActive+localActive)&&near(r.cumulative_scope_cleanup_seconds,totalCleanup+localCleanup));
  check('run totals',run+' complete retained-products outcome',eq(r.retained_products,kept)&&r.native_calls===r.results.length&&r.results.length===3&&r.status==='PASS');
  check('run totals',run+' no unlaunched stages in captured tree',manifest.files.filter(x=>x.run===run&&/attempts\/[0-9]+\/RESULT.json$/.test(x.relative_path)).length===r.results.length);
  totalActive+=localActive;totalCleanup+=localCleanup;
 }


 check('complete binary custody','four unique own products, no rejected old product',bm.occurrences.length===4&&bm.files.length===4&&bm.unique_bodies===4&&bm.support_payload_reads===0&&bm.occurrences.every(x=>x.run===runs[0]));
 check('complete binary custody','every occurrence from successful actual result',eq(bm.occurrences.map(({status,...x})=>x),allProducts)&&bm.occurrences.every(x=>x.status==='SUCCESSFUL_FRESH_OUTPUT'));
 for(const x of bm.files){const enc=get(x.member),gz=Buffer.from(enc,'base64'),raw=zlib.gunzipSync(gz);check('binary identities',x.git_blob+' full lossless payload',enc.length===x.base64_chars&&enc.length<2000000&&gz.toString('base64')===enc&&same(identity(gz),x.gzip)&&same(identity(raw),x)&&allProducts.some(y=>same(y,x)));}
 check('binary identities','selected own olean and ilean',allProducts[0].git_blob==='31cf72f797af8ca0de987deb75ff5f23760da48a'&&allProducts[0].bytes===2069648&&allProducts[1].git_blob==='cf0a5025815b3be7ed10a6f642bd5b1845106aef'&&allProducts[1].bytes===81642);
 check('totals','exact published current result/input/plan/activation',identity(original(runs[0],'NATIVE_RESULT.json')).git_blob==='c141c1e83a4fbdf84ec0ad1770b24c3d025fded9'&&identity(original(runs[0],'INPUT.json')).git_blob==='2887d0090bc18ebb0be50a7614ee54615a6e5369'&&identity(original(runs[0],'NATIVE_PLAN.json')).git_blob==='d23598b3ec7cbe023153f119a61a70ab362533d7'&&identity(original(runs[0],'ACTIVATION.json')).git_blob==='ac859594f1c4849dd0798a443640b609fb4ee19b');
 check('totals','three current passes and exact resource sums',actualCalls===3&&near(totalActive,9.015903157998764)&&near(totalCleanup,0.0012705190001724986)&&results[0].status==='PASS');
 check('totals','no support or global credit',results[0].whole_branch_closures===0&&results[0].P196==='UNDECIDED'&&manifest.support_payload_reads===0&&manifest.runtime_payload_reads===0);
 const failed=records.filter(x=>!x.pass);return {schema:'p196.full26.independent-native-review.v1',status:failed.length?'FAIL':'RECOMMEND_EXACT_FULL26_CONTEXT_ADMISSION',checks:records.length,groups:new Set(records.map(x=>x.group)).size,failed,records,selected_source:identity(sources[0]),audit:identity(audits[0]),public_endpoints:[moduleName+'.'+name],public_arities:[26],full_arguments:26,project_nodes:2,project_edges:1,original_text_occurrences:46,unique_original_text_bodies:36,prior_failed_calls:1,current_actual_calls:actualCalls,complete_recorded_calls:actualCalls+1,own_binary_occurrences:4,own_unique_binary_bodies:4,stage_summary:stageSummary,scope_active_seconds:totalActive,scope_cleanup_seconds:totalCleanup,prior_failed_active_seconds:ox.active_seconds,prior_failed_cleanup_seconds:ox.cleanup_seconds,prior_scope_exhausted:true,prior_internal_stall:'UNKNOWN',separate_changed_proof_allowance:true,standard_axioms:['propext','Classical.choice','Quot.sound'],review_native_calls:0,support_payload_reads:0,runtime_payload_reads:0,prior_source_suite_reruns:0,whole_branch_or_actual196_claim:false};
}
function loadFiles(arg){if(fs.statSync(arg).isFile()){const p=JSON.parse(fs.readFileSync(arg,'utf8'));return Object.fromEntries(p.files.map(x=>[x.path,x.content]));}const out={};function walk(d){for(const e of fs.readdirSync(d,{withFileTypes:true})){const q=path.join(d,e.name);if(e.isDirectory())walk(q);else out[path.relative(arg,q).split(path.sep).join('/')]=fs.readFileSync(q,'utf8');}}walk(arg);return out;}
if(require.main===module){const out=reviewFull26(loadFiles(process.argv[2]||path.resolve(__dirname,'..')));process.stdout.write(JSON.stringify(out,null,2)+'\n');process.exitCode=out.failed.length?1:0;}
module.exports={reviewFull26,loadFiles,identity};
