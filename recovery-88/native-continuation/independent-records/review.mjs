import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';
const out=path.resolve('resume06-positive-review/results-corrected');
if(fs.existsSync(out))throw Error('Refuse replacement of prior review');
fs.mkdirSync(out,{recursive:true});
const raw=name=>fs.readFileSync(name,'utf8');
const pin=x=>{const b=Buffer.from(x);return{bytes:b.length,git_blob:crypto.createHash('sha1').update(Buffer.from('blob '+b.length+'\0')).update(b).digest('hex'),sha256:crypto.createHash('sha256').update(b).digest('hex')};};
const canonical=x=>x===null||typeof x!=='object'?JSON.stringify(x):Array.isArray(x)?'['+x.map(canonical).join(',')+']':'{'+Object.keys(x).sort().map(k=>JSON.stringify(k)+':'+canonical(x[k])).join(',')+'}';
const eq=(a,b)=>canonical(a)===canonical(b);
let conditions=0;const need=(x,w)=>{conditions++;if(!x)throw Error(w);};
const whole=(name,git)=>{const b=raw(name);need(pin(b).git_blob===git,'Whole '+name);return b;};
const Hraw=whole('resume06-continuation/hash.js','fb1d8f7a79ac1b97d5690640b02aea647dd2e311');
const Traw=whole('resume06-continuation/tree.js','09d532b456b550e5790b78c829b108363c132bd8');
const rendererRaw=whole('resume06-continuation/renderer.js','2184dd6251710e9201b8d6b5dd5904045e081f91');
const inputRaw=whole('resume06-continuation/CALLER_INPUT.json','5a3a327739403841ce07e870d9ee212392fa41bf');
const controlsRaw=whole('resume06-continuation/package/controls.json','509e3b06f93850b9314666ed9afae70e72bbc5a2');
const workflowRaw=whole('resume06-continuation/workflow-template.yml','8d510ececc273e93f4d362ab7ae3a0f226b7a522');
const rootRaw=whole('resume06-root-selection/Root.json','9316a669574bc11b4ac81d1592efcfecafd56239');
const basisRaw=whole('resume06-root-selection/CI_BASIS.json','ea073d945a766c4dc7621ea60bda5232263597e0');
const reviewRaw=whole('resume06-root-selection/INDEPENDENT.json','f126ad2f08bccfff7169e79ab2ad958f0efad145');
const renderedRaw=whole('resume06-root-rendered/RENDER.json','29deeb71d6dfeb1bdba318f0a74b68344115746f');
const counterRaw=raw('resume06-root-selection/COUNTER_SELECTION.json');
const I=JSON.parse(inputRaw),R=JSON.parse(rootRaw),B=JSON.parse(basisRaw),rendered=JSON.parse(renderedRaw),counter=JSON.parse(counterRaw),bodies={};
for(const [name,p]of Object.entries(I.static_files)){
 const b=raw('resume06-continuation/package/'+name);need(eq(pin(b),p),'Complete static '+name);bodies[name]=b;
}
need(Object.keys(bodies).length===232&&Object.values(I.static_files).reduce((n,p)=>n+p.bytes,0)===155276791,'Complete original static domain');
const H=new Function(Hraw)(),T=new Function(Traw)()(H);
const V=new Function(rendererRaw)()(H,T,inputRaw,bodies,controlsRaw,workflowRaw);
const selectedRootPin=JSON.parse(raw('resume06-root-selection/Root.pin.json'));
const selectedBasisPin=JSON.parse(raw('resume06-root-selection/CI_BASIS.pin.json'));
const selectedReviewPin=JSON.parse(raw('resume06-root-selection/INDEPENDENT.pin.json'));
need(eq(selectedRootPin,pin(rootRaw))&&eq(selectedBasisPin,pin(basisRaw))&&eq(selectedReviewPin,pin(reviewRaw)),
     'All actual external selector values, preserving original field serialization');
const observed=V.render(rootRaw,selectedRootPin,basisRaw,selectedBasisPin,reviewRaw,selectedReviewPin);
fs.writeFileSync(path.join(out,'REPRODUCED.json'),JSON.stringify(observed,null,2)+'\n',{flag:'wx'});
need(JSON.stringify(observed,null,2)+'\n'===renderedRaw,'Exact complete genuine Root render reproduction');
need(eq(R.source,I.source)&&R.source.commit==='c590eceef73e45c1d9cade0d4d3c5c90bc6d8be8','Exact repaired isolated source');
need(R.ci_parent==='ded4df3b4312ca249bd50c876df5c28467a528d2'&&R.ci_tree==='e1e52db6a1ad171596c9a369278e86a0e88e4750'&&R.ci_files===28955,'Exact selected current CI');
need(eq(rendered.target.ordered_parents,[R.ci_parent,R.source.commit])&&rendered.target.files===29190,'Exact ordered new parents and cardinality');
need(counter.schema==='p196.resume06.prospective-counter-selection.v1'&&eq(counter.selected_root,pin(rootRaw))&&eq(counter.complete_basis,pin(basisRaw)),'Whole current Root counter record');
need(counter.ci.commit===B.commit&&counter.ci.tree===B.tree&&counter.ci.files===B.files&&eq(counter.ci.basis,pin(basisRaw)),'Counter current basis');
need(counter.selected_run_number===R.run_number&&counter.selected_attempt===1&&R.attempt===1&&R.run_number===1,'Prospective selected 1/1');
need(counter.complete_destination_absence===true&&counter.recent_repository_run_rows===100&&counter.matching_recent_rows===0&&counter.qualification.includes('not an exhaustive historical workflow census'),'Explicit observation boundary, no invented exhaustive 404');
need(counter.original_endpoint_requests===0&&counter.native_execution===false,'No counter native or acquisition claim');
const grant=R.retained_carrier_grant;
need(grant.artifact_id===18471248930&&grant.bytes===1481338167&&grant.sha256==='09018bdbb604534fce0d383c06d6354092ed97247259acc912bf4a58942615bf','Exact future carrier identity');
need(grant.previous_connector_failure.git_blob==='fb0011f7da96ddac30f514d595ce2a780effaf19'&&grant.prior_connector_requests===1&&grant.prior_connector_bytes===0&&grant.max_new_Actions_archive_requests===1&&grant.max_new_signed_requests===1,'Prior failed connector separate from one new selected transport');
for(const k of ['max_new_original_four_requests','max_new_common04_common05_requests','max_original_LOG_requests','automatic_retries'])need(grant[k]===0,'Original counter retained '+k);
need(R.closed_products_requests===0&&R.old_original_four_requests===0&&R.inherited_replay_credit===0&&R.final_repository_acceptance===false,'No old endpoint or native authority expansion');
const nativeBuild=rows=>{
 const dirs=new Map([['',new Map()]]);
 for(const [name,r]of Object.entries(rows)){
  need(name&&!name.startsWith('/')&&!name.includes('\\')&&!name.includes('\0')&&name.split('/').every(x=>x&&x!=='.'&&x!=='..'),'Safe whole path');
  need(eq(Object.keys(r).sort(),['bytes','git_blob','mode','type'])&&r.type==='blob'&&['100644','100755','120000'].includes(r.mode)&&/^[a-f0-9]{40}$/.test(r.git_blob)&&Number.isSafeInteger(r.bytes)&&r.bytes>=0,'Typed sized whole leaf');
  const pieces=name.split('/'),leaf=pieces.pop();let at='';
  for(const piece of pieces){const next=at?at+'/'+piece:piece;if(!dirs.has(next))dirs.set(next,new Map());const prior=dirs.get(at).get(piece);need(!prior||prior.type==='tree','Independent file/tree collision');dirs.get(at).set(piece,{path:piece,mode:'040000',type:'tree',sha:null});at=next;}
  need(!dirs.get(at).has(leaf),'Independent unique leaf');dirs.get(at).set(leaf,{path:leaf,mode:r.mode,type:'blob',sha:r.git_blob,size:r.bytes});
 }
 const providers={},ids={};
 for(const d of [...dirs.keys()].sort((a,b)=>b.split('/').length-a.split('/').length||b.length-a.length||a.localeCompare(b))){
  const entries=[...dirs.get(d).values()].map(v=>v.type==='tree'?{...v,sha:ids[d?d+'/'+v.path:v.path]}:v);
  entries.sort((a,b)=>Buffer.compare(Buffer.from(a.path+(a.type==='tree'?'/':'\0')),Buffer.from(b.path+(b.type==='tree'?'/':'\0'))));
  const contents=Buffer.concat(entries.flatMap(v=>[Buffer.from((v.type==='tree'?'40000':v.mode)+' '+v.path+'\0'),Buffer.from(v.sha,'hex')]));
  const sha=crypto.createHash('sha1').update(Buffer.from('tree '+contents.length+'\0')).update(contents).digest('hex');
  ids[d]=sha;providers[d]={sha,tree:entries,truncated:false};
 }
 return{ids,providers};
};
const before=nativeBuild(B.rows);need(before.ids['']===B.tree&&Object.keys(B.rows).length===B.files,'Independent whole native parent reconstruction');
need(rendered.operations.length===235&&Object.keys(rendered.files).length===235,'Exactly235 wholly selected additions');
const afterRows={...B.rows};
for(const op of rendered.operations){
 need(op.kind==='A'&&op.before===null&&!Object.hasOwn(B.rows,op.path)&&op.after.mode==='100644'&&op.after.type==='blob','Exact absent addition');
 const f=rendered.files[op.path];need(f.mode==='100644'&&eq(op.after,{mode:'100644',type:'blob',git_blob:f.identity.git_blob,bytes:f.identity.bytes}),'Complete actual addition pin');
 const body=Object.hasOwn(f,'utf8')?f.utf8:bodies[f.source_role];need(eq(pin(body),f.identity),'Every rendered body whole');
 afterRows[op.path]=op.after;
}
const after=nativeBuild(afterRows);need(after.ids['']===rendered.target.tree&&rendered.target.tree==='a12b773a31c3f04f2d08c1c97e9cafe46617dbe2','Independent target tree');
for(const frame of rendered.native_frames)need(eq(frame.before,before.providers[frame.path]||null)&&eq(frame.after,after.providers[frame.path]),'Whole native before/after frame');
need(rendered.native_frames.length===17,'All17 changed native directories');
const inverse={...afterRows};
for(const op of rendered.inverse_operations){need(op.kind==='D'&&op.after===null&&eq(inverse[op.path],op.before),'Exact native inverse preimage');delete inverse[op.path];}
need(eq(inverse,B.rows),'Complete235-operation inverse');
for(const [name,r]of Object.entries(B.rows))need(eq(afterRows[name],r),'Every28955 prior leaf remains literal');
const yaml=rendered.files[I.workflow_path].utf8;
need(yaml===workflowRaw.replace(I.Root_placeholder,pin(rootRaw).sha256),'Only genuine Root digest differs in workflow');
need(pin(yaml).bytes<500000&&eq(pin(yaml),rendered.workflow),'Complete bounded GitHub workflow');
need(eq(rendered.resource_policy,I.resource_policy)&&eq(rendered.object_bounds,I.object_bounds)&&eq(rendered.case_domains,I.case_domains)&&eq(rendered.native_domain,I.native_domain),'All reviewed resources and cases literal');
for(const k of ['Python_cases','native_execution','official_kernel_replay'])need(rendered[k]===null,'Runtime remains unclaimed '+k);
need(rendered.whole_repository_native_acceptance===false&&rendered.original_endpoint_requests_by_renderer===0&&rendered.remote_ref_writes===0,'Source/render scope only');
const refusals=[];
function refuse(label,change){const r=JSON.parse(rootRaw);change(r);const b=JSON.stringify(r,null,2)+'\n';let caught=null;try{V.render(b,pin(b),basisRaw,pin(basisRaw),reviewRaw,pin(reviewRaw));}catch(e){caught=String(e.message);}need(caught!==null,'Qualified Root refusal '+label);refusals.push({label,error:caught});}
refuse('old original four',(r)=>r.old_original_four_requests=1);
refuse('lost connector history',(r)=>r.retained_carrier_grant.prior_connector_requests=0);
refuse('extra carrier retry',(r)=>r.retained_carrier_grant.automatic_retries=1);
refuse('different source',(r)=>r.source.commit='1'.repeat(40));
refuse('second attempt',(r)=>r.attempt=2);
refuse('wrong parent',(r)=>r.ci_parent='2'.repeat(40));
refuse('inherited replay credit',(r)=>r.inherited_replay_credit=1);
refuse('extra authority',(r)=>r.format_grant={});
fs.writeFileSync(path.join(out,'workflow.yml'),yaml,{flag:'wx'});
const result={schema:'p196.resume06.independent-positive-render.v1',status:'PASS_SOURCE_AND_GENUINE_RENDER_ONLY',conditions,qualified_refusals:refusals.length,refusals,
 Root:pin(rootRaw),counter:pin(counterRaw),basis:pin(basisRaw),independent_source_review:pin(reviewRaw),renderer:pin(rendererRaw),input:pin(inputRaw),render:pin(renderedRaw),
 source:I.source,before:{commit:B.commit,tree:B.tree,files:B.files},target:rendered.target,additions:235,prior_leaves_unchanged:28955,native_frames:17,workflow:pin(yaml),
 static_files:232,static_bytes:155276791,case_domains:I.case_domains,native_domain:I.native_domain,selected_future_archive_grant:grant,
 counter_qualification:counter.qualification,original_endpoint_requests:0,ref_writes:0,actual_installation_review:null,native_acceptance:false};
fs.writeFileSync(path.join(out,'RESULT.json'),JSON.stringify(result,null,2)+'\n',{flag:'wx'});
console.log(JSON.stringify({status:result.status,conditions,qualified_refusals:refusals.length,result:pin(JSON.stringify(result,null,2)+'\n'),workflow_bytes:pin(yaml).bytes,target:result.target}));
