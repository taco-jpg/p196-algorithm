#!/usr/bin/env node
// Offline ordered-byte verification only. No Lean, network, decoder, or source evaluation.
import fs from 'node:fs';
import path from 'node:path';
import crypto from 'node:crypto';

const fail = m => { throw new Error(m); };
const need = (v,m) => { if (!v) fail(m); };
const args = new Map();
for (let i=2;i<process.argv.length;i+=2) {
  const k=process.argv[i],v=process.argv[i+1];
  need(['--plan','--plan-sha256','--root','--receipt'].includes(k)&&v&&!args.has(k),'ARGUMENTS');
  args.set(k,v);
}
need(args.size===4,'ALL_ARGUMENTS_REQUIRED');
const H40=/^[0-9a-f]{40}$/,H64=/^[0-9a-f]{64}$/;
const safe = n => Number.isSafeInteger(n)&&n>=0;
function regular(file) {
  const absolute=path.resolve(file);
  for(let p=absolute;;p=path.dirname(p)) {
    if(fs.existsSync(p))need(!fs.lstatSync(p).isSymbolicLink(),'SYMLINK_FORBIDDEN');
    if(p===path.dirname(p))break;
  }
  const s=fs.lstatSync(absolute);
  need(s.isFile(),'REGULAR_FILE_REQUIRED');
  return {file:absolute,stat:s};
}
const identity=s=>[s.dev,s.ino,s.size,s.mtimeNs?.toString()??String(s.mtimeMs),s.ctimeNs?.toString()??String(s.ctimeMs)].join(':');
function exclusive(file,object) {
  const absolute=path.resolve(file),parent=path.dirname(absolute);
  need(fs.existsSync(parent)&&fs.statSync(parent).isDirectory(),'EXISTING_RECEIPT_DIRECTORY');
  for(let p=parent;;p=path.dirname(p)){need(!fs.lstatSync(p).isSymbolicLink(),'RECEIPT_SYMLINK');if(p===path.dirname(p))break;}
  const raw=Buffer.from(JSON.stringify(object,null,2)+'\n','utf8');
  const fd=fs.openSync(absolute,fs.constants.O_WRONLY|fs.constants.O_CREAT|fs.constants.O_EXCL,0o600);
  try{fs.writeFileSync(fd,raw);fs.fsyncSync(fd);}finally{fs.closeSync(fd);}
  const dir=fs.openSync(parent,fs.constants.O_RDONLY);
  try{fs.fsyncSync(dir);}finally{fs.closeSync(dir);}
  return {bytes:raw.length,sha256:crypto.createHash('sha256').update(raw).digest('hex')};
}
const p=regular(args.get('--plan'));
need(p.stat.size<=4194304&&H64.test(args.get('--plan-sha256')),'PLAN_BOUND');
const planRaw=fs.readFileSync(p.file);
need(identity(p.stat)===identity(fs.lstatSync(p.file))&&
     crypto.createHash('sha256').update(planRaw).digest('hex')===args.get('--plan-sha256'),'PINNED_PLAN');
const plan=JSON.parse(planRaw.toString('utf8'));
need(plan.schema==='p196.original196_finite_data_resource_options_compile0003.single_raw_file_verification_plan.v1'&&
     plan.status==='ROOT_BOUND_SAVED_FILE_AND_ORDERED_PARTS'&&
     H40.test(plan.result_commit)&&H40.test(plan.manifest.git_blob)&&H64.test(plan.manifest.sha256),
     'FILE_PLAN_SCOPE');
const f=plan.file;
need(f&&safe(f.bytes)&&f.bytes<=1140850688&&H64.test(f.sha256)&&H40.test(f.computed_git_blob)&&
     Array.isArray(f.parts)&&f.parts.length>=1&&f.parts.length<=3136,'FILE_PLAN_BOUNDS');
const root=path.resolve(args.get('--root'));
need(fs.statSync(root).isDirectory()&&!fs.lstatSync(root).isSymbolicLink(),'SAVED_PART_ROOT');
const receipt=path.resolve(args.get('--receipt'));
exclusive(receipt+'.attempt.json',{
  schema:'p196.original196_finite_data_resource_options_compile0003.raw_file_verification_attempt.v1',
  status:'ATTEMPT_CLOSED_BEFORE_PART_READS',plan_sha256:args.get('--plan-sha256'),
  result_commit:plan.result_commit,logical_path:f.path,retry_budget:0,
  source_evaluation_calls:0,network_calls:0});
const sha=crypto.createHash('sha256');
const git=crypto.createHash('sha1').update(Buffer.from('blob '+f.bytes+'\0','ascii'));
const observed=[];
let total=0;
let outcome;
try {
  for(let i=0;i<f.parts.length;i++) {
    const item=f.parts[i];
    need(item.ordinal===i+1&&item.offset===total&&safe(item.bytes)&&item.bytes<=1048576&&
         H64.test(item.sha256)&&H40.test(item.git_blob)&&
         item.path==='parts/'+item.git_blob+'.raw'&&
         (i===f.parts.length-1||item.bytes===1048576)&&
         (item.bytes>0||(f.bytes===0&&f.parts.length===1)),'ORDERED_PART_LAYOUT');
    const target=regular(path.join(root,item.path));
    need(target.file.startsWith(root+path.sep)&&target.stat.size===item.bytes,'PART_PATH_AND_SIZE');
    const fd=fs.openSync(target.file,fs.constants.O_RDONLY|fs.constants.O_NOFOLLOW);
    const ps=crypto.createHash('sha256');
    const pg=crypto.createHash('sha1').update(Buffer.from('blob '+item.bytes+'\0','ascii'));
    let count=0;
    try {
      need(identity(fs.fstatSync(fd))===identity(target.stat),'PART_OPEN_IDENTITY');
      const buffer=Buffer.alloc(1048576);
      while(true) {
        const n=fs.readSync(fd,buffer,0,buffer.length,null);
        if(n===0)break;
        count+=n;need(count<=item.bytes,'PART_GREW');
        const bytes=buffer.subarray(0,n);
        ps.update(bytes);pg.update(bytes);sha.update(bytes);git.update(bytes);
      }
      need(identity(fs.fstatSync(fd))===identity(target.stat)&&
           identity(fs.lstatSync(target.file))===identity(target.stat),'PART_CHANGED');
    }finally{fs.closeSync(fd);}
    const found={ordinal:i+1,offset:total,bytes:count,sha256:ps.digest('hex'),git_blob:pg.digest('hex')};
    need(found.bytes===item.bytes&&found.sha256===item.sha256&&found.git_blob===item.git_blob,
         'EXACT_PART_BYTES');
    observed.push(found);total+=count;
  }
  const whole={bytes:total,sha256:sha.digest('hex'),computed_git_blob:git.digest('hex')};
  need(whole.bytes===f.bytes&&whole.sha256===f.sha256&&whole.computed_git_blob===f.computed_git_blob,
       'ORDERED_WHOLE_IDENTITY');
  need(f.parts.length===1?
       f.representation==='WHOLE_GIT_BLOB'&&f.git_blob===whole.computed_git_blob:
       f.representation==='ORDERED_GIT_PARTS'&&f.git_blob===null,'WHOLE_GIT_CUSTODY_DISTINCTION');
  outcome={schema:'p196.original196_finite_data_resource_options_compile0003.single_raw_file_verification_receipt.v1',
    status:'PASS_EXACT_ORDERED_RAW_BYTES_ONLY',plan_sha256:args.get('--plan-sha256'),
    result_commit:plan.result_commit,manifest:plan.manifest,logical_path:f.path,
    actual_context_from_pinned_plan:plan.actual,whole,parts:observed,
    direct_whole_Git_blob:f.parts.length===1?f.git_blob:null,
    reconstructed_whole_uploaded:false,raw_semantics_parsed:false,
    compiler_calls:0,kernel_calls:0,source_predicate_calls:0,search_calls:0,
    network_calls:0,archive_acquisitions:0,Root_FULL:false};
}catch(error){
  outcome={schema:'p196.original196_finite_data_resource_options_compile0003.single_raw_file_verification_receipt.v1',
    status:'RAW_VERIFICATION_FAILED_OR_UNKNOWN_CLOSED',error_class:error.constructor.name,
    plan_sha256:args.get('--plan-sha256'),result_commit:plan.result_commit,
    logical_path:f.path,verified_parts:observed,retry_authorized:false,Root_FULL:false};
}
exclusive(receipt,outcome);
process.stdout.write(JSON.stringify({status:outcome.status,receipt,semantic_acceptance:false})+'\n');
process.exitCode=outcome.status==='PASS_EXACT_ORDERED_RAW_BYTES_ONLY'?0:1;
