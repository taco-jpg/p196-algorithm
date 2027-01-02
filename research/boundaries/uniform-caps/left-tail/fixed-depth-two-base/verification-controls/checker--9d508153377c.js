function checkCurrent17ObjectTransports(input,identityOf){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ok=(v,n)=>checks.push({check:n,pass:!!v}),jconst=(s,k)=>{const m=s.match(new RegExp("^"+k+" = (.+)$","m"));if(!m)throw Error(k);return JSON.parse(m[1]);};
 const adoption=JSON.parse(input.adoption.text),PASS="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS";
 ok(identityOf(input.adoption.text).git_blob===input.adoption.identity.git_blob,"complete Root adoption identity");ok(adoption.run_id===53201141309&&adoption.job_id===164748337072&&adoption.head==="01e404d03941df37e7bced42de7004e15fc095a2","exact original run");
 ok(adoption.adopted.length===3&&adoption.rejected.length===1,"partial adoption remains partial");
 for(const p of input.plans){
  const r=JSON.parse(p.original_receipt.text),m=p.manifest,c=r.compile_carrier,base=input.baselines[p.delta.baseline.git_blob],label=p.params.key;
  ok(identityOf(p.original_receipt.text).git_blob===p.original_receipt.identity.git_blob,label+" complete receipt");ok(identityOf(r.exact_source_utf8).git_blob===r.source.git_blob,label+" original full source");
  ok(r.invocations===1&&r.status===PASS&&r.verification_status===PASS,label+" original single FULL PASS");ok(eq(r.source,r.source_after)&&r.object_versions.every(v=>eq(v.identity,r.object)),label+" same source/object throughout");
  ok(r.compile_preserved_before_checker===true&&r.provider_source_objects_unchanged===true&&r.accepted_provider_compiles===0&&r.accepted_provider_replays===0,label+" original integrity/no rebuild");
  ok(eq(Object.keys(r.stages),["compile","official_checker","imported_axiom_audit"]),label+" exact three stages");
  for(const [name,s]of Object.entries(r.stages)){ok(s.status==="COLLECTED"&&s.process_created===true&&s.exit_code===0&&!s.wall_timeout,label+" stage "+name);for(const stream of["stdout","stderr"])ok(identityOf(s[stream]).git_blob===s[stream+"_identity"].git_blob,label+" "+name+"/"+stream);}
  ok(r.inline_axiom_audit.passed===true&&r.imported_axiom_audit.passed===true,label+" both original audits");
  const matches=adoption.adopted.filter(x=>x.module===r.module);ok(matches.length===1,label+" sole adopted module");
  const a=matches[0];for(const k of["source","object","compile_carrier","imports"])ok(eq(a[k],r[k]),label+" adopted "+k);ok(eq(a.receipt,p.original_receipt.identity),label+" adopted receipt");
  const expected={PREFIX:m.prefix,WORKFLOW:m.workflow_path,ORIGINAL_RUN:Number(c.run),ORIGINAL_HEAD:c.head,ARTIFACT_ID:c.artifact_id,ARTIFACT_NAME:c.artifact_name,OUTER:c.outer_archive,PACKAGE:c.package,OBJECT:r.object,SOURCE:r.source,ORIGINAL_RECEIPT:p.original_receipt.identity,ROOT_ADOPTION:input.adoption.identity,PACKAGE_MEMBER:c.package_member,OBJECT_MEMBER:"object/"+r.module.replaceAll(".","/")+".olean",SOURCE_MEMBER:"source/"+r.module.replaceAll(".","/")+".lean"};
  for(const[k,v]of Object.entries(expected))ok(eq(jconst(p.code,k),v),label+" exact constant "+k);
  ok(eq(jconst(p.code,"LIMITS"),jconst(base,"LIMITS")),label+" unchanged finite limits");ok(p.code.slice(p.code.indexOf("class Stop"))===base.slice(base.indexOf("class Stop")),label+" all classes/functions/guards literal");
  let f=base;for(const s of p.delta.spans){ok(f.slice(s.offset,s.offset+s.old.length)===s.old,label+" forward span");f=f.slice(0,s.offset)+s.new+f.slice(s.offset+s.old.length);}ok(f===p.code,label+" exact forward");
  for(const s of [...p.delta.spans].reverse()){ok(f.slice(s.offset,s.offset+s.new.length)===s.new,label+" inverse span");f=f.slice(0,s.offset)+s.old+f.slice(s.offset+s.new.length);}ok(f===base,label+" exact inverse");
  ok(identityOf(p.code).git_blob===m.controller.git_blob&&identityOf(p.workflow).git_blob===m.workflow.git_blob,label+" operative code pins");
  ok(m.status==="PREPARED_FOR_DISTINCT_ROOT_REVIEW"&&m.distinct_root_review===null,label+" no freeze assumed");
  ok(m.artifact_id===c.artifact_id&&eq(m.outer_archive,c.outer_archive)&&eq(m.package,c.package)&&m.package_member===c.package_member,label+" exact donor carrier");
  ok(eq(m.object,r.object)&&eq(m.source,r.source)&&eq(m.original_receipt,p.original_receipt.identity)&&eq(m.root_adoption,input.adoption.identity),label+" manifest original association");
  ok(m.no_proof_execution===true&&m.allowed_members.length===5&&new Set(m.allowed_members).size===5,label+" sole object archive scope");
  ok(p.workflow.includes(m.prefix+"/ACTIVATE.json")&&!p.workflow.includes("workflow_dispatch")&&p.workflow.includes("persist-credentials: false"),label+" activation-only read-only workflow");
  ok(p.params.maximum_raw_base64_JSON_bytes<8388608,label+" bounded future Git response");
  if(p.params.output_kind==="RAW_GIT")ok(Math.ceil(r.object.bytes/m.limits.chunk_bytes)<=m.limits.maximum_chunks&&r.object.bytes+r.source.bytes+p.original_receipt.identity.bytes+65536<m.limits.tar_bytes,label+" raw chunk/tar finite bounds");
  else{const output=jconst(p.code,"OUTPUT_TRANSPORT"),oldOutput=jconst(base,"OUTPUT_TRANSPORT");ok(output.maximum_decoded_bytes===r.object.bytes+1&&output.maximum_decoded_bytes<oldOutput.maximum_decoded_bytes,label+" reduced exact decoded sentinel");ok(eq({...output,maximum_decoded_bytes:oldOutput.maximum_decoded_bytes},oldOutput),label+" other compressed transport constants literal");ok(eq(output,m.output_transport)&&output.maximum_payload_bytes===m.limits.chunk_bytes*m.limits.maximum_chunks,label+" compressed output cap");}
 }
 return{schema:"ORIGINAL196_CURRENT17_THREE_OBJECT_TRANSPORT_AUTHOR_CHECKS_V1",status:checks.every(x=>x.pass)?"ALL_CHECKS_PASS":"CHECK_FAILURE",comparison_count:checks.length,checks,proof_processes:0,Python_executions:0,archive_acquisitions:0,original_log_endpoint_reads:0,source_entries:0,ref_mutations:0};
}