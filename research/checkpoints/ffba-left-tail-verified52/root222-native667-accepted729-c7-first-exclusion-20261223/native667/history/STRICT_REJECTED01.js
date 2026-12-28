function intake667(x,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:!!pass});
 try{
 const textTools=(function native667IntakeTextTools(){
 function parseTokens(text){
  if(typeof text!=="string")throw Error("JSON text is required");
  let i=0;
  const ws=()=>{while(i<text.length&&/[ \t\r\n]/.test(text[i]))i++;};
  function stringToken(){
   const start=i;if(text[i++]!=='"')throw Error("JSON string expected");
   let closed=false;
   while(i<text.length){const c=text[i++];if(c==="\\"){if(i>=text.length)throw Error("Truncated escape");i++;}else if(c==='"'){closed=true;break;}else if(c.charCodeAt(0)<32)throw Error("Raw control character");}
   if(!closed)throw Error("Unterminated JSON string");
   const raw=text.slice(start,i);return {kind:"string",raw,value:JSON.parse(raw)};
  }
  function value(depth){
   if(depth>256)throw Error("JSON nesting exceeds the explicit contract");
   ws();const start=i,c=text[i];
   if(c==='"')return stringToken();
   if(c==="{"){
    i++;ws();const entries=[],seen=new Set();
    if(text[i]==="}"){i++;return {kind:"object",entries};}
    while(true){
     ws();const key=stringToken();if(seen.has(key.value))throw Error("Duplicate JSON object key");seen.add(key.value);
     ws();if(text[i++]!==":")throw Error("JSON object colon expected");
     entries.push({key,node:value(depth+1)});ws();
     if(text[i]==="}"){i++;break;}if(text[i++]!==",")throw Error("JSON object comma expected");
    }
    return {kind:"object",entries};
   }
   if(c==="["){
    i++;ws();const items=[];if(text[i]==="]"){i++;return {kind:"array",items};}
    while(true){items.push(value(depth+1));ws();if(text[i]==="]"){i++;break;}if(text[i++]!==",")throw Error("JSON array comma expected");}
    return {kind:"array",items};
   }
   const match=/^(?:-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?|true|false|null)/.exec(text.slice(i));
   if(!match)throw Error("Strict JSON scalar expected");
   i+=match[0].length;return {kind:"scalar",raw:text.slice(start,i)};
  }
  const node=value(0);ws();if(i!==text.length)throw Error("Trailing JSON text");
  return {node,value:JSON.parse(text)};
 }
 function unicodeCompare(a,b){
  const x=Array.from(a,c=>c.codePointAt(0)),y=Array.from(b,c=>c.codePointAt(0));
  for(let i=0;i<Math.min(x.length,y.length);i++)if(x[i]!==y[i])return x[i]<y[i]?-1:1;
  return x.length===y.length?0:x.length<y.length?-1:1;
 }
 function pythonReceipt(node){
  function format(n,level){
   if(n.kind==="string"||n.kind==="scalar")return n.raw;
   if(n.kind==="array"){
    if(!n.items.length)return "[]";
    return "[\n"+n.items.map(v=>" ".repeat((level+1)*2)+format(v,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"]";
   }
   if(n.kind!=="object")throw Error("Unknown JSON token node");
   for(let i=1;i<n.entries.length;i++)if(unicodeCompare(n.entries[i-1].key.value,n.entries[i].key.value)>=0)throw Error("Provider JSON keys are not Python sort_keys order");
   if(!n.entries.length)return "{}";
   return "{\n"+n.entries.map(e=>" ".repeat((level+1)*2)+e.key.raw+": "+format(e.node,level+1)).join(",\n")+"\n"+" ".repeat(level*2)+"}";
  }
  if(node.kind!=="object")throw Error("Provider receipt must be a JSON object");
  return format(node,0)+"\n";
 }
 function decodeRawJobLog(rawText){
  const root=parseTokens(rawText).value,found=[];
  const object=v=>v&&typeof v==="object"&&!Array.isArray(v);
  function inspect(v,where,allowBlocks){
   if(!object(v))throw Error("Tool response object required");
   if(v.isError===true)throw Error("Job-log tool returned an error");
   if(typeof v.content==="string")found.push({where:where+".content",content:v.content});
   if(v.structuredContent!==undefined){
    if(!object(v.structuredContent)||typeof v.structuredContent.content!=="string")throw Error("Malformed structured job-log payload");
    found.push({where:where+".structuredContent.content",content:v.structuredContent.content});
   }
   if(allowBlocks&&Array.isArray(v.content)){
    for(let i=0;i<v.content.length;i++){
     const block=v.content[i];
     if(!object(block)||block.type!=="text"||typeof block.text!=="string")continue;
     let payload;try{payload=parseTokens(block.text).value;}catch{continue;}
     if(object(payload)&&(typeof payload.content==="string"||payload.structuredContent!==undefined))
      inspect(payload,where+".content["+i+"].text(JSON)",false);
    }
   }
  }
  inspect(root,"raw",true);
  if(found.length===0)throw Error("No recognized content:string job-log payload");
  if(found.some(v=>v.content!==found[0].content))throw Error("Conflicting job-log payload copies");
  return {log:found[0].content,payload_paths:found.map(v=>v.where)};
 }
 function consoleRecords(log){
  if(typeof log!=="string")throw Error("Decoded log string required");
  const records=[];
  for(const [lineIndex,line]of log.split("\n").entries()){
   const start=line.indexOf("{");if(start<0)continue;
   const json=line.slice(start);let parsed;try{parsed=parseTokens(json);}catch{continue;}
   if(parsed.value&&typeof parsed.value==="object"&&!Array.isArray(parsed.value))
    records.push({line:lineIndex+1,json,node:parsed.node,data:parsed.value});
  }
  return records;
 }
 function canonicalAbsolute(path){
  return typeof path==="string"&&path.startsWith("/")&&path!=="/"&&!path.endsWith("/")&&!path.includes("\\")&&!path.includes("\u0000")&&path.split("/").slice(1).every(p=>p!==""&&p!=="."&&p!=="..");
 }
 return {parseTokens,pythonReceipt,decodeRawJobLog,consoleRecords,canonicalAbsolute};
})();
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v,eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const arr=v=>Array.isArray(v)?v:[],obj=v=>v&&typeof v==="object"?v:{};
 const names=(a,b)=>a.length===b.length&&[...a].sort().join("\n")===[...b].sort().join("\n"),hex=s=>typeof s==="string"&&/^[0-9a-f]{64}$/.test(s);
 const p=textTools.parseTokens(x.planText).value,core=textTools.parseTokens(x.coreText).value,E=obj(x.expected),T=arr(p.targets);
 const decoded=textTools.decodeRawJobLog(x.rawText),rawRecords=textTools.consoleRecords(decoded.log),R=rawRecords.map(z=>z.data);
 C("decoded original is the exact raw tool payload",decoded.log===x.log);
 const batchRecords=R.filter(z=>z.schema==="p196-native667-ordered-target-original/v1"),b=obj(batchRecords[0]);
 C("bound plan object attachment",eq(x.plan,p));
 C("bound core object attachment",eq(x.core,core));
 C("bound final batch object attachment",eq(x.batch,b));
 C("bound decoded records attachment",eq(arr(x.records).map(z=>obj(z.data)),R));
 const only=s=>{const r=R.filter(z=>z.schema===s);C("exactly one "+s,r.length===1);return obj(r[0]);};
 const cp=only("p196-original666-selected378-byte-copy-receipt/v1"),rt=only("p196-native667-runtime-restoration/v1"),pre=only("p196-native667-static-resource-preflight/v1");
 C("one final batch projection",R.filter(z=>z.schema==="p196-native667-ordered-target-original/v1").length===1);
 const job={GITHUB_REF_NAME:"ci/ffba-four-cell-native667-20261223",GITHUB_RUN_ATTEMPT:"1",GITHUB_RUN_ID:String(E.run),GITHUB_SHA:E.candidate},jobsame=j=>j&&Object.keys(j).length===4&&Object.entries(job).every(([a,v])=>j[a]===v);
 const custody=textTools.parseTokens(x.custodyText).value,evidenceKeys=["activation_gate","activation_intent","acquisition_intent","acquisition_closure","run_metadata","job_metadata","artifact_metadata"];
 const identityShape=v=>v&&Number.isSafeInteger(v.bytes)&&v.bytes>0&&hex(v.sha256)&&typeof v.git_blob==="string"&&/^[0-9a-f]{40}$/.test(v.git_blob);
 C("exact pinned Root custody contract",identityShape(E.custodyIdentity)&&eq(H.id(x.custodyText),E.custodyIdentity)&&custody.schema==="p196-root-native667-intake-custody-contract/v1"&&custody.owner==="root"&&custody.status==="CLOSED_SINGLE_ORIGINAL_READY_FOR_INTAKE");
 C("complete custody evidence slots",names(Object.keys(obj(custody.evidence)),evidenceKeys)&&names(Object.keys(obj(x.custodyEvidence)),evidenceKeys));
 for(const name of evidenceKeys)C("exact durable custody evidence "+name,identityShape(custody.evidence?.[name])&&eq(H.id(x.custodyEvidence?.[name]),custody.evidence[name])&&custody.readbacks?.[name]===true);
 const boundRun=textTools.parseTokens(x.custodyEvidence.run_metadata).value,boundJob=textTools.parseTokens(x.custodyEvidence.job_metadata).value,boundArtifact=textTools.parseTokens(x.custodyEvidence.artifact_metadata).value;
 C("run metadata object bound to exact saved text",eq(x.run,boundRun));
 C("job metadata object bound to exact saved text",eq(x.job,boundJob));
 C("artifact metadata object bound to exact saved text",eq(x.artifact,boundArtifact));
 C("custody exact candidate and original tuple",custody.base===E.base&&custody.candidate===E.candidate&&custody.branch===job.GITHUB_REF_NAME&&custody.attempt===1&&custody.run_id===E.run&&custody.job_id===E.job&&eq(custody.plan_identity,E.planIdentity));
 C("custody exact artifact tuple",custody.artifact_id===E.artifactId&&custody.artifact_bytes===E.artifactBytes&&custody.artifact_sha256===E.artifactSha);
 C("qualified Root activation authority",custody.activation?.gate_status==="PASS"&&custody.activation?.unique_ref_creations===1&&custody.activation?.ref_observed_head===E.candidate&&custody.activation?.sole_parent===E.base&&custody.activation?.intent_persisted_before_ref===true);
 C("qualified Root original acquisition authority",custody.original?.tool==="mcp__codex_apps__github_fetch_workflow_job_logs"&&eq(custody.original?.request,{repo_full_name:"taco-jpg/p196-algorithm",job_id:E.job})&&custody.original?.endpoint_calls===1&&custody.original?.closed_forever===true&&custody.original?.intent_persisted_before_call===true);
 C("custody binds raw decoded and intent identities",eq(custody.original?.raw_identity,x.rawIdentity)&&eq(custody.original?.decoded_identity,x.logIdentity)&&eq(custody.evidence.acquisition_intent,x.intentIdentity)&&custody.readbacks?.raw_original===true&&custody.readbacks?.decoded_original===true);
 const completed=arr(b.completed_targets),k=completed.length,attempts=b.builder_call_attempts,full=k===14,admissible=[];
 C("preactivated exact original binding",custody.activation?.gate_status==="PASS"&&E.base==="06e9a03147735e8dfd2e812a95a642755785b9fc"&&E.candidate==="9a55796874e8f3f7dce3ba6a674c60a322e91057"&&E.run===52321849400&&E.job===161818347636);
 C("once-only original closed",x.calls===1&&x.closed===true&&x.rawReadback===true&&x.logReadback===true&&x.intentReadback===true);
 C("exact durable raw original",eq(H.id(x.rawText),x.rawIdentity)&&x.rawIdentity.git_blob===E.rawGit);
 C("exact durable decoded original",eq(H.id(x.log),x.logIdentity)&&x.logIdentity.git_blob===E.logGit);
 C("terminal exact run",x.run.id===E.run&&x.run.status==="completed"&&x.run.run_attempt===1&&x.run.head_sha===E.candidate&&x.run.head_branch===job.GITHUB_REF_NAME);
 C("terminal exact job",x.job.id===E.job&&x.job.run_id===E.run&&x.job.status==="completed"&&x.job.run_attempt===1);
 C("terminal run matches prefix",full?x.run.conclusion==="success":x.run.conclusion==="failure");
 const artifact=obj(x.artifact),artifactRun=obj(artifact.workflow_run),digest=typeof artifact.digest==="string"?artifact.digest.replace(/^sha256:/,""):"";
 C("exact persisted artifact",artifact.id===E.artifactId&&artifact.size_in_bytes===E.artifactBytes&&digest===E.artifactSha&&hex(digest)&&artifactRun.id===E.run&&artifactRun.head_sha===E.candidate&&artifact.expired===false);
 C("literal successful artifact upload",x.log.includes("Artifact ID "+artifact.id)&&x.log.includes("Final size is "+artifact.size_in_bytes+" bytes")&&x.log.includes("SHA256 digest of uploaded artifact zip is "+digest));
 C("exact actual final plan",eq(H.id(x.planText),E.planIdentity)&&H.id(x.planText).git_blob==="3fdc574adaf0352de7b542f0ca62489be035c996f2c66d723ad3572b35e1dbb4"&&b.plan_sha256===H.id(x.planText).sha256);
 C("exact accepted726 core",H.id(x.coreText).git_blob==="d34bc1d04f2a1c6a16d0eaeed6a978fb568fb174"&&core.pairs.length===726&&b.accepted_catalog_unchanged===726&&b.core_sha256===H.id(x.coreText).sha256);
 C("fixed14/157/93/377602 scope",T.length===14&&T.reduce((n,t)=>n+t.theorem_body_count,0)===157&&T.reduce((n,t)=>n+t.expected_audits.length,0)===93&&T.reduce((n,t)=>n+t.source_bytes,0)===377602);
 C("preflight passed without proof actions",pre.status==="PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES"&&pre.compiler_calls===0&&pre.checker_calls===0&&pre.payload_calls===0&&pre.project_imports===0);
 const provider=obj(arr(p.providers)[0]);
 C("one exact provider configuration",arr(p.providers).length===1&&provider.id==="original666"&&provider.pairs===378);
 for(const [key,value]of Object.entries(obj(provider.receipt_expected)))C("complete provider receipt expectation "+key,typeof cp[key]===typeof value&&eq(cp[key],value));
 for(const key of arr(provider.zero_counters))C("complete provider zero counter "+key,Number.isInteger(cp[key])&&cp[key]===0);
 const cpRecords=rawRecords.filter(z=>z.data.schema==="p196-original666-selected378-byte-copy-receipt/v1");
 C("unique raw provider receipt record",cpRecords.length===1&&eq(cpRecords[0]?.data,cp));
 const providerReceiptText=textTools.pythonReceipt(cpRecords[0].node),providerReceiptIdentity=H.id(providerReceiptText);
 C("runtime binds exact provider receipt bytes",rt.provider_receipt_sha256===providerReceiptIdentity.sha256);
 C("runtime binds exact provider transport identity",rt.transport_artifact_id===provider.receipt_expected.artifact_id&&rt.transport_artifact_sha256===provider.receipt_expected.actual_zip_sha256&&rt.runtime_transport===p.runtime.transport.kind);
 const runtimePin=obj(provider.runtime_archive),observedRuntime=obj(cp.runtime_archive);
 for(const key of ["relative","bytes","sha256","mode"])C("provider runtime archive identity "+key,typeof observedRuntime[key]===typeof runtimePin[key]&&observedRuntime[key]===runtimePin[key]);
 C("provider runtime exact original suffix and observed prefix",typeof cp.first_observed_archive_prefix==="string"&&observedRuntime.original_work_suffix===runtimePin.archive_suffix&&observedRuntime.member===cp.first_observed_archive_prefix+runtimePin.archive_suffix&&rt.runtime_archive_member===observedRuntime.member);
 const resultSuffix="/"+p.paths.new_target_work_child+"/original_result.json",resultPath=b.original_result_path;
 C("exact native result path suffix",textTools.canonicalAbsolute(resultPath)&&resultPath.endsWith(resultSuffix)&&resultPath.length>resultSuffix.length);
 const runnerTemp=resultPath.slice(0,-resultSuffix.length),providerRoot=runnerTemp+"/"+p.paths.provider_work_children.original666,expectedArchivePath=providerRoot+"/"+runtimePin.relative;
 C("runtime provider archive path join",textTools.canonicalAbsolute(runnerTemp)&&textTools.canonicalAbsolute(expectedArchivePath)&&rt.runtime_archive_path===expectedArchivePath);
 C("runtime complete tool paths",eq(rt.lean,{path:p.runtime.lean,sha256:p.runtime.lean_sha256})&&eq(rt.checker,{path:p.runtime.checker,sha256:p.runtime.checker_sha256}));
 C("runtime exact installer and authority",rt.installer_sha256===p.runtime.installer_sha256&&rt.installer_python_attempts===1&&rt.accepted_catalog_unchanged===726&&rt.accepted_object_reads===0&&rt.automatic_retry===false);
 C("provider exact378 pairs/runtime",cp.status==="PASS_BYTE_COPY_ORIGINAL666_SELECTED378_AND_RUNTIME_ONLY"&&cp.copied_pairs===378&&cp.copied_source_files===378&&cp.copied_object_files===378&&cp.copied_runtime_archives===1&&cp.opened_archive_member_bodies===757);
 C("provider exact original666 artifact",cp.artifact_id===18052514805&&cp.expected_zip_bytes===1214370421&&cp.actual_zip_sha256==="a1cd301f4f797d7e392e88ab4185484b2129e343c1bd1f7f054b98def540ed63");
 C("provider one download exact bytes",cp.download_attempts===1&&cp.selected_pair_bytes===319173515&&cp.selected_bytes===879590093);
 for(const q of ["compiler_calls","checker_calls","installer_calls","runtime_builds","accepted_replays","acceptance_assessments","old_intake_calls","original_log_reads","original_evidence_mutations"])C("provider zero "+q,cp[q]===0);
 C("provider no prior reassessment",cp.original666_gate_or_intake_reexecuted===false&&cp.new_acceptance_claim===false&&jobsame(cp.new_job));
 C("runtime restored unchanged",rt.status==="PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION"&&rt.installer_python_exit_code===0&&jobsame(rt.new_job));
 for(const q of ["compiler_calls","checker_calls","accepted_rebuilds","accepted_replays","runtime_builds","download_attempts","acceptance_assessments"])C("runtime zero "+q,rt[q]===0);
 C("runtime exact saved archive",rt.zip_sha256===p.runtime.zip_sha256&&rt.zip_bytes===p.runtime.zip_bytes&&rt.transport_artifact_id===18052514805);
 C("runtime exact binaries",rt.lean.sha256===p.runtime.lean_sha256&&rt.checker.sha256===p.runtime.checker_sha256);
 C("bounded ordered attempted prefix",k<=14&&Number.isInteger(attempts)&&(attempts===k||(!full&&attempts===k+1))&&eq(b.builder_targets,T.slice(0,attempts).map(t=>t.module)));
 C("batch terminal status",b.schema==="p196-native667-ordered-target-original/v1"&&(full?b.status==="PASS_14_NEW_TARGET_ORIGINALS_ROOT_INTAKE_PENDING":b.status==="FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED"));
 C("all old/new inputs unchanged",b.all378_and14_sources_tools_and_verified_prefix_unchanged===true&&b.all378_provider_pairs_runtime_zip_and_receipts_unchanged===true);
 C("no automatic acceptance",b.automatic_catalog_append===false&&b.root_intake_pending===true&&b.provider_union_pairs===378&&b.selected_accepted_pairs===378);
 C("exact closure/provider catalog",b.closure_sha256===p.authority.closure_sha256&&H.id(x.closureText).git_blob==="252c66d52c8596ea4a8727a30a4fb4cc7453cc99"&&b.closure_sha256===H.id(x.closureText).sha256&&b.provider_catalog_sha256===H.id(x.providerCatalogText).sha256&&b.provider_catalog_sha256===p.provider_catalog.sha256);
 C("exact unchanged binaries",b.tools_before?.lean?.sha256===p.runtime.lean_sha256&&b.tools_before?.checker?.sha256===p.runtime.checker_sha256&&eq(b.tools_before,b.tools_after));
 const leanCode=s=>{let out="",depth=0,quote=false,line=false;for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(line){if(c==="\n"){line=false;out+="\n";}continue;}if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}continue;}if(quote){if(c==="\\"){i++;continue;}if(c==='"')quote=false;continue;}if(c==='"'){quote=true;out+=" ";continue;}if(c==="-"&&n==="-"){line=true;i++;continue;}if(c==="/"&&n==="-"){depth=1;i++;continue;}out+=c;}if(depth||quote)throw Error("Unterminated Lean comment/string");return out;};
 const allowed=new Set(["propext","Classical.choice","Quot.sound"]);
 for(let i=0;i<k;i++){
  const t=T[i],r=obj(completed[i]),br=obj(r.original_builder_result),src=x.sources[t.module],sid=H.id(src),steps=arr(br.steps),stand=R.filter(z=>z.module===t.module&&!z.schema),done=stand.filter(z=>z.passed===true);
  C("target"+(i+1)+" exact success",r.position===i+1&&r.module===t.module&&r.status==="PASS_NEW_TARGET_ORIGINAL_ROOT_INTAKE_PENDING"&&r.source_sha256===t.source_sha256);
  C("target"+(i+1)+" complete source",sid.sha256===t.source_sha256&&sid.git_blob===t.source_git_blob&&sid.bytes===t.source_bytes);
  C("target"+(i+1)+" no prohibited proof constructs",!/(^|\W)(sorry|admit|axiom|native_decide)(\W|$)/m.test(leanCode(src)));
  C("target"+(i+1)+" exact direct imports",eq(src.split("\n").filter(z=>z.startsWith("import ")).map(z=>z.slice(7).trim()),t.direct_imports));
  C("target"+(i+1)+" original job",jobsame(r.new_job)&&r.selected_accepted_pairs===378&&r.accepted_catalog_unchanged===726);
  C("target"+(i+1)+" original inputs",r.accepted_inputs_sources_tools_predecessors_unchanged===true&&r.automatic_retry===false);
  C("target"+(i+1)+" builder success",br.passed===true&&br.axiom_audit_passed===true&&br.module===t.module&&br.source_sha256===t.source_sha256&&br.source_unchanged===true);
  C("target"+(i+1)+" exact builder tools",br.lean_sha256===p.runtime.lean_sha256&&br.checker_sha256===p.runtime.checker_sha256);
  C("target"+(i+1)+" same compiled object",hex(r.object_sha256)&&r.object_sha256===br.olean_sha256&&Number.isSafeInteger(r.object_bytes)&&r.object_bytes>0&&typeof r.object_path==="string"&&r.object_path.endsWith("/"+t.module.replaceAll(".","/")+".olean")&&br.source===r.object_path.replace(/\.olean$/,".lean"));
  C("target"+(i+1)+" two bounded successful steps",steps.length===2&&steps[0].name==="compile"&&steps[1].name==="official_kernel_replay"&&steps.every(z=>z.exit_code===0&&Number.isFinite(z.seconds)&&z.seconds>=0&&z.seconds<=1200&&Number.isFinite(z.maxrss_kib)&&z.maxrss_kib>0&&z.maxrss_kib<8388608&&hex(z.log_sha256)));
  C("target"+(i+1)+" single-thread exact compile",eq(steps[0]?.command,[p.runtime.lean,"-j1","-o",r.object_path,br.source]));
  C("target"+(i+1)+" same-object official replay",eq(steps[1]?.command,[p.runtime.checker,t.module])&&steps[1]?.log_sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
  C("target"+(i+1)+" complete standalone steps match",stand.filter(q=>["compile","official_kernel_replay"].includes(q.name)).length===steps.length&&steps.every(z=>stand.filter(q=>{const {module,...step}=q;return module===t.module&&eq(step,z);}).length===1));
  C("target"+(i+1)+" standalone success matches",done.length===1&&eq(done[0],{module:t.module,passed:true,receipt:r.original_builder_receipt?.path,axioms:r.axioms})&&hex(r.original_builder_receipt?.sha256));
  C("target"+(i+1)+" exact public audit names",names(Object.keys(obj(r.axioms)),t.expected_audits)&&names(Object.keys(obj(br.axioms)),t.expected_audits)&&names(arr(r.expected_audits),t.expected_audits));
  for(const n of t.expected_audits)C("clean audit "+n,Array.isArray(r.axioms?.[n])&&eq(r.axioms[n],br.axioms?.[n])&&r.axioms[n].every(a=>allowed.has(a)));
  C("target"+(i+1)+" only earlier fresh verified dependencies",arr(r.new_predecessor_objects).length===i&&arr(r.new_predecessor_objects).every((q,j)=>q.module===completed[j].module&&q.object_sha256===completed[j].object_sha256&&q.object_bytes===completed[j].object_bytes));
  admissible.push({ordinal:727+i,module:t.module,imports:t.direct_imports,source_sha256:t.source_sha256,source_git_blob:t.source_git_blob,source_bytes:t.source_bytes,object_sha256:r.object_sha256,object_bytes:r.object_bytes,theorem_bodies:t.theorem_body_count,public_audits:t.expected_audits.length,original_builder_receipt:r.original_builder_receipt,original_builder_result:br,axioms:r.axioms});
 }
 let firstFailure=null;
 if(attempts===k+1){
  const f=obj(b.active_target),t=T[k];
  C("failed/incomplete exact next source",f.position===k+1&&f.module===t.module&&f.source_sha256===t.source_sha256&&f.status==="FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED");
  C("failed/incomplete target excluded",!completed.some(z=>z.module===t.module));
  firstFailure={position:k+1,module:t.module,source_git_blob:t.source_git_blob,source_sha256:t.source_sha256,original_builder_result:f.original_builder_result??null,original_builder_receipt:f.original_builder_receipt??null,accepted:false};
 }else C("no unrecorded active target",b.active_target===null||b.active_target===undefined);
 C("remaining sources unattempted",T.slice(attempts).every(t=>!arr(b.builder_targets).includes(t.module)&&!R.some(z=>z.module===t.module&&(["compile","official_kernel_replay"].includes(z.name)||z.passed===true))));
 C("declared original result hash retained",hex(b.original_result_sha256));
 const pass=checks.every(r=>r.pass);
 return {schema:"p196-root-native667-strict-original-intake/v1",status:pass?(full?"PASS_ALL14_TARGET_ORIGINALS_ACCEPTED":"PASS_VERIFIED_PREFIX_ONLY_ACCEPTED"):"FAIL_NO_ACCEPTANCE",checks_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks,accepted_before:726,accepted_after:pass?726+k:726,admitted:pass?admissible:[],first_failure:firstFailure,completed_observed:k,attempts_observed:attempts,unattempted:T.slice(attempts).map(t=>({position:t.position,module:t.module,source_sha256:t.source_sha256})),original:{run:E.run,job:E.job,attempt:1,candidate:E.candidate,endpoint_calls:x.calls,endpoint_closed_forever:x.closed,raw:x.rawIdentity,log:x.logIdentity,intent:x.intentIdentity},artifact:x.artifact,declared_artifact_result_sha256:b.original_result_sha256,console_projection_is_not_artifact_result:true,custody_contract:H.id(x.custodyText),raw_log_payload_paths:decoded.payload_paths,provider_receipt_reconstruction:{identity:providerReceiptIdentity,console_line:cpRecords[0].line,method:"TOKEN_PRESERVING_PYTHON_SORT_KEYS_INDENT2_PLUS_NEWLINE"},P196:"UNRESOLVED",unrestricted_First228:"UNRESOLVED",original196_entry:"UNRESOLVED"};
 }catch(error){
  const failure={name:"required input or binding is malformed",pass:false,detail:error instanceof Error?error.message:String(error)};
  checks.push(failure);
  return {schema:"p196-root-native667-strict-original-intake/v1",status:"FAIL_NO_ACCEPTANCE",checks_count:checks.length,passed:checks.filter(r=>r.pass).length,failed:checks.filter(r=>!r.pass),checks,accepted_before:726,accepted_after:726,admitted:[],input_error:failure.detail,intake_evidence_not_accepted:true};
 }
}