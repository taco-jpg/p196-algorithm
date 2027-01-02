return function(H,T,INPUTraw,rawByRole){
"use strict";
let conditions=0;const native=[],links=[];
function need(v,label){conditions++;if(!v)throw Error("archive95-review: "+label);}
function object(v){return v!==null&&typeof v==="object"&&!Array.isArray(v);}
function canonical(v){if(Array.isArray(v))return v.map(canonical);if(object(v))return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canonical(v[k])]));return v;}
function same(a,b){return JSON.stringify(canonical(a))===JSON.stringify(canonical(b));}
function encode(v){return JSON.stringify(canonical(v),null,2)+"\n";}
const INPUT=JSON.parse(INPUTraw),get=k=>rawByRole[k];
need(INPUT.schema==="p196.archive95.independent-input.v1"&&same(Object.keys(rawByRole).sort(),Object.keys(INPUT.roles).sort()),"complete exact review role domain");
for(const [role,pin]of Object.entries(INPUT.roles))need(typeof get(role)==="string"&&same(H.pin(get(role)),pin),"whole selected role "+role);
function row(e){const out={path:e.path,mode:e.mode,type:e.type,sha:e.sha};if(e.type==="blob")out.size=e.size;return out;}
function rows(es){return es.map(row).sort(T.compare);}
function map(es){const m={};for(const e of rows(es)){need(!Object.hasOwn(m,e.path),"unique native entry");need(e.path!==""&&!e.path.includes("/")&&!/[\0\r\n\\]/.test(e.path)&&e.path!=="."&&e.path!=="..","native basename");need(/^[0-9a-f]{40}$/.test(e.sha)&&((e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&["100644","100755","120000"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0)),"complete native typed tuple");m[e.path]=e;}return m;}
function actualProvider(record){need(object(record)&&typeof record.complete_provider_utf8==="string"&&same(H.pin(record.complete_provider_utf8),record.identity),"whole actual provider identity");const p=JSON.parse(record.complete_provider_utf8);need(same(p,record.parsed)&&p.truncated===false&&T.treeId(p.tree)===p.sha,"complete actual provider/hash");return p;}
function lane(label,count,expectedParent,expectedCommit,expectedTree,expectedFiles){
 const W=JSON.parse(get(label+":work")),A=JSON.parse(get(label+":actual")),C=JSON.parse(get(label+":fresh_commit")),R=JSON.parse(get(label+":fresh_root"));
 need(same(H.pin(get(label+":work")),A.work),"actual selected work");need(W.operations.length===count&&A.operations.length===count&&same(W.operations,A.operations),"exact whole operation correspondence");
 need(W.base.commit===expectedParent&&same(A.parent,W.base)&&A.commit===expectedCommit&&A.tree===expectedTree&&A.files===expectedFiles,"selected immutable source boundary");
 need(W.expected_tree===expectedTree&&W.expected_files===expectedFiles&&W.base.files+count===expectedFiles,"additive count equation");
 need(C.sha===expectedCommit&&C.tree.sha===expectedTree&&same(C.parents.map(p=>p.sha),[expectedParent]),"fresh sole-parent commit");
 need(get(label+":fresh_commit")===A.actual_commit.complete_provider_utf8&&same(H.pin(get(label+":fresh_commit")),A.actual_commit.identity),"fresh actual whole commit correspondence");
 const operations={};const expectedDirs=new Set([""]);
 for(const op of W.operations){need(op.before===null&&(!Object.hasOwn(op,"kind")||op.kind==="A")&&op.after.mode==="100644"&&op.after.type==="blob"&&Number.isSafeInteger(op.after.bytes)&&op.after.bytes>=0&&/^[0-9a-f]{40}$/.test(op.after.git_blob),"exact immutable A operation");T.validatePath(op.path);need(!Object.hasOwn(operations,op.path),"unique destination");operations[op.path]=op;let d=T.split(op.path)[0];while(d){expectedDirs.add(d);d=T.split(d)[0];}}
 need(same(Object.keys(W.directories).sort(),[...expectedDirs].sort())&&same(Object.keys(A.complete_actual_directory_providers).sort(),[...expectedDirs].sort()),"all and only affected whole directories");
 let sized=0,literal=0;const actualDirs={};
 for(const path of [...expectedDirs].sort((a,b)=>b.length-a.length)){
  const d=W.directories[path],p=actualProvider(A.complete_actual_directory_providers[path]);actualDirs[path]=p;
  need(d.path===path&&d.after_sha===p.sha&&same(rows(d.after_entries),rows(p.tree)),"complete actual afterimage "+path);sized+=p.tree.length;
  let before;
  if(d.before_sha===null){need(d.provider===null&&d.before_entries.length===0,"actual new-directory absence");before={};}
  else{need(typeof d.provider==="string","whole native beforeimage");const q=JSON.parse(d.provider);need(q.sha===d.before_sha&&q.truncated===false&&T.treeId(q.tree)===q.sha&&same(rows(q.tree),rows(d.before_entries)),"complete original native directory");before=map(q.tree);}
  const expected={...before},after=map(p.tree),touched=new Set();
  for(const [name,op]of Object.entries(d.leaves)){need(operations[op.path]&&same(operations[op.path],op)&&T.split(op.path)[0]===path&&T.split(op.path)[1]===name&&!Object.hasOwn(before,name),"exact added leaf and original absence");expected[name]={path:name,mode:op.after.mode,type:op.after.type,sha:op.after.git_blob,size:op.after.bytes};touched.add(name);}
  for(const [name,child]of Object.entries(d.children)){need(W.directories[child]&&T.split(child)[0]===path&&T.split(child)[1]===name,"exact affected child path");const c=W.directories[child];if(c.before_sha===null)need(!Object.hasOwn(before,name),"new child absent in native parent");else need(before[name]?.type==="tree"&&before[name].sha===c.before_sha,"original child chain");expected[name]={path:name,mode:"040000",type:"tree",sha:c.after_sha};touched.add(name);}
  need(same(rows(Object.values(expected)),rows(p.tree))&&T.treeId(Object.values(expected))===d.after_sha,"whole native forward "+path);
  const back={...after};for(const name of touched){if(Object.hasOwn(before,name))back[name]=before[name];else delete back[name];}
  need(same(rows(Object.values(back)),rows(d.before_entries))&&(d.before_sha===null?Object.keys(back).length===0:T.treeId(Object.values(back))===d.before_sha),"whole native inverse "+path);
  for(const [name,value]of Object.entries(before))if(!touched.has(name)){need(same(after[name],value),"literal sibling "+path+"/"+name);literal++;}
 }
 need(actualDirs[""].sha===expectedTree&&same(R,actualDirs[""])&&get(label+":fresh_root")===A.complete_actual_directory_providers[""].complete_provider_utf8,"fresh complete root is exact actual root");
 for(const protectedName of ["lean","tools",".github","research","docs"]){const b=map(W.directories[""].before_entries)[protectedName],a=map(actualDirs[""].tree)[protectedName];need(b&&same(a,b),"literal protected top-level subtree "+protectedName);}
 need(A.native_acceptance===false&&A.main_published===false,"preservation does not grant native/main acceptance");
 const summary={label,before:W.base,after:{commit:expectedCommit,tree:expectedTree,files:expectedFiles},additions:count,directories:expectedDirs.size,actual_typed_rows:sized,literal_siblings:literal,all_prior_leaves_literal:W.base.files,full_inverse:true};native.push(summary);
 return {W,A,operations,actualDirs};
}
const tailPrefix="reproduction/repository-history/later-main-624/original-archive/",failurePrefix="reproduction/verification/lean-build-failures/unused-hypotheses/",checkoutPrefix="reproduction/verification/checkout-failures/later-source-additions/";
const a=lane("archive82",82,"762c013262b849649be6f33f5887ad9e69fbd24b","ee80b77d232f02345b9be32bc017e1b943f3cc2d","d712050d262b2c533ff5af79e3e80766c88e59b9",155591);
const b=lane("archive13",13,"ee80b77d232f02345b9be32bc017e1b943f3cc2d","a379fd35cf22f07f52a5dce733d815d71ce88fde","f9aadb72bf0a94b1d879544679d36b2c6736586f",155604);
need(a.W.operations.filter(op=>op.path.startsWith(tailPrefix)).length===64&&a.W.operations.filter(op=>op.path.startsWith(failurePrefix)).length===18&&b.W.operations.every(op=>op.path.startsWith(checkoutPrefix)),"three separate exact physical subject domains");
const allOps={...a.operations,...b.operations};
for(const [role,raw]of Object.entries(rawByRole))if(role.startsWith("body:")){const path=role.slice(5),op=allOps[path],p=H.pin(raw);need(op&&op.after.git_blob===p.git_blob&&op.after.bytes===p.bytes,"whole installed support body "+path);}
function body(prefix,name){return get("body:"+prefix+name);}
const tm=JSON.parse(body(tailPrefix,"MANIFEST.json")),tr=JSON.parse(body(tailPrefix,"RESTORATION.json")),fm=JSON.parse(body(failurePrefix,"ARCHIVE.json")),fr=JSON.parse(body(failurePrefix,"RESTORATION.json")),fp=JSON.parse(body(failurePrefix,"REPAIR.json")),fn=JSON.parse(body(failurePrefix,"REFUSALS.json"));
const cm=JSON.parse(body(checkoutPrefix,"ARCHIVE.json")),cr=JSON.parse(body(checkoutPrefix,"RESTORATION.json")),cn=JSON.parse(body(checkoutPrefix,"REFUSALS.json")),ci=JSON.parse(body(checkoutPrefix,"LOCAL_INTEGRITY.json"));
need(tm.schema==="p196.tail624.original-history-archive.v1"&&tm.parts.length===60&&tm.original_zip.whole_git_blob_hosted===false&&tm.compressed.whole_git_blob_hosted===false,"tail complete parts-only representation");
let cursor=0,carrierBytes=0;for(let i=0;i<tm.parts.length;i++){const p=tm.parts[i],op=allOps[tailPrefix+p.path];need(p.index===i&&p.path==="archive-parts/part-"+String(i).padStart(3,"0")+".b64"&&p.compressed_start===cursor&&p.compressed_end===cursor+p.compressed_bytes,"exact ordered compressed range");need(op&&op.after.git_blob===p.carrier.git_blob&&op.after.bytes===p.carrier.bytes,"actual tail carrier membership");need(same(tr.parts[i].carrier,p.carrier)&&tr.parts[i].decoded.bytes===p.compressed_bytes&&tr.parts[i].decoded.sha256===p.compressed_sha256&&tr.parts[i].compressed_start===p.compressed_start&&tr.parts[i].compressed_end===p.compressed_end,"qualified actual restoration part correspondence");cursor=p.compressed_end;carrierBytes+=p.carrier.bytes;}
need(cursor===125048042&&carrierBytes===166730864&&same(tr.totals,tm.totals)&&tr.status==="PASS_EXACT_OFFLINE_BYTES_NO_EXTRACTION"&&tr.gzip.single_member===true,"complete tail restoration record");
for(const [key,rec]of [["compressed",tr.gzip],["original_zip",tr.original_zip]])need(rec.complete_readback===true&&same(rec.identity,{bytes:tm[key].bytes,sha256:tm[key].sha256,git_blob:tm[key].git_blob}),"complete tail whole identity");
need(same(tr.reader,H.pin(body(tailPrefix,"recover_archive.py")))&&same(tr.manifest,H.pin(body(tailPrefix,"MANIFEST.json")))&&tr.extraction===false&&tr.program_execution===false&&tr.original_endpoint_requests===0,"exact offline reader/restoration scope");
const local=JSON.parse(get("local_common06_restoration")),local13=JSON.parse(get("local_checkout_restoration"));
for(const [prefix,m,r,localR,n]of [[failurePrefix,fm,fr,local,10],[checkoutPrefix,cm,cr,local13,3]]){
 need(m.parts.length===n&&r.parts===n&&localR.status==="PASS"&&localR.carriers.length===n,"complete local restoration input domain");
 for(let i=0;i<n;i++){const part=m.parts[i],op=allOps[prefix+part.path];need(part.index===i&&op&&op.after.git_blob===part.carrier.git_blob&&op.after.bytes===part.carrier.bytes&&same(localR.carriers[i],{path:part.path,identity:part.carrier}),"all local verified carriers are actual physical leaves");}
 need(same(r.original_zip,m.original_zip)&&same(localR.restoration.original_zip,m.original_zip)&&same(localR.manifest,H.pin(body(prefix,"ARCHIVE.json"))),"exact local original ZIP whole identities");
 need(localR.all_original_member_CRCs_verified===true&&localR.original_endpoint_requests===0&&localR.archive_extracted===false&&localR.native_acceptance===false,"actual local bounded preservation, no execution credit");
}
need(local.original_members===737&&local13.original_members===44&&fm.status==="FAILED_NATIVE_BUILD_PRESERVED_NO_NATIVE_ACCEPTANCE"&&cm.status==="FAILED_BEFORE_NATIVE_COMPILATION","distinct exact failed-run statuses");
for(const [name,pin]of [["compile-stdout.log",fm.compiler_stdout],["job.log",fm.complete_original_LOG]])need(allOps[failurePrefix+name].after.git_blob===pin.git_blob&&allOps[failurePrefix+name].after.bytes===pin.bytes,"preserved complete original failure stream identity");
need(same(fp.actual_restoration,H.pin(body(failurePrefix,"RESTORATION.json")))&&same(fp.actual_refusals,H.pin(body(failurePrefix,"REFUSALS.json")))&&fn.count===5&&fn.failures===0&&fn.cases.every(c=>c.status==="REFUSED_WITHOUT_OUTPUT_OVERWRITE"),"literal five failure-reader refusals");
need(cn.cases.length===3&&cn.failures===0&&cn.cases.every(c=>c.status==="REFUSED")&&cn.native_credit===0&&ci.zip_members===44&&ci.all_crc_verified===true,"literal three checkout-reader refusals and complete CRC receipt");
need(fp.failed_run.id===53313093516&&fp.failed_run.job===165135062128&&fp.failed_run.artifact===18476771217&&fp.full_fresh_dependency_closure===54&&fp.native_verification==="PENDING_SEPARATE_FRESH_RUN"&&fp.unaccepted_partial_product===18475729789&&fp.unaccepted_partial_product_inherited===false,"source repair remains pending and failed partial product uncredited");
need(same(fp.source_changes,{modified_files:2,inserted_bytes:30,unchanged_written_headers:23,unchanged_queries:3}),"exact qualified source repair summary");
const repair=JSON.parse(get("repair_actual")),review=JSON.parse(get("repair_independent")),current=repair.lanes.current;
need(same(H.pin(get("repair_actual")),fp.actual_installations)&&same(H.pin(get("repair_independent")),fp.independent_actual)&&review.status==="PASS_NO_SUBMITTED_ACTUAL_INSTALLATION_FINDING"&&review.native_compilation===false&&review.official_kernel_replay===false,"qualified independent two-source actual evidence reused");
need(current.commit===a.W.base.commit&&current.tree===a.W.base.tree&&current.files===a.W.base.files&&current.lean_tree===map(a.W.directories[""].before_entries).lean.sha,"exact repaired parent joins archive transition");
const selectedRepairLeaves={"lean/P196/DigitCarry/Flux/CentreBoundaryFlux/Physical.lean":{mode:"100644",type:"blob",git_blob:"9e34d95e938f7ad8da399511be43a70b8294af01",bytes:11798},"lean/P196/DigitCarry/RunDynamics/BandBudgets/EvenBase.lean":{mode:"100644",type:"blob",git_blob:"80678cfcffeb868b5fc4deab220b7fb0d0e630b4",bytes:2607}};
const repairDirs={};for(const [path,record]of Object.entries(current.actual_native_providers))repairDirs[path]=actualProvider(record);
for(const [path,typed]of Object.entries(selectedRepairLeaves)){let d=T.split(path)[0],name=T.split(path)[1],p=repairDirs[d];need(p&&same(row(map(p.tree)[name]),{path:name,mode:typed.mode,type:typed.type,sha:typed.git_blob,size:typed.bytes}),"current linked repaired source leaf");while(d){const parent=T.split(d)[0],child=T.split(d)[1];need(repairDirs[parent]&&map(repairDirs[parent].tree)[child]?.sha===repairDirs[d].sha,"complete source-link native chain");d=parent;}need(repairDirs[""].sha===a.W.base.tree,"source-link chain reaches selected actual parent");}
function resolve(from,to){const stack=T.split(from)[0].split("/").filter(Boolean);for(const part of to.split("/")){if(!part||part===".")continue;if(part===".."){need(stack.length>0,"relative link does not escape root");stack.pop();}else stack.push(part);}return stack.join("/");}
const allDirs={...a.actualDirs,...b.actualDirs};
for(const prefix of [tailPrefix,failurePrefix,checkoutPrefix]){const path=prefix+"README.md",raw=body(prefix,"README.md");for(const match of raw.matchAll(/\[[^\]]+\]\(([^)]+)\)/g)){const target=resolve(path,match[1]);need(Boolean(allOps[target]||allDirs[target]||selectedRepairLeaves[target]),"maintained relative link "+target);links.push({source:path,target,original:match[1]});}}
const exec=JSON.parse(body(checkoutPrefix,"execution.json")),bad=body(checkoutPrefix,"checkout-stdout.log");
need(exec.status==="FAILED_OR_INCOMPLETE"&&exec.error.message==="Typed whole native Git leaf"&&exec.phases.length===12&&bad.split("\0").filter(Boolean).length===20&&bad.split("\0").filter(x=>/\sBAD\t/.test(x)).length===8,"literal checkout failure twenty/eight diagnostic domain");
need(same(local13.failure_execution,H.pin(body(checkoutPrefix,"execution.json")))&&same(local13.failure_stdout,H.pin(bad))&&same(local13.failure_error,H.pin(body(checkoutPrefix,"driver-error.txt"))),"local original diagnostics join actual preserved leaves");
need(local13.actual_cases["antecedent-owned-cases.json"].ran===40&&local13.actual_cases["owned-cases.json"].ran===44,"prior actual fixtures remain qualified and separate");
return encode({schema:"p196.archive95.independent-result.v1",status:"PASS_NO_SUBMITTED_FINDING",conditions,input:H.pin(INPUTraw),native,maintained_links:links,source_reader_scope:{tail_reader: H.pin(body(tailPrefix,"recover_archive.py")),common06_reader:H.pin(body(failurePrefix,"restore_failure_archive.py")),checkout_reader:H.pin(body(checkoutPrefix,"restore_archive.py"))},local_restoration:{common06:H.pin(get("local_common06_restoration")),checkout:H.pin(get("local_checkout_restoration")),members:[737,44],archive_extraction:false},tail_restoration:{qualified_reuse:true,receipt:H.pin(body(tailPrefix,"RESTORATION.json")),carriers:60,original_zip_bytes:419580692,new_large_byte_pass:false},authorship_disclosure:"This reviewer authored the Tail624 history collector/review and the fresh21 caller. The current Root archive readers, physical A operations and actual native trees are reviewed independently here; historical semantic/runtime evidence is explicitly reused, not relabelled.",native_compilation:false,official_kernel_replay:false,research_program_execution:false,original_endpoint_requests:0,ref_writes:false,source_edits:false,final_current_origin_acceptance:false});
};
