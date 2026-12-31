return function verifyCurrent95Custody(H,T,I){
"use strict";
const checks=[], need=(v,k)=>{if(v!==true)throw Error(k);checks.push(k);};
const eq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
const cat=JSON.parse(I.catalog.complete_utf8),tree=JSON.parse(I.tree.complete_provider_utf8),commit=JSON.parse(I.commit.complete_provider_utf8);
need(eq(H.pin(I.catalog.complete_utf8),I.catalog.identity),"whole-catalog");
need(tree.sha==="89950121f26eac54517f43df6381f67bef13b637"&&tree.truncated===false&&T(H,tree.tree).sha===tree.sha,"actual-raw-root");
need(commit.sha==="0c6d666ed81e4d846fbfbdee3c4b617ba6ef4d70"&&commit.tree.sha===tree.sha&&commit.parents.length===1&&commit.parents[0].sha==="95b99480cbd0e666f3875c1b465ba8f831873f39","actual-detached-sole-parent");
const leaves=Object.fromEntries(tree.tree.map(e=>[e.path,e]));
need(tree.tree.length===22&&Object.keys(leaves).length===22&&tree.tree.every(e=>e.type==="blob"&&e.mode==="100644"),"exact22-leaf-domain");
const rows=[...Object.entries(cat.records).map(([path,identity])=>({path,identity})),...cat.selected_reports,...cat.archive_parts,{path:"catalog.json",identity:I.catalog.identity}];
need(rows.length===22&&new Set(rows.map(r=>r.path)).size===22,"complete-catalog-domain");
for(const r of rows){need(leaves[r.path]?.sha===r.identity.git_blob&&leaves[r.path]?.size===r.identity.bytes,"actual-leaf:"+r.path);if(I.records[r.path])need(eq(H.pin(I.records[r.path].complete_utf8),r.identity),"complete-small-record:"+r.path);}
let offset=0;for(const [n,r]of cat.archive_parts.entries()){need(r.path==="archive-part-"+String(n).padStart(4,"0")+".bin"&&r.offset===offset&&r.identity.bytes>0&&r.identity.bytes<=4194304,"contiguous-part:"+n);offset+=r.identity.bytes;}
need(cat.archive_parts.length===10&&offset===39730247,"complete-archive-byte-partition");
need(cat.original_archive.sha256==="f8588ced710d58addd139dc8be9c5693b97d6484730b812b1c7348d27cafa581"&&cat.original_archive.bytes===offset&&cat.complete_chunk_inverse===true,"accepted-runtime-whole-inverse");
const owned=JSON.parse(I.records["owned-cases.json"].complete_utf8),inventory=JSON.parse(I.records["complete-member-inventory.json"].complete_utf8),sources=JSON.parse(I.records["source-identities.json"].complete_utf8),measurement=JSON.parse(I.records["report-03.json"].complete_utf8),oldcases=JSON.parse(I.records["report-01.json"].complete_utf8),terminal=JSON.parse(I.records["report-05.json"].complete_utf8);
need(owned.expected===32&&owned.run===32&&owned.failed===0&&owned.skipped===0&&owned.status==="PASS"&&owned.cases.length===32,"actual32-without-skips");
need(owned.producer.run_id==="52957638051"&&owned.producer.head==="94aa5e1617de6a36621e4de58f81691cb1c7afd8"&&owned.producer.job==="custody"&&owned.producer.attempt==="1","same-job-owned-cases");
const expectedNames=[...I.test_source.matchAll(/^    def (test\d\d_[a-z0-9_]+)\(/gm)].map(m=>m[1]);
need(expectedNames.length===32,"whole-pinned-case-domain");
for(let n=0;n<32;n++)need(owned.cases[n].name===expectedNames[n]&&owned.cases[n].status==="PASS","exact-owned-case:"+n);
const expected={ "configuration.json":"7124c9d027941d95d5214719afc84e80e5aad970","recover_current95_custody.py":"0b5638c6a83ad46dad00a6abe3628427864c8782","test_current95_custody.py":"802184d354a7b050fe69792559b9b31459690807"};
for(const[k,p]of Object.entries(expected))need(sources.before[k].git_blob===p&&eq(sources.before[k],sources.after[k])&&eq(sources.after[k],owned.source_files[k]),"literal-current-runtime:"+k);
need(owned.source_files_unchanged===true&&H.pin(I.test_source).git_blob===expected["test_current95_custody.py"],"whole-owned-source");
need(inventory.regular_members===17&&inventory.directory_members===0&&inventory.members.length===17&&new Set(inventory.members.map(m=>m.path)).size===17,"complete17-member-domain");
need(inventory.all_member_CRC_checked===true&&cat.all_original_members_hashed===true&&cat.all_original_member_CRCs_checked===true,"accepted-runtime-complete-member-census");
let clear=0;for(const m of inventory.members){need(m.directory===false&&Number.isSafeInteger(m.CRC32)&&m.CRC32>=0&&m.CRC32<=4294967295&&Number.isSafeInteger(m.identity.bytes)&&m.identity.bytes>=0,"member-census:"+m.path);clear+=m.identity.bytes;}
need(clear===inventory.total_clear_bytes,"complete-clear-byte-accounting");
for(const r of cat.selected_reports){const m=inventory.members.find(x=>x.path===r.original_path);need(eq(m?.identity,r.identity)&&eq(H.pin(I.records[r.path].complete_utf8),r.identity),"whole-selected-member:"+r.original_path);}
need(oldcases.cases===20&&oldcases.passed===20&&oldcases.success===true&&oldcases.tests.length===20&&oldcases.tests.every(x=>x.pass===true),"original20-cases-retained");
need(measurement.complete_byte_inverse===true&&measurement.original_json_token_order_preserved===true&&measurement.normalized_identity.bytes===80503794&&measurement.original_identity.bytes===91517753&&measurement.capacity.actual_current95_whitespace_removed===11013959,"exact-original-normalization-measurement");
need(measurement.capacity.actual_composed_ledger===null&&measurement.capacity.future_production_INPUT===null&&measurement.capacity.publication_authorized===false&&measurement.native_acceptance===false,"conditional-measurement-limit");
need(terminal.complete===true&&terminal.production_DATA===null&&terminal.native_acceptance===false,"original-terminal-scope");
need(cat.current_owner===null&&cat.production_INPUT===null&&cat.actual_composed_ledger===null&&cat.private_restore===false&&cat.native_acceptance===false&&cat.ref_updates===0&&cat.normalized_standalone_blob_hosted===false,"custody-only-boundary");
const jobs=JSON.parse(I.jobs.complete_utf8).jobs,job=jobs.find(x=>x.id===163962429330);
need(job?.conclusion==="success"&&job.status==="completed"&&job.head_sha==="94aa5e1617de6a36621e4de58f81691cb1c7afd8"&&job.run_attempt===1,"actual-completed-job");
need(job.steps.every(x=>x.conclusion==="success"),"all-job-stages-success");
need(eq(H.pin(I.LOG.complete_utf8),I.LOG.identity),"whole-original-job-LOG");
const marker=I.LOG.complete_utf8.split("\n").find(x=>x.includes('"status": "PASS_DATA_CUSTODY_ONLY"')&&x.includes('"publication":'));
need(typeof marker==="string","observed-final-runtime-summary");
const observation=JSON.parse(marker.slice(marker.indexOf("{")));
need(observation.original_requests===1&&observation.ref_updates===0&&observation.stage==="complete"&&observation.publication.whole_blob_readbacks===22&&observation.publication.commit===commit.sha&&eq(observation.publication.catalog,I.catalog.identity),"complete-runtime-custody-join");
const a=I.artifacts.artifacts;need(a.length===1&&a[0].id===18327071401&&a[0].size_in_bytes===39892155&&a[0].digest==="sha256:f6ca6054cffc87c068caf4bb97445a545e8722c160a59512e6a46263e31ec37f"&&a[0].workflow_run.head_sha===job.head_sha,"observed-complete-output-artifact");
return {schema:"p196.current95-custody.Root-actual-review.v1",status:"PASS_ACTUAL_DATA_CUSTODY_ONLY",conditions:checks.length,checks,commit:commit.sha,tree:tree.sha,files:22,current_cases:32,original_cases:20,regular_members:17,clear_bytes:clear,archive_bytes:offset,archive_parts:10,complete_original_LOG:I.LOG.identity,catalog:I.catalog.identity,original_ZIP_requests:1,current_job_LOG_requests:1,output_ZIP_requests:0,computed_terminal_identity_only:observation.terminal,reused_binary_evidence:"The reviewed exact runtime read and hashed every member and every created blob, then verified the complete ordered archive inverse. Root independently read the entire small-record domain and actual commit/root; Root did not download the archive again.",current_owner:null,production_INPUT:null,private_restore:false,native_acceptance:false};
};