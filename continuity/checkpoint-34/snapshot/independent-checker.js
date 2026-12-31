return function reviewPublishedSnapshotData(H,T,B){
"use strict";
let conditions=0;const groups={};function need(v,group,label){conditions++;groups[group]=(groups[group]||0)+1;if(v!==true)throw Error(group+":"+label);}
function stable(x){return JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.entries(v).sort(([a],[b])=>a.localeCompare(b))):v);}
const eq=(a,b)=>stable(a)===stable(b),R={};
for(const[role,r]of Object.entries(B.records)){const p=H.pin(r.complete_utf8);for(const k of["bytes","git_blob","sha256"])need(p[k]===r.identity[k],"whole",role+":"+k);R[role]=r.complete_utf8;}
const C=JSON.parse(R.catalog),I=JSON.parse(R["records/inspection.json"]),L=JSON.parse(R["archive/zip-layout.json"]),O=JSON.parse(R["records/outer-inventory.json"]);
const root=JSON.parse(R["actual-root"]),commit=JSON.parse(R["actual-commit"]),ref=JSON.parse(R["actual-ref"]),G=JSON.parse(R["Root-generic-result"]);
need(H.pin(R.catalog).git_blob==="c93bdc7456d9cc35fa3f48f4a9623d931f50a8ad","fixed","catalog");
need(H.pin(R["records/inspection.json"]).git_blob==="79ad643ef5937383397d2ea39ffc926b4df3cb1f","fixed","whole-inspection");
need(H.pin(R["original-log"]).git_blob==="8bba4d9aae0560fd5e12253c534a725c22c15bb3","fixed","whole-original-recovery-log");
need(commit.sha==="d20fe14ad91f996a165086de6845eb06b6f86c70"&&commit.tree.sha==="00d574c64da5a96f96dbe651b633b95881e9e18d","actual","custody-commit-root");
need(eq(commit.parents.map(x=>x.sha),["82b533b36b1a1373db1abef4647ef51fc08902b3"]),"actual","sole-accepted-CP33-parent");
need(ref.ref==="refs/heads/organization/strong-snapshot-data-checkpoint34"&&ref.object.sha===commit.sha&&ref.object.type==="commit","actual","fresh-published-ref");
need(root.sha===commit.tree.sha&&root.truncated===false&&T(H,root.tree).sha===root.sha,"actual","whole-root-hash");
const leaves={};
for(const e of root.tree){
 if(e.type==="blob"){need(e.path==="catalog.json"&&e.mode==="100644"&&e.sha===H.pin(R.catalog).git_blob&&e.size===H.pin(R.catalog).bytes,"tree","catalog-leaf");continue;}
 need(["archive","records","snapshot"].includes(e.path)&&e.type==="tree"&&e.mode==="040000","tree","exact-root-directory");
 const d=JSON.parse(R["tree:"+e.path]);need(d.sha===e.sha&&d.truncated===false&&T(H,d.tree).sha===e.sha,"tree","whole-subdirectory:"+e.path);
 for(const f of d.tree){const p=e.path+"/"+f.path;need(f.type==="blob"&&f.mode==="100644"&&!f.path.includes("/")&&!Object.hasOwn(leaves,p),"tree","exact-unique-leaf:"+p);leaves[p]=f;}
}
need(Object.keys(leaves).length===116&&C.listed_file_count===116&&eq(Object.keys(leaves).sort(),Object.keys(C.files).sort()),"tree","complete-116-catalog-leaves");
let listed=0;
for(const[p,pin]of Object.entries(C.files)){const f=leaves[p];need(f.sha===pin.git_blob&&f.size===pin.bytes,"tree","whole-mode-blob-size:"+p);need(/^[0-9a-f]{64}$/.test(pin.sha256),"tree","declared-sha:"+p);listed+=pin.bytes;}
need(listed===C.listed_file_bytes&&listed===724256425,"tree","exact-listed-byte-accounting");
for(const[role,raw]of Object.entries(R))if(C.files[role])need(eq(H.pin(raw),C.files[role]),"whole","catalog-content-join:"+role);
need(C.original.artifact_id===18310324554&&C.original.run_id===52882675665&&C.original.job_id===163714995267&&C.original.attempt===1,"original","exact-original-producer");
need(C.original.head==="57663e160bcb5b699ee6a0e520456dfc02141c2d"&&C.original.archive.bytes===694531060&&C.original.archive.sha256==="21692d02db047f66db3846d78d090acad881386edbaeacba87504ef5d160e0be","original","exact-original-archive");
need(C.original_zip.bytes===C.original.archive.bytes&&C.original_zip.sha256===C.original.archive.sha256&&eq(C.original_zip,O.archive)&&eq(C.original_zip,L.original),"layout","whole-archive-identities");
need(C.representation==="exact-stored-members-and-layout"&&L.representation===C.representation&&C.exact_original_ZIP_inverse===true,"layout","exact-stored-representation");
need(O.all_CRC_verified===true&&O.all_member_identities_verified===true&&O.members.length===84&&C.original.outer_members===84,"outer","complete-executed-outer-census");
need(C.parts.length===83&&I.parts.length===83&&eq(C.parts,I.parts),"outer","all83-part-identities");
let compressed=0;
for(let n=0;n<83;n++){
 const p=C.parts[n],path="snapshot/"+p.name;
 need(p.name==="build-progress.part-"+String(n).padStart(4,"0")+".bin","outer","exact-part-order:"+n);
 need(eq(C.files[path],{bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256}),"outer","actual-part-leaf:"+n);
 need(p.bytes===(n<82?8388608:6635429),"outer","finite-part-bytes:"+n);compressed+=p.bytes;
}
need(compressed===694501285&&C.compressed.bytes===compressed&&eq(C.compressed,I.compressed),"outer","compressed-part-total");
const seenOuter=new Set();
for(const m of O.members){need(!seenOuter.has(m.path)&&m.method===0&&m.payload_end-m.payload_start===m.identity.bytes,"outer","unique-stored-member:"+m.path);seenOuter.add(m.path);
 need(eq(C.files["snapshot/"+m.path],m.identity),"outer","payload-Git-identity:"+m.path);
 need(Number.isInteger(m.crc32)&&m.crc32>=0&&m.crc32<=4294967295,"outer","recorded-CRC32:"+m.path);
}
need(seenOuter.has("build-progress.index.json")&&eq(C.files["snapshot/build-progress.index.json"],C.snapshot_index),"outer","exact-index-member");
need(eq(L.outer_member_inventory,O.members),"layout","whole-outer-record-join");
need(L.segments.length===169&&Object.keys(L.files).length===85,"layout","complete-layout-domain");
for(const[p,pin]of Object.entries(L.files))need(eq(pin,C.files[p]),"layout","layout-file-actual-leaf:"+p);
let offset=0;const coverage={};
for(const s of L.segments){
 need(Number.isSafeInteger(s.offset)&&Number.isSafeInteger(s.bytes)&&s.bytes>0&&s.offset===offset&&Number.isSafeInteger(s.source_offset)&&s.source_offset>=0,"layout","ordered-gap-free-segment");
 const p=L.files[s.path];need(!!p&&s.source_offset+s.bytes<=p.bytes,"layout","bounded-exact-source-slice");
 (coverage[s.path]??=[]).push([s.source_offset,s.bytes]);offset+=s.bytes;
}
need(offset===C.original_zip.bytes,"layout","whole-archive-span");
for(const[p,pin]of Object.entries(L.files)){const spans=(coverage[p]||[]).sort((a,b)=>a[0]-b[0]);let at=0;for(const[start,n]of spans){need(start===at,"layout","source-coverage-no-gap-or-reuse:"+p);at+=n;}need(at===pin.bytes,"layout","complete-source-coverage:"+p);}

need(eq(C.inspection,H.pin(R["records/inspection.json"]))&&eq(C.zip_layout,H.pin(R["archive/zip-layout.json"])),"inspection","published-whole-records");
need(I.schema==="p196.strong-snapshot-data-inspection.v1"&&I.status==="COMPLETE_ORIGINAL_TRANSPORT_INSPECTION_ONLY","inspection","typed-data-only-status");
need(I.member_count===17191&&I.member_bytes===2990707499&&I.observed_members.length===I.member_count&&C.member_count===I.member_count&&C.member_bytes===I.member_bytes,"inspection","complete-counts");
const pathOK=p=>typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.endsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&p.split("/").every(s=>s!==""&&s!=="."&&s!=="..");
const observed={},dirs=new Set();let clearBytes=0,cacheMembers=0;
for(const m of I.observed_members){
 need(pathOK(m.path)&&!Object.hasOwn(observed,m.path),"members","unique-safe-name:"+m.path);
 need(Number.isSafeInteger(m.bytes)&&m.bytes>=0&&/^[0-9a-f]{64}$/.test(m.sha256),"members","whole-body-identity:"+m.path);
 observed[m.path]=m;clearBytes+=m.bytes;if(m.path.startsWith("cache/"))cacheMembers++;
}
need(clearBytes===2990707499&&cacheMembers===17160,"members","complete-clear-and-cache-counts");
need(I.cache_census.directories.length===1230&&Object.keys(I.cache_census.files).length===17159,"cache","complete-census-counts");
for(const d of I.cache_census.directories){need(pathOK(d)&&!dirs.has(d)&&!Object.hasOwn(I.cache_census.files,d),"cache","unique-directory:"+d);dirs.add(d);}
for(const[p,f]of Object.entries(I.cache_census.files)){
 const m=observed["cache/"+p];need(pathOK(p)&&!!m&&f.bytes===m.bytes&&f.sha256===m.sha256&&["0o644","0o600"].includes(f.mode),"cache","exact-file:"+p);
 const parents=p.split("/");parents.pop();while(parents.length){need(dirs.has(parents.join("/")),"cache","complete-parent:"+p);parents.pop();}
}
const marker="cache/p196-final-source-cache.json";
need(observed[marker].bytes===4046655&&!Object.hasOwn(I.cache_census.files,marker.slice(6)),"cache","self-marker-separate-from-own-census");
need(Object.keys(observed).filter(p=>p.startsWith("cache/")&&!Object.hasOwn(I.cache_census.files,p.slice(6))).length===1,"cache","sole-extra-marker");
need(Object.keys(I.retained_originals).length===9,"retained","nine-complete-control-records");
for(const[p,pin]of Object.entries(I.retained_originals)){
 const m=observed[p],actual="records/retained-"+p.replaceAll("/","--");
 need(!!m&&m.bytes===pin.bytes&&m.sha256===pin.sha256&&eq(C.files[actual],pin),"retained","observed-and-actual-custody:"+p);
}
for(const field of["capture","snapshot_index","snapshot_manifest"])need(eq(I[field],C[field]),"inspection","catalog-join:"+field);
need(eq(C.files["records/snapshot-manifest.json"],I.snapshot_manifest),"inspection","whole-snapshot-manifest-actual-leaf");
need(I.candidate.commit==="b283d2db20630113f53ca5f8ceff7d8212218480"&&I.candidate.tree==="4efae2793ddcbb93993fda3933a239dbdb728546","scope","original-candidate-only");
need(I.cache_source.candidate_commit===I.candidate.commit&&I.cache_source.candidate_tree===I.candidate.tree&&I.cache_source.binding_sha256===I.binding.sha256,"scope","cache-source-binding");
need(eq(I.compiler_policy.compiler_argv_prefix,["-j1","-s65536","-DElab.async=false","-DwarningAsError=true"])&&eq(I.compiler_policy.checker_argv_prefix,[])&&I.compiler_policy.competing_thread_options==="rejected-before-native","scope","unchanged-strong-policy");
need(eq(I.runtime_key.compiler_policy,I.compiler_policy),"scope","runtime-policy-equality");
need(I.fresh_replays_required===7492&&I.literal_audits_required===5&&I.accepted_unchanged_required===0&&I.inherited_replay_acceptance===false,"scope","fresh-native-obligations");
need(I.native_input_admission==="SEPARATE_TYPED_CONSUMER_REQUIRED","scope","separate-typed-consumer");
for(const x of[C,I])for(const field of["native_acceptance","payload_execution","private_restore"])need(x[field]===false,"scope","no-"+field);
for(const x of[C,I])for(const field of["Root_snapshot_DATA","current_ownership","native_input_authority"])need(x[field]===null,"scope","unissued-"+field);
const F=JSON.parse(R["records/original-canonical.json"]),FD=JSON.parse(R["records/Root-failure-DATA.json"]);
need(eq(H.pin(R["records/original-canonical.json"]),I.canonical_failure)&&eq(I.retained_originals["evidence/canonical-verification.json"],I.canonical_failure),"failure","exact-retained-failure");
need(F.status==="timed-out"&&F.returncode===-9&&F.runner_exit_code===124&&F.timeout_seconds===18480&&F.native_acceptance==="not-assessed","failure","failed-native-remains-failed");
need(F.run.GITHUB_RUN_ID===String(C.original.run_id)&&F.run.GITHUB_SHA===C.original.head&&F.source.commit===I.candidate.commit&&F.source.tree===I.candidate.tree,"failure","original-source-and-producer");
need(FD.status==="ACCEPTED_COMPLETE_FAILED_ATTEMPT_DATA_ONLY"&&eq(H.pin(R["records/Root-failure-DATA.json"]),C.accepted_failure_DATA),"failure","prior-failed-DATA-reuse-only");
const old=JSON.parse(R["records/old-reader-cases.json"]),cur=JSON.parse(R["records/current-receiver-cases.json"]),admit=JSON.parse(R["records/case-admission.json"]);
need(eq(admit.old_reader,H.pin(R["records/old-reader-cases.json"]))&&eq(admit.current_receiver,H.pin(R["records/current-receiver-cases.json"]))&&admit.old_cases===32&&admit.new_cases===40&&admit.total===72&&admit.native_acceptance===false,"cases","whole-admission-joins");
for(const[q,n]of[[old,32],[cur,40]]){
 need(q.status==="PASS"&&q.expected===n&&q.run===n&&q.failed===0&&q.exact_case_domain===true&&q.cases.length===n,"cases","complete-case-report:"+n);
 need(q.native_acceptance===false&&q.native_execution===false&&q.network_requests===0,"cases","no-case-network-native:"+n);
 const names=new Set();for(const c of q.cases){need(/^test[0-9]{2}_/.test(c.name)&&!names.has(c.name)&&c.status==="PASS","cases","each-case:"+c.name);names.add(c.name);}
}
need(old.original_artifact_requests===0&&cur.original_endpoint_requests===0&&cur.skipped===0,"cases","no-case-original-request");
need(cur.producer.run_id==="52950443415"&&cur.producer.head==="6f1983334a73831ce12fb43330c999d59295cb2c"&&cur.producer.attempt==="1","cases","actual-recovery-producer");
const S=JSON.parse(R["records/Root-SOURCE.json"]),A=JSON.parse(R["records/Root-INPUT.json"]),oldA=JSON.parse(R["baseline-Root-INPUT"]),P=JSON.parse(R["records/preflight.json"]);
need(eq(H.pin(R["records/Root-SOURCE.json"]),A.source_approval)&&eq(A.source_approval,G.Root_SOURCE)&&eq(H.pin(R["records/Root-INPUT.json"]),G.Root_INPUT),"controls","whole-source-input-actual-activation");
need(G.status==="PASS_EXACT_PARENT_ONLY_REBASE_AND_FRESH_ACTUAL_TREE"&&G.candidate.commit===C.current_recovery.head&&G.candidate.parent===A.activation_parent.commit&&G.candidate.parent_tree===A.activation_parent.tree,"controls","Root-executed-generic-checker-reuse");
const oldParent=oldA.activation_parent;oldA.activation_parent=A.activation_parent;need(eq(oldA,A),"controls","only-two-parent-strings");need(oldParent.commit==="f76fe96a9ae9e5914cce479c60a75745444a90ab","controls","original-reviewed-parent");
need(A.activation_ref==="refs/heads/main"&&A.actor==="sodium-qed"&&A.actor_id==="128518157"&&A.current_ownership===null&&A.native_input_authority===null&&A.native_acceptance===false,"controls","main-actor-and-no-native-authority");
need(A.acquisition.original_ZIP_gets===1&&A.acquisition.original_prior_requests===0&&A.acquisition.automatic_retry===false&&A.acquisition.native_execution===false,"controls","original-single-use-source-grant");
need(A.publication.ref===ref.ref&&A.publication.expected_ref===null&&A.publication.mode==="CREATE_NEW_REF_ONLY"&&eq(A.publication.ordered_parents,[{commit:commit.parents[0].sha,tree:"fd414ea37813f49ce07632985a33c44469cbbe2a"}]),"controls","only-new-custody-ref");
need(P.before_original_acquisition===true&&P.fresh_parent_and_absence===true&&P.new_ref===ref.ref&&P.expected_ref===null&&eq(P.parent,A.publication.ordered_parents[0]),"controls","published-preflight");
for(const name of["configuration.json","durable_build_progress.py","inspect_snapshot_data.py","snapshot_zip.py","recover_snapshot_data.py","test_snapshot_recovery.py","test_durable_build_progress.py"])need(eq(S.files[name],C.files["records/source-"+name]),"controls","accepted-runtime-leaf:"+name);
need(eq(cur.helper,S.files["recover_snapshot_data.py"])&&eq(cur.tests,S.files["test_snapshot_recovery.py"])&&cur.tests.git_blob==="d3ce585c6ab163da3e8af21a73bf9a719eb4b376","cases","exact-corrected-fixture");
const lines=R["original-log"].split("\n").map(s=>s.replace(/^\uFEFF?/,"").replace(/^\d{4}-\d\d-\d\dT\S+Z /,"")),passed=[];
for(let n=0;n<lines.length;n++){
 const m=lines[n].match(/\b(test[0-9]{2}_[a-z0-9_]+)\s+\(.+\)\s+\.\.\.\s+ok$/);if(m)passed.push(m[1]);
 if(lines[n].startsWith("test25_duplicate_member_refuses (__main__.OwnedReceiverCases.test25_duplicate_member_refuses) ... ")){
  need(lines[n].endsWith("UserWarning: Duplicate name: 'build-progress.part-0000.bin'")&&lines[n+1]==="  return self._open_to_write(zinfo, force_zip64=force_zip64)"&&lines[n+2]==="ok","log","exact-warning-interleaved-case25");passed.push("test25_duplicate_member_refuses");
 }
}
need(passed.length===72&&new Set(passed).size===72&&eq(passed.slice(0,32).sort(),old.cases.map(c=>c.name).sort())&&eq(passed.slice(32).sort(),cur.cases.map(c=>c.name).sort()),"log","all72-individual-pass-lines");
need(lines.filter(s=>/^Ran 32 tests in /.test(s)).length===1&&lines.filter(s=>/^Ran 40 tests in /.test(s)).length===1&&lines.filter(s=>s==="OK").length===2,"log","two-complete-unittest-outcomes");
const terminalLines=lines.filter(s=>/^\{"complete_publication":\s*true,/.test(s));
need(terminalLines.length===1,"log","one-printed-terminal-envelope");const terminal=JSON.parse(terminalLines[0]);
need(terminal.complete_publication===true&&terminal.status==="PASS_DATA_CUSTODY_ONLY"&&terminal.stage==="complete-data-only-custody"&&terminal.terminal.git_blob==="94cbc63518cc0ad3b9a06baebdce98289b62ede5"&&terminal.terminal.bytes===23288,"log","printed-terminal-identity-only");
const failedFetch=JSON.parse(R["terminal-404-observation"]);
need(failedFetch.isError===true&&failedFetch.structuredContent.error_code==="NOT_FOUND"&&failedFetch.structuredContent.error_data.status==="404","qualification","terminal-whole-body-unavailable");
need(lines.some(s=>s.includes("Final size is 756812950 bytes. Artifact ID is 18323584540"))&&lines.some(s=>s==="SHA256 digest of uploaded artifact zip is 560b9ebf11333ebd790b4cfa5a68571804d254b502c9c32135ba4a9cb3e47520"),"log","fallback-complete-artifact-receipt");
return {
 schema:"p196.strong-snapshot-published-DATA.independent-review-result.v1",status:"PASS_CATALOG_INSPECTION_CASES_AND_ACTUAL_GIT_TREE",conditions,groups,
 actual:{commit:commit.sha,tree:root.sha,ref:ref.ref,ordered_parents:commit.parents.map(x=>x.sha),leaves:117,catalog_listed_leaves:116,catalog_listed_bytes:listed},
 original:C.original,whole_archive_identity:C.original_zip,stored_parts:83,outer_members:84,inner_members:17191,inner_bytes:clearBytes,cache_census_files:17159,cache_census_directories:1230,retained_originals:9,actual_cases:72,
 independent_whole_records:Object.fromEntries(Object.entries(B.records).map(([k,v])=>[k,v.identity])),
 evidence_reuse:{Root_executed_independent_rebase_checker:H.pin(R["Root-generic-result"]),source_executed_full_payload_census_and_CRC:true,source_executed_full_binary_blob_readbacks:true},
 qualification:["Complete 117-leaf actual Git tree and all whole selected record identities were checked independently.","All 17191 inner census rows, 17159 cache file joins, 1230 directory entries, nine retained control identities, and exact archive-layout spans were checked independently.","This review did not refetch the 694531060-byte original archive or 83 binary part bodies; complete payload CRC/hash/readback evidence is reused from the reviewed source execution and published records.","The printed terminal identity is retained as computed-only: ordinary Git lookup returned 404, so no complete terminal body is claimed.","Original native timeout remains timed-out. The 7492 fresh kernel replays and five literal audits remain required by a separately admitted typed consumer."],
 terminal:{identity:terminal.terminal,complete_body_read:false,ordinary_Git_lookup:"404_NOT_FOUND"},
 original_endpoint_requests_by_reviewer:0,ref_updates_by_reviewer:0,native_execution:false,native_acceptance:false,current_ownership:null,native_input_authority:null,private_restore:false
};
};
