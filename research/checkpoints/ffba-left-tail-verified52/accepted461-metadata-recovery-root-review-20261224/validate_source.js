function review461Metadata(c,sha,bytes){
 const checks=[];const ok=(name,pass)=>checks.push({name,passed:!!pass});const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const substitution={"444":"461","439":"444","original30":"original31","Original30":"Original31","ORIGINAL30":"ORIGINAL31","completion30":"completion31"};
 ok("Successful444 baseline script SHA",sha(c.baselineScript)==="f35186e83c8e32adaeaab77f86080aa5e56c9dfa0c3c0ed8a1a81224f15626ed");
 ok("Successful444 baseline workflow SHA",sha(c.baselineWorkflow)==="7e0335dc9e4dcaf2bb3844e6e10a02cf11bc5ce6c4d60909231d3cf27ffc1e93");
 ok("Recovery program identifier-only successor",c.script===c.baselineScript.replace(/444|439|original30|Original30|ORIGINAL30|completion30/g,k=>substitution[k]));
 let expected=c.baselineWorkflow;
 for(const r of c.lineage.workflow_exact_substitutions){ok("Declared workflow occurrence "+r.from,expected.split(r.from).length-1===r.occurrences);expected=expected.split(r.from).join(r.to);}
 ok("Exactly13 reviewed workflow substitutions",c.lineage.workflow_exact_substitutions.length===13&&expected===c.workflow);
 const i=c.inputs,pins=i.expected_published_files,seen=new Set();
 for(const r of c.source.actual_tree_file_readbacks){const key="published_sources/"+r.relative_path;seen.add(key);ok("Original source metadata "+r.relative_path,eq(pins[key],{bytes:r.utf8_bytes,sha256:r.sha256}));}
 for(const r of c.intake.files){const key="published_intake/"+r.relative_path;seen.add(key);ok("Accepted444 intake metadata "+r.relative_path,eq(pins[key],{bytes:r.bytes,sha256:r.sha256}));}
 for(const r of c.controlRows){const raw=c.controlTexts[r.path],key="published_controls/"+r.path;seen.add(key);ok("Original31 exact control "+r.path,typeof raw==="string"&&bytes(raw)===r.bytes&&eq(pins[key],{bytes:bytes(raw),sha256:sha(raw)}));}
 seen.add("published_controls/workflow.yml.txt");
 ok("Original31 proof workflow preserved",eq(pins["published_controls/workflow.yml.txt"],{bytes:bytes(c.originalWorkflow),sha256:sha(c.originalWorkflow)}));
 ok("All889 metadata pins accounted for",seen.size===889&&Object.keys(pins).length===889&&Object.keys(pins).every(k=>seen.has(k)));
 ok("Original artifact exact",eq(i.artifact,{id:17841401048,bytes:392606497,sha256:"e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848"}));
 ok("Original run job head exact",i.original_run===51765564354&&i.original_job===160030557938&&i.original_head==="d3c742cb6c50ffeeef4e63277ffe66cbcfbc6687");
 ok("Original partitions preserved",i.expected_counts.passed===17&&i.expected_counts.failed===6&&i.expected_counts.blocked===22&&i.expected_counts.endpoint_audits===28&&i.expected_counts.targets===45&&i.expected_counts.prior_accepted_pairs===444&&i.expected_counts.requested_endpoint_audits===80);
 ok("Archive discoveries not invented",i.expected_counts.zip_members===null&&i.expected_counts.prior_history_members===null&&i.unknown_before_recovery.includes("plan_utf8_bytes"));
 ok("Prior444 exact core",sha(c.core444)===i.accepted444_core_sha256);
 ok("Current461 exact core",sha(c.core461)===i.accepted461_core_sha256&&c.core461===c.packageCore);
 const p444=JSON.parse(c.core444).pairs,p461=JSON.parse(c.core461).pairs;
 ok("Old444 order and identities retained",eq(p444,p461.slice(0,444))&&p461.length===461);
 ok("Original gate exact",sha(c.gateRaw)===i.original_gate_sha256);
 ok("Original independent review exact",sha(c.independentRaw)===i.independent_acceptance_review_sha256);
 ok("Original root review exact",sha(c.rootReviewRaw)===i.root_original_review_sha256);
 ok("All28 full original receipts included",Object.keys(i.original_receipt_pins).length===28&&Object.keys(c.receipts).length===28);
 for(const [path,r] of Object.entries(c.receipts)){ok("Original stdout receipt "+path,eq(i.original_receipt_pins[path],{bytes:bytes(r.raw),sha256:sha(r.raw)})&&i.recorded_member_hashes[path]===sha(r.raw));}
 ok("Original plan pin retained",i.recorded_member_hashes["plan.json"]==="3c115a222648168df9c5a9fe006a5b260ca97cfe8afde2462b4a98b6a62430ae");
 ok("Original accepted444 runtime manifest pin retained",i.recorded_member_hashes["accepted444.json"]==="631d4f5e5a4e0a2e67abc81e90c6b14cb4b443ba38ec01267d133bd62a653cdf");
 for(const r of c.publication.files){
   const raw=c.packageTexts[r.path],t=c.subtree.tree.find(z=>z.path===r.path.split("/").pop());
   ok("Ten exact candidate bytes "+r.path,typeof raw==="string"&&sha(raw)===r.sha256&&bytes(raw)===r.utf8_bytes);
   if(!r.path.startsWith(".github/"))ok("Candidate tree member "+r.path,t?.sha===r.git_blob_sha&&t?.size===r.utf8_bytes&&t?.mode==="100644");
 }
 ok("Actual candidate exact parent and tree",c.commit.sha===c.publication.commit&&c.commit.tree.sha===c.publication.tree&&c.commit.parents.length===1&&c.commit.parents[0].sha===c.publication.sole_parent);
 const nw=c.currentWorkflows.tree.find(x=>x.path==="ffba-accepted461-metadata-recovery.yml");
 ok("Only one workflow added",c.currentWorkflows.tree.length===c.oldWorkflows.tree.length+1&&c.oldWorkflows.tree.every(r=>c.currentWorkflows.tree.some(s=>r.path===s.path&&r.sha===s.sha)));
 ok("Actual workflow blob exact",nw?.sha==="2a60bf276c0622c5ffb0a70628d14f8f9ad24d2c"&&nw?.size===6795);
 ok("Blocking AST validation precedes download",c.workflow.indexOf("ast.parse")<c.workflow.indexOf("module.download_artifact"));
 ok("Full archive digest verified before ZIP reads",c.script.indexOf("file_digest(archive_path) == spec")<c.script.indexOf("with zipfile.ZipFile"));
 ok("No object reads",c.script.includes('not name.endswith((".olean", ".ilean", ".pyc"))')&&c.script.includes('"object_member_reads":0'));
 ok("Metadata only imports",c.script.match(/^import .+$/gm).every(x=>/^import (argparse|hashlib|json|stat|zipfile)$/.test(x))&&c.script.match(/^from .+$/gm).every(x=>/^from pathlib import /.test(x)));
 ok("Bounded metadata read and no execution",c.script.includes("info.file_size <= 16 * 1024**2")&&c.script.includes("expanded_text <= 160 * 1024**2")&&!/\b(subprocess|os\.system|eval|exec)\s*\(/.test(c.script));
 ok("No proof or intake calls and no acceptance change",["compiler_calls","checker_calls","intake_calls","accepted_rows_calls","numeric_queries"].every(k=>i[k]===0)&&i.accepted_count_changed===false&&i.new_original_proof_execution===false);
 ok("Read-only permissions and narrow push branch",c.workflow.includes("permissions:\n  contents: read\n  actions: read")&&c.workflow.includes("research/ffba-accepted461-metadata-recovery-20261224")&&!c.workflow.includes("workflow_dispatch"));
 ok("Errors preserved and artifacts saved always",c.script.includes('"FAILED_METADATA_RECOVERY"')&&(c.workflow.match(/if: always\(\)/g)||[]).length===2);
 return {schema:"p196-accepted461-metadata-root-source-validation/v1",status:checks.every(r=>r.passed)?"PASS":"REJECT",checks,check_count:checks.length,scope:"CLOUD_SOURCE_BINDINGS_AND_BASELINE_COMPARISON_ONLY",native_ast:"PENDING_BLOCKING_HOSTED_STEP",compiler_calls:0,checker_calls:0,intake_calls:0,artifact_transfers:0};
}
