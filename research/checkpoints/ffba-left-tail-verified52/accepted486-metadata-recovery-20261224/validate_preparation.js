function validate486Recovery(c,sha256,utf8,stable) {
 const checks=[]; const ok=(name,pass)=>checks.push({name,passed:!!pass}); const eq=(a,b)=>stable(a)===stable(b);
 ok("successful470 baseline exact source",sha256(c.baseline_script)==="c59cf325f6d243c780c5f859a4ca435a87e8197c2aa5510c8247138fdd8c198f");
 ok("successful470 baseline exact workflow",sha256(c.baseline_workflow)==="45d316a7ba1ea157c4fa373d9e0e7ed7b948b5d37d616709d3926d3939fa9d90");
 let s=c.baseline_script;
 for(const q of c.script_changes){ok("script substitution count:"+q.old,s.split(q.old).length-1===q.occurrences);s=s.split(q.old).join(q.new);}
 ok("metadata program identifier-only successor",s===c.script&&utf8(c.script).length===13913);
 let w=c.baseline_workflow;
 for(const q of c.workflow_changes){ok("workflow substitution count:"+q.old,w.split(q.old).length-1===q.occurrences);w=w.split(q.old).join(q.new);}
 ok("exactly12 declared workflow substitutions",c.workflow_changes.length===12&&w===c.workflow);
 const i=c.inputs,pins=i.expected_published_files;
 ok("original33 artifact identity",eq(i.artifact,{id:17847905705,bytes:462905302,sha256:"45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21"}));
 ok("original33 run/job/head",i.original_run===51783003146&&i.original_job===160086570292&&i.original_head==="0325dc076d45ad3a13f0bc15eb7cfa9d6c181e24");
 ok("unknown actual inventory counts remain null",i.expected_counts.zip_members===null&&i.expected_counts.prior_history_members===null);
 ok("actual original33 scope and partition",eq(i.expected_counts,{zip_members:null,prior_history_members:null,prior_accepted_pairs:470,targets:33,requested_endpoint_audits:68,passed:16,endpoint_audits:38,failed:3,blocked:14,published_sources:321,published_intake:845,published_controls:27,stdout_receipts:24}));
 ok("1193 exact original published pins",Object.keys(pins).length===1193);
 const sourceTree=new Map(c.actual_source_tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const r of c.source_binding.actual_tree_file_readbacks){
  ok("source publication pin:"+r.relative_path,eq(pins["published_sources/"+r.relative_path],{bytes:r.bytes,sha256:r.sha256}));
  const e=sourceTree.get(r.relative_path);ok("actual source tree:"+r.relative_path,e&&e.sha===r.git_blob_sha&&e.size===r.bytes);
 }
 ok("source321 exact closure",sourceTree.size===321&&c.source_binding.actual_tree_file_readbacks.length===321);
 for(const r of c.intake_binding.files)ok("unchanged intake pin:"+r.relative_path,eq(pins["published_intake/"+r.relative_path],{bytes:r.bytes,sha256:r.sha256}));
 ok("prior845 actual subtree retained",c.actual_intake_subtree==="1ca4a5fdffc854649561005445a91607288cac80"&&c.intake_binding.files.length===845&&c.intake_binding.subtree===c.actual_intake_subtree);
 for(const r of c.controls){const name=r.path.startsWith(".github/")?"workflow.yml.txt":r.path.split("/completion33-hosted-20261224/")[1];ok("control publication pin:"+name,eq(pins["published_controls/"+name],{bytes:r.bytes,sha256:r.sha256}));ok("fresh control bytes:"+name,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);}
 ok("all27 controls include exact original workflow",c.controls.length===27&&eq(pins["published_controls/workflow.yml.txt"],{bytes:utf8(c.original_workflow).length,sha256:sha256(c.original_workflow)}));
 ok("seven separate supplemental activation records",i.supplemental_git_activation_evidence.files.length===7&&i.supplemental_git_activation_evidence.original_zip_members===false);
 for(const r of c.supplemental){ok("supplemental Git bytes:"+r.path,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);ok("supplemental pin:"+r.path,eq(i.supplemental_git_activation_evidence.files.find(x=>x.path===r.path),{path:r.path,blob:r.blob,bytes:r.bytes,sha256:r.sha256}));}
 ok("24 original complete receipts",Object.keys(i.original_receipt_pins).length===24&&c.receipts.length===24);
 for(const r of c.receipts)ok("original receipt:"+r.path,eq(i.original_receipt_pins[r.path],{bytes:r.bytes,sha256:r.sha256})&&i.recorded_member_hashes[r.path]===r.sha256&&sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);
 ok("original plan pin",i.recorded_member_hashes["plan.json"]==="9a2096f709ddbe8432914b8718acbfb61c4b22cd1a99c6198b32794378c3af20");
 ok("original470 runtime manifest pin",i.recorded_member_hashes["accepted470.json"]==="6828adda6b9df20c90d7d259574defb09cbc1a53f59ae01517654604646febce");
 ok("original trusted builder",i.recorded_member_hashes["trusted_build.py"]==="28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00");
 ok("exact core470 and486 bytes",sha256(c.core470_text)===i.accepted470_core_sha256&&sha256(c.core486_text)===i.accepted486_core_sha256);
 const old=JSON.parse(c.core470_text).pairs,now=JSON.parse(c.core486_text).pairs;
 ok("exact ordered470 prefix plus16",old.length===470&&now.length===486&&eq(old,now.slice(0,470)));
 ok("independent805 acceptance checks",c.acceptance_validation.checks_count===805&&c.acceptance_validation.failures.length===0&&c.acceptance_validation.endpoint_audits===38&&eq(c.acceptance_validation.derived_new_pairs,now.slice(470)));
 ok("new immutable binding context",c.bindings.accepted486_core_sha256===i.accepted486_core_sha256&&c.bindings.individual_passes===16&&c.bindings.individual_endpoint_audits===38&&c.bindings.gate_sha256===i.original_gate_sha256&&c.bindings.original33_capture_receipt_sha256===i.prior_custody.capture_receipt_sha256);
 ok("one backing transfer Library pending",i.prior_custody.original_transfer_calls===1&&i.prior_custody.backing_file_id==="file_00000000c63891f582815035ead5d28c"&&i.prior_custody.library_create_calls===0&&i.prior_custody.library_file_id===null);
 ok("script refuses all object/cache reads",c.script.includes('not name.endswith((".olean", ".ilean", ".pyc"))')&&c.script.includes('"__pycache__" not in PurePosixPath(name).parts')&&c.script.includes('"object_member_reads":0'));
 ok("only original metadata stdlib imports",c.script.match(/^import .+$/gm).every(l=>/^import (argparse|hashlib|json|stat|zipfile)$/.test(l))&&c.script.match(/^from .+$/gm).every(l=>/^from pathlib import /.test(l)));
 ok("full archive digest before ZIP member reads",c.script.indexOf("file_digest(archive_path) == spec")<c.script.indexOf("with zipfile.ZipFile"));
 ok("central-directory and metadata guards unchanged",c.script.includes("len(infos) <= 20000")&&c.script.includes("info.file_size <= 16 * 1024**2")&&c.script.includes("expanded_text <= 160 * 1024**2")&&c.script.includes("total <= 3 * 1024**3")&&c.script.includes("Duplicate ZIP names")&&c.script.includes("ZIP symlink")&&c.script.includes("Encrypted ZIP member"));
 ok("byte limit assessment remains separate from unknown discovery",c.budget.limit_changed===false&&c.budget.limit_bytes===167772160&&c.budget.known_subtotal_bytes===145223138&&c.budget.remaining_bytes_before_unknown_current_roots_diagnostics_and_repeated_reads===22549022&&c.budget.actual_inventory_observed===false);
 ok("blocking hosted AST precedes archive read",c.workflow.indexOf("ast.parse")<c.workflow.indexOf("module.download_artifact"));
 ok("all workflow input pins current",c.workflow.includes(sha256(stable(i)))&&c.workflow.includes(sha256(c.script)));
 ok("same pinned downloader current source",sha256(c.downloader_source)==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"&&c.downloader_blob==="81f4341a476852ff688651c7265bfc33fc511e0c");
 ok("fresh metadata branch only",c.workflow.includes("research/ffba-accepted486-metadata-recovery-20261224")&&!c.workflow.includes("workflow_dispatch")&&!c.workflow.includes("ffba-completion33.yml"));
 ok("read-only permissions and no persisted credentials",c.workflow.includes("contents: read\n  actions: read")&&c.workflow.includes("persist-credentials: false"));
 ok("unchanged single-thread host process memory/time bounds",c.workflow.includes("ulimit -v 1048576")&&c.workflow.includes("timeout-minutes: 8")&&c.workflow.includes("timeout-minutes: 20"));
 ok("failure and always preservation retained",c.script.includes('"FAILED_METADATA_RECOVERY"')&&(c.workflow.match(/if: always\(\)/g)||[]).length===2);
 ok("full length and hash framing unchanged",c.workflow.includes("RECEIPT_SHA256 ")&&c.workflow.includes("RECEIPT_UTF8_BYTES ")&&c.workflow.includes("BEGIN_FULL_RECEIPT ")&&c.workflow.includes("END_FULL_RECEIPT "));
 ok("archive reader CLI only no intake calls",!c.workflow.includes("intake_reuse")&&!c.workflow.includes("elan-init")&&!c.workflow.includes("lean4checker")&&c.workflow.includes("--artifact")&&c.workflow.includes("--inputs")&&c.workflow.includes("--output"));
 return {schema:"p196-accepted486-metadata-recovery-preparation-validation/v1",status:checks.every(x=>x.passed)?"PASS_CLOUD_SOURCE_DATA_BINDINGS_RUNTIME_PENDING":"REJECT",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,native_python_ast:"NOT_EXECUTED_ENVIRONMENT_OFFLINE",hosted_ast:"PENDING_BLOCKING_WORKFLOW_STEP",artifact_reads:0,compiler_calls:0,checker_calls:0,intake_calls:0,accepted_rows_calls:0,prepare_calls:0,read_intake_calls:0,numeric_queries:0,ref_updates:0};
}
