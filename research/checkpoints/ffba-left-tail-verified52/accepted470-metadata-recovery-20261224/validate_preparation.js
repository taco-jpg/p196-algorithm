function validate470Recovery(c,sha256,utf8,stable){
 const checks=[];const ok=(name,pass)=>checks.push({name,passed:!!pass});const eq=(a,b)=>stable(a)===stable(b);
 ok("successful461 baseline script exact",sha256(c.baseline_script)==="18c87c516dcbde5d51ba41b947323982627c16f2ee989f189e27b5dc4e566132");
 ok("successful461 baseline workflow exact",sha256(c.baseline_workflow)==="ff0f8a59e53462ebd81ca03cdf4286d52829386f17e4bb35f7687e4059c42a70");
 const sm={"461":"470","444":"461","original31":"original32","Original31":"Original32","ORIGINAL31":"ORIGINAL32","completion31":"completion32"};
 ok("recovery script exact identifier-only successor",c.script===c.baseline_script.replace(/461|444|original31|Original31|ORIGINAL31|completion31/g,k=>sm[k]));
 let w=c.baseline_workflow;for(const s of c.workflow_substitutions){ok("workflow exact substitution count: "+s.from,w.split(s.from).length-1===s.occurrences);w=w.split(s.from).join(s.to);}
 ok("workflow exactly13 declared substitutions",c.workflow_substitutions.length===13&&w===c.workflow);
 const i=c.inputs,pins=i.expected_published_files;
 ok("exact original32 archive",eq(i.artifact,{id:17844436344,bytes:422200168,sha256:"77a40f93258641836a6eabc4003abbcb9719b5189186d9bd47cc28145e4bf236"}));
 ok("actual original32 run and job",i.original_run===51774222974&&i.original_job===160058587514&&i.original_head==="b24412d17647cc2ce976ab7d4db0f4e34e173f71");
 ok("unknown inventory and history counts remain null",i.expected_counts.zip_members===null&&i.expected_counts.prior_history_members===null);
 ok("actual9/21/3/21 partition",eq(i.expected_counts,{zip_members:null,prior_history_members:null,prior_accepted_pairs:461,targets:33,requested_endpoint_audits:63,passed:9,endpoint_audits:21,failed:3,blocked:21,published_sources:176,published_intake:794,published_controls:23,stdout_receipts:17}));
 ok("993 original publication pins",Object.keys(pins).length===993);
 const sourceTree=new Map(c.actual_source_tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
 for(const r of c.source_binding.actual_tree_file_readbacks){
  ok("exact source publication pin: "+r.relative_path,eq(pins["published_sources/"+r.relative_path],{bytes:r.bytes,sha256:r.sha256}));
  const e=sourceTree.get(r.relative_path);ok("actual source tree blob and size: "+r.relative_path,e&&e.sha===r.git_blob_sha&&e.size===r.bytes);
 }
 ok("complete original source176",sourceTree.size===176&&c.source_binding.actual_tree_file_readbacks.length===176);
 for(const r of c.intake_binding.files)ok("unchanged original intake pin: "+r.relative_path,eq(pins["published_intake/"+r.relative_path],{bytes:r.bytes,sha256:r.sha256}));
 ok("prior794 actual subtree unchanged",c.actual_intake_subtree==="d57735422ff3ddb986a54053f14f2aa3562e9735"&&c.intake_binding.files.length===794&&c.intake_binding.subtree===c.actual_intake_subtree);
 for(const r of c.controls){const name=r.path.startsWith(".github/")?"workflow.yml.txt":r.path.split("/completion32-hosted-20261224/")[1];ok("original control pin: "+name,eq(pins["published_controls/"+name],{bytes:r.bytes,sha256:r.sha256}));ok("original control exact content: "+name,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);}
 ok("controls exactly23 with original workflow",c.controls.length===23&&eq(pins["published_controls/workflow.yml.txt"],{bytes:utf8(c.original_workflow).length,sha256:sha256(c.original_workflow)}));
 ok("six supplemental Git files are not ZIP claims",i.supplemental_git_activation_evidence.files.length===6&&i.supplemental_git_activation_evidence.original_zip_members===false);
 for(const r of c.supplemental){ok("supplemental exact Git bytes: "+r.path,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);ok("supplemental pin: "+r.path,eq(i.supplemental_git_activation_evidence.files.find(x=>x.path===r.path),{path:r.path,blob:r.blob,bytes:r.bytes,sha256:r.sha256}));}
 ok("17 original full receipts",Object.keys(i.original_receipt_pins).length===17&&c.receipts.length===17);
 for(const r of c.receipts)ok("original receipt bytes: "+r.path,eq(i.original_receipt_pins[r.path],{bytes:r.bytes,sha256:r.sha256})&&i.recorded_member_hashes[r.path]===r.sha256&&sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);
 ok("original plan pin",i.recorded_member_hashes["plan.json"]==="e18d90092fc7f4d7b1ad634bf258fede58e1114c9bb1a0a37e2b6643830796c1");
 ok("original accepted461 manifest pin",i.recorded_member_hashes["accepted461.json"]==="9ba3bfab9644cd8a1b8a3270d62720861792aa7801948947688503a70ef787f9");
 ok("unchanged trusted builder",i.recorded_member_hashes["trusted_build.py"]==="28f90c67b419bb7fea24973899fc798303a65dd1119b46c562b7faac0beadc00");
 ok("exact core461 and470 bytes",sha256(c.core461_text)===i.accepted461_core_sha256&&sha256(c.core470_text)===i.accepted470_core_sha256);
 const old=JSON.parse(c.core461_text).pairs,now=JSON.parse(c.core470_text).pairs;
 ok("exact ordered461 prefix plus9",old.length===461&&now.length===470&&eq(old,now.slice(0,461)));
 ok("independent original acceptance284 checks",c.acceptance_validation.status==="PASS_ORIGINAL_STDOUT_AND_FROZEN_SOURCE_BINDINGS"&&c.acceptance_validation.checks===284&&c.acceptance_validation.passed===284&&c.acceptance_validation.failed.length===0&&c.acceptance_validation.counts.imported_audits===21&&eq(c.acceptance_validation.new_pairs,now.slice(461)));
 ok("exact new binding context",c.bindings.accepted470_core_sha256===i.accepted470_core_sha256&&c.bindings.individual_passes===9&&c.bindings.individual_endpoint_audits===21&&c.bindings.gate_sha256===i.original_gate_sha256&&c.bindings.original32_capture_receipt_sha256===i.prior_custody.capture_receipt_sha256);
 ok("backing transfer completed once and Library pending",i.prior_custody.original_transfer_calls===1&&i.prior_custody.backing_file_id==="file_00000000aac891fb95569612c6d8c75d"&&i.prior_custody.library_create_calls===0&&i.prior_custody.library_file_id===null);
 ok("script refuses object/cache members",c.script.includes('not name.endswith((".olean", ".ilean", ".pyc"))')&&c.script.includes('"object_member_reads":0'));
 ok("only stdlib metadata imports",c.script.match(/^import .+$/gm).every(l=>/^import (argparse|hashlib|json|stat|zipfile)$/.test(l))&&c.script.match(/^from .+$/gm).every(l=>/^from pathlib import /.test(l)));
 ok("full archive digest before ZIP access",c.script.indexOf("file_digest(archive_path) == spec")<c.script.indexOf("with zipfile.ZipFile"));
 ok("unchanged metadata size limits",c.script.includes("len(infos) <= 20000")&&c.script.includes("info.file_size <= 16 * 1024**2")&&c.script.includes("expanded_text <= 160 * 1024**2"));
 ok("blocking hosted AST before archive access",c.workflow.indexOf("ast.parse")<c.workflow.indexOf("module.download_artifact"));
 ok("declared fresh metadata branch only",c.workflow.includes("research/ffba-accepted470-metadata-recovery-20261224")&&!c.workflow.includes("workflow_dispatch"));
 ok("read-only GitHub permissions",c.workflow.includes("contents: read\n  actions: read"));
 ok("failure and always preservation retained",c.script.includes('"FAILED_METADATA_RECOVERY"')&&(c.workflow.match(/if: always\(\)/g)||[]).length===2);
 ok("full metadata length/hash framing retained",c.workflow.includes("RECEIPT_SHA256 ")&&c.workflow.includes("RECEIPT_UTF8_BYTES ")&&c.workflow.includes("BEGIN_FULL_RECEIPT "));
 return{schema:"p196-accepted470-metadata-recovery-preparation-validation/v1",status:checks.every(x=>x.passed)?"PASS_CLOUD_SOURCE_DATA_BINDINGS_RUNTIME_PENDING":"REJECT",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,native_python_ast:"NOT_EXECUTED_ENVIRONMENT_OFFLINE",hosted_ast:"PENDING_BLOCKING_WORKFLOW_STEP",artifact_reads:0,compiler_calls:0,checker_calls:0,intake_calls:0,accepted_rows_calls:0,prepare_calls:0,read_intake_calls:0,numeric_queries:0,ref_updates:0};
}