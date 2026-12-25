function validate461Recovery(c,sha256,utf8){
 const checks=[];const ok=(name,pass)=>checks.push({name,passed:!!pass});const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ok("baseline444 successful script exact",sha256(c.baseline_script)==="f35186e83c8e32adaeaab77f86080aa5e56c9dfa0c3c0ed8a1a81224f15626ed");
 const sm={"444":"461","439":"444","original30":"original31","Original30":"Original31","ORIGINAL30":"ORIGINAL31","completion30":"completion31"};
 ok("program exact identifier-only successor",c.script===c.baseline_script.replace(/444|439|original30|Original30|ORIGINAL30|completion30/g,k=>sm[k]));
 let w=c.baseline_workflow;for(const z of c.workflow_substitutions){ok("workflow substitution present: "+z.from,w.split(z.from).length-1===z.occurrences);w=w.split(z.from).join(z.to);}
 ok("workflow exact13 substitutions",c.workflow_substitutions.length===13&&w===c.workflow);
 const i=c.inputs,pins=i.expected_published_files;
 ok("exact original31 artifact",eq(i.artifact,{id:17841401048,bytes:392606497,sha256:"e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848"}));
 ok("same original run and job",i.original_run===51765564354&&i.original_job===160030557938&&i.original_head==="d3c742cb6c50ffeeef4e63277ffe66cbcfbc6687");
 ok("unknown counts remain null",i.expected_counts.zip_members===null&&i.expected_counts.prior_history_members===null);
 ok("original17/28/6/22 over444",i.expected_counts.passed===17&&i.expected_counts.endpoint_audits===28&&i.expected_counts.failed===6&&i.expected_counts.blocked===22&&i.expected_counts.prior_accepted_pairs===444&&i.expected_counts.targets===45&&i.expected_counts.requested_endpoint_audits===80);
 ok("889 publication pins",Object.keys(pins).length===889);
 for(const r of c.source_binding.actual_tree_file_readbacks)ok("source pin "+r.relative_path,eq(pins["published_sources/"+r.relative_path],{bytes:r.utf8_bytes??r.bytes,sha256:r.sha256}));
 for(const r of c.intake_binding.files)ok("prior intake pin "+r.relative_path,eq(pins["published_intake/"+r.relative_path],{bytes:r.bytes,sha256:r.sha256}));
 for(const r of c.controls){ok("current control "+r.path,eq(pins["published_controls/"+r.path],{bytes:r.bytes,sha256:r.sha256}));ok("current control exact bytes "+r.path,sha256(r.text)===r.sha256&&utf8(r.text).length===r.bytes);}
 ok("exact original proof workflow retained",eq(pins["published_controls/workflow.yml.txt"],{bytes:utf8(c.original_workflow).length,sha256:sha256(c.original_workflow)}));
 ok("current source101 and previous intake756 subtree unchanged",c.actual_source_subtree==="5b33ea75a7f94d38ded460e26959a415a0e0d450"&&c.actual_intake_subtree==="fa11a42517f256ef1bd03119820aa1896e079f3f");
 ok("28 exact stdout receipts",Object.keys(i.original_receipt_pins).length===28);
 for(const r of c.receipts)ok("receipt "+r.path,eq(i.original_receipt_pins[r.path],{bytes:r.utf8_bytes,sha256:r.sha256})&&i.recorded_member_hashes[r.path]===r.sha256);
 ok("exact original plan pin",i.recorded_member_hashes["plan.json"]==="3c115a222648168df9c5a9fe006a5b260ca97cfe8afde2462b4a98b6a62430ae");
 ok("exact original444 manifest pin",i.recorded_member_hashes["accepted444.json"]==="631d4f5e5a4e0a2e67abc81e90c6b14cb4b443ba38ec01267d133bd62a653cdf");
 ok("exact accepted444 and461 bytes",sha256(c.core444_text)===i.accepted444_core_sha256&&sha256(c.core461_text)===i.accepted461_core_sha256);
 const p444=JSON.parse(c.core444_text).pairs,p461=JSON.parse(c.core461_text).pairs;
 ok("old444 order preserved",eq(p444,p461.slice(0,444))&&p461.length===461);
 ok("17 new pairs and28 audits independently reviewed",c.acceptance_review.validation.all_pass&&c.acceptance_review.validation.check_count===1374&&c.acceptance_review.original_partition.exact_accepted_union===461);
 ok("no objects may be opened",c.script.includes('not name.endswith((".olean", ".ilean", ".pyc"))')&&c.script.includes('"object_member_reads":0'));
 ok("no proof or intake imports",c.script.match(/^import .+$/gm).every(l=>/^import (argparse|hashlib|json|stat|zipfile)$/.test(l))&&c.script.match(/^from .+$/gm).every(l=>/^from pathlib import /.test(l)));
 ok("full archive SHA before ZIP access",c.script.indexOf("file_digest(archive_path) == spec")<c.script.indexOf("with zipfile.ZipFile"));
 ok("bounded metadata only",c.script.includes("len(infos) <= 20000")&&c.script.includes("info.file_size <= 16 * 1024**2")&&c.script.includes("expanded_text <= 160 * 1024**2"));
 ok("blocking AST before archive read",c.workflow.indexOf("ast.parse")<c.workflow.indexOf("module.download_artifact"));
 ok("single fresh metadata branch",c.workflow.includes("research/ffba-accepted461-metadata-recovery-20261224")&&!c.workflow.includes("workflow_dispatch"));
 ok("read-only permissions unchanged",c.workflow.includes("contents: read\n  actions: read"));
 ok("failure report and always preservation retained",c.script.includes('"FAILED_METADATA_RECOVERY"')&&(c.workflow.match(/if: always\(\)/g)||[]).length===2);
 ok("raw framed metadata hashes and lengths retained",c.workflow.includes("RECEIPT_SHA256 ")&&c.workflow.includes("RECEIPT_UTF8_BYTES ")&&c.workflow.includes("BEGIN_FULL_RECEIPT "));
 return{schema:"p196-accepted461-metadata-recovery-preparation-validation/v1",status:checks.every(x=>x.passed)?"PASS_CLOUD_SOURCE_DATA_BINDINGS_RUNTIME_PENDING":"REJECT",check_count:checks.length,checks,native_python_ast:"NOT_EXECUTED_ENVIRONMENT_OFFLINE",hosted_ast:"PENDING_BLOCKING_WORKFLOW_STEP",artifact_reads:0,compiler_calls:0,checker_calls:0,intake_calls:0,accepted_rows_calls:0,prepare_calls:0,read_intake_calls:0,numeric_queries:0,ref_updates:0};
}
