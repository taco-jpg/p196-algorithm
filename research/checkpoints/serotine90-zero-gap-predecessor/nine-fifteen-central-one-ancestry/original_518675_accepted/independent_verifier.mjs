function parseLosslessJSON(text){let out="",i=0,longIntegerCount=0;while(i<text.length){const c=text[i];if(c==='"'){let j=i+1;for(;j<text.length;j++){if(text[j]==="\\"){j++;continue;}if(text[j]==='"'){j++;break;}}out+=text.slice(i,j);i=j;continue;}if(c==="-"||(c>="0"&&c<="9")){const m=text.slice(i).match(/^-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?/);if(m){const n=m[0];if(/^-?[0-9]+$/.test(n)&&n.replace("-","").length>15){out+='"__exact_integer__:'+n+'"';longIntegerCount++;}else out+=n;i+=n.length;continue;}}out+=c;i++;}return {value:JSON.parse(out),longIntegerCount};}
function reviewCentralOneContinuation(input){
 const {a,m,pins,prepare,admit,logLines,sources,raw}=input;
 const checks=[],check=(name,ok,details)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS",details});};
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const stable=v=>v&&typeof v==="object"?(Array.isArray(v)?v.map(stable):Object.fromEntries(Object.keys(v).sort().map(k=>[k,stable(v[k])]))):v;
 const same=(x,y)=>eq(stable(x),stable(y));
 const rt="serotine90-nine-fifteen-central-one-ancestry",base="P196.Actual196NongrowthAdjacency.";
 const modules=["ZeroGapNineFifteenOtherCentralOneSuffixCertificates","ZeroGapNineFifteenGrowingCentralOne","ZeroGapNineFifteenUniformAncestryCentralOne","ZeroGapActualNineFifteenUniformAncestryCentralOne"].map(x=>base+x);
 const names=["four_predecessor_other_central_one_impossible","growing_nine_entry_alternate_tail_central_one_impossible","nine_branch_minimum_gap_central_one_has_no_four_predecessors","actual196_nine_branch_minimum_gap_central_one_impossible"];
 const endpoints=modules.map((x,i)=>x+"."+names[i]),expectedCounts=[23,17,26,13];
 const originalKeys={
  [modules[0]]:"1de77c548fbcde7aba653fa94894a1266eec4062fcb777ef1521203d31fb685f",
  [modules[1]]:"a42d739924b02fe465f4417efa21d9da56534ef2e1dee997631424c32f09e690",
  [modules[2]]:"1f4b5e1da71f746e38699267c3ce38185a149284e976dec8fc2a401967e0444f",
  [modules[3]]:"e1417daad26e0d0a8cc14ff77fcdf365bc9e4fad0ea380ae39f56f5901c17761"};
 check("exact-original-candidate-tree-base-attempt",m.source_commit==="ff5de2ebb26eab8571ad712630b47c0a0a123167"&&m.source_tree==="99a1452e8693dd939d63246f631f76a8819d6d29"&&m.base_commit==="a0b9631757278a69ee15a14eb1bd081e24ab68bb"&&m.run_id===51867597104&&m.job_id===160356861231&&m.attempt===1);
 check("original-provider-job-terminal-success",m.job.id===m.job_id&&m.job.run_id===m.run_id&&m.job.head_sha===m.source_commit&&m.job.run_attempt===1&&m.job.status==="completed"&&m.job.conclusion==="success");
 check("all18-provider-steps-success",m.job.steps.length===18&&m.job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"));
 const artifact=m.artifacts[0];
 check("exact-terminal-artifact-metadata",m.artifacts.length===1&&artifact.id===17881195849&&artifact.size_in_bytes===1341237412&&artifact.digest==="sha256:0219c7fe816e1153325a9dca13138596de85d9dcf5186c174edc36cd9f1da921"&&artifact.workflow_run.id===m.run_id&&artifact.workflow_run.head_sha===m.source_commit&&!artifact.expired);
 for(const [name,body]of Object.entries(raw))check("exact-saved-stdout-projection-"+name,logLines.includes(body.trimEnd()),{chars:body.length});
 check("runtime-success-binds-current-source",a.status==="EXACT_NEW_MODULES_ACCEPTED"&&a.source_commit===m.source_commit);
 check("four-exact-ordered-modules-and-audits",eq(a.fresh_modules,modules)&&eq(a.audited_endpoints,endpoints));
 check("four-original-source-object-keys",same(a.fresh_replay_keys,originalKeys));
 const prior=a.prior_first_replayed_module_keys,pending=a.new_first_replayed_module_keys;
 check("actual-two-prior-two-new-partition",Object.keys(prior).length===2&&Object.keys(pending).length===2&&!Object.keys(prior).some(k=>k in pending)&&same({...prior,...pending},originalKeys)&&same(Object.keys(prior).sort(),[modules[1],modules[3]].sort())&&same(Object.keys(pending).sort(),[modules[0],modules[2]].sort()));
 for(const [phase,v]of [["prepare",prepare],["admit",admit]]){
  check(phase+"-authenticated-dynamic-key-maps",same(v.original_module_keys,originalKeys)&&same(v.prior_accepted_module_keys,prior)&&same(v.pending_module_keys,pending));
  check(phase+"-does-not-promote-partial-acceptance",v.complete_original_acceptance===false&&v.original_product_count===28&&v.installed_product_count===(phase==="prepare"?0:28)&&v.schema==="serotine90-original-central-one-resume-v1");
  check(phase+"-exact-original-compilation-producer",v.original_producer.run_id===51862043464&&v.original_producer.job_id===160339051856&&v.original_producer.source_commit==="7ef5f7adc24a01c662c888706502c2c16d0aa065"&&v.original_producer.artifact_id===17878208472&&same(v.original_producer,a.original_compilation_and_partial_replay_producer));
  check(phase+"-genuine6231-ledger-pin",same(v.original_partial_ledger,{bytes:6231,sha256:"e44049c8f641a9c0cca9df45e4330caf697dc32167f2a705ca620d862b803ba7"}));
  const path=rt+(phase==="prepare"?"-resume-prepare.json":"-resume-intake.json");
  check(phase+"-raw-receipt-pin",v.receipt.endsWith("/"+path)&&same(v.receipt_pin,{bytes:pins[path].bytes,sha256:pins[path].sha256}));
 }
 check("full-admission-pin-retained-by-acceptance",same(a.resume_admission,admit.receipt_pin));
 check("original6231-ledger-raw-identity",a.original_compilation_and_partial_replay_receipt_pins["lean/.lake/kernel-replay-ok.json"].computed_git_blob==="caece6b2b4242de4238f536fbe5655ac161429c4"&&same({bytes:a.original_compilation_and_partial_replay_receipt_pins["lean/.lake/kernel-replay-ok.json"].bytes,sha256:a.original_compilation_and_partial_replay_receipt_pins["lean/.lake/kernel-replay-ok.json"].sha256},admit.original_partial_ledger));
 check("final6535-ledger-raw-pin",pins["lean/.lake/kernel-replay-ok.json"].bytes===6535&&pins["lean/.lake/kernel-replay-ok.json"].computed_git_blob==="4e6549d572829c80184a6505df0ac37a6a87938a"&&pins["lean/.lake/kernel-replay-ok.json"].sha256==="42fb48f8d6a7d313b31b86114e5502da47d7e8d0798556293b7af4edace7a972");
 check("all238-original-product-preservation-attested",a.original_dependency_product_count===210&&a.original_dependency_products_and_stat_fingerprints_unchanged===true&&a.all28_original_pending_product_fingerprints_unchanged===true);
 const productKeys=Object.keys(a.fresh_build_products);
 check("exact28-original-products-with-valid-byte-pins",productKeys.length===28&&Object.values(a.fresh_build_products).every(x=>Number.isInteger(x.bytes)&&x.bytes>0&&/^[0-9a-f]{64}$/.test(x.sha256)));
 for(const mod of modules){
  const path=mod.replaceAll(".","/");
  const expected=["lean/.lake/build/ir/"+path+".c","lean/.lake/build/ir/"+path+".c.hash",...[".olean",".olean.hash",".ilean",".ilean.hash",".trace"].map(s=>"lean/.lake/build/lib/lean/"+path+s)];
  check("exact-seven-products-"+mod,expected.every(p=>p in a.fresh_build_products));
 }
 const deps=Object.keys(a.dependency_identities_unchanged);
 check("all30-retained-source-plus-seven-product-records",deps.length===30&&Object.values(a.dependency_identities_unchanged).every(x=>x.unchanged_file_count===8&&/^[0-9a-f]{64}$/.test(x.accepted_key)&&/^[0-9a-f]{64}$/.test(x.source_sha256)));
 check("import22-retained30-scope",Object.keys(a.imported_module_keys).length===22&&Object.entries(a.imported_module_keys).every(([k,v])=>deps.includes(k)&&a.dependency_identities_unchanged[k].accepted_key===v)&&a.retained_not_imported_modules.length===8&&a.retained_not_imported_modules.every(k=>deps.includes(k)&&!(k in a.imported_module_keys)));
 const obs=a.observed_ledger_membership,abs=Object.keys(obs).filter(k=>!obs[k].present).sort();
 check("observed14-absence-membership-not-fabricated",Object.keys(obs).length===30&&abs.length===14&&same(abs,[...a.absent_accepted_ledger_keys].sort())&&same(abs,Object.keys(a.separately_accepted_keys_absent_from_live_ledger).sort())&&Object.entries(obs).every(([k,v])=>v.accepted_key===a.dependency_identities_unchanged[k].accepted_key));
 check("Foundation-original-key-remains-absent",a.foundation_entry_present_in_original_ledger===false&&obs["P196.Foundations.LychrelDigitSums"].present===false&&Object.keys(a.known_absent_accepted_ledger_keys).length===1);
 check("genuine5937-live-and3888-history-ledgers-distinct",a.original_live_ledger.bytes===5937&&a.original_live_ledger.donor==="uniform"&&a.original_live_ledger.entries_synthesized===0&&a.preserved_original_ledgers.uniform.bytes===5937&&a.preserved_original_ledgers.uniform.installed_live===true&&a.preserved_original_ledgers.history.bytes===3888&&a.preserved_original_ledgers.history.installed_live===false);
 for(const [tag,run,art]of [["uniform",51845089764,17871324896],["history",51792252625,17850688440]]){
  const p=a.original_producers[tag];
  check("complete-original-"+tag+"-2-2-2-authority",p.run_id===run&&p.id===art&&p.run_attempt===1&&p.official_acceptance===true&&p.expected_fresh_modules===2&&p.expected_fresh_replays===2&&p.expected_audited_endpoints===2&&p.validated_fresh_modules.length===2&&p.validated_audited_endpoints.length===2&&same(p.validated_fresh_keys,p.accepted_replay_keys)&&same(a.original_bindings[tag],p.binding_pin));
 }
 const helperPins={history:"de57acd31876a8848f430c828fb913920aa6f504",pending:"f0fb369888482bba759cefe47fd62e77902c6ce4",pending_authority:"334519f1f7d59aa3a6d62e01468044d39176100d",prefix:"29669c967b10018b902b630efaf36e2d460505d7",uniform:"d01c2f0bf12c7e0b9961de35c187d222ad8b8eeb"};
 check("five-original-authority-helper-identities",Object.keys(a.original_authority_helpers).length===5&&Object.entries(helperPins).every(([k,v])=>a.original_authority_helpers[k].git_blob===v));
 const typeFindings=[];
 for(let i=0;i<4;i++){
  const src=sources[i],needle="theorem "+names[i],start=src.indexOf(needle),end=src.indexOf(" := by",start),header=src.slice(start,end).trim();
  let depth=0,beg=-1,count=0;
  for(let j=0;j<header.length;j++){if(header[j]==="("){if(depth===0)beg=j;depth++;}else if(header[j]===")"){depth--;if(depth===0){const chunk=header.slice(beg+1,j),c=chunk.indexOf(":");if(c>=0)count+=chunk.slice(0,c).trim().split(/\s+/).length;}}}
  check("full-unspecialized-source-type-"+expectedCounts[i],start>=0&&end>start&&header===a.complete_source_public_types[endpoints[i]]&&count===expectedCounts[i]&&a.explicit_endpoint_argument_counts[endpoints[i]]===expectedCounts[i]&&a.public_result_types[endpoints[i]]==="False");
  check("standard-three-axioms-"+names[i],same(a.observed_axioms[endpoints[i]],["propext","Classical.choice","Quot.sound"]));
  typeFindings.push({endpoint:endpoints[i],explicit_arguments:count,full_header:header});
 }
 const actual=a.complete_source_public_types[endpoints[3]];
 check("actual13-keeps-p1-nine-without-extra-age-or-existence",actual.includes("(hpNine : p 1 = 9)")&&actual.includes("Canonical (orbit 196 k) d W")&&!/\(hpNG|\(hk|\(hAge|\(hExists/.test(actual));
 check("zero-recompilation-runtime-result",a.original_compiled_module_count===4&&a.modules_recompiled_in_current_run===0&&a.unexpected_dependency_build_log_lines.length===0);
 const nativeStart=logLines.findIndex(x=>x.startsWith("[rules] reading"));
 const nativeEnd=logLines.findIndex(x=>x.startsWith("ALL CHECKS PASSED"));
 const native=logLines.slice(nativeStart,nativeEnd+1);
 const namedBuild=native.filter(x=>/\b(?:Built|Compiling|Building|Rebuilding)\s+P196\./.test(x));
 check("actual-native-log-no-project-build",namedBuild.length===0,{matches:namedBuild});
 check("canonical-two-retained-two-first-replays-complete",native.includes("[kernel replay] 4 module(s); 2 unchanged since lean4checker last accepted them; 2 to re-check")&&native.includes("[kernel replay] 2 chunk(s) of up to 1 modules, 1 at a time")&&native.some(x=>x.startsWith("[kernel replay] 2/2 re-checked"))&&native.some(x=>x.startsWith("[kernel replay] 2 module(s) re-checked by lean4checker")));
 check("all-four-full-audits-and-canonical-PASS",native.includes("[axioms] 4 endpoints checked")&&native.includes("ALL CHECKS PASSED (changed files only, against "+m.base_commit+")"));
 check("reviewed-helper-checker-collector-actual-pin-guard",logLines.some(x=>x.includes("'resume_original.py':'a37962563977fd5e1a569722df7c98579a9253ca'")&&x.includes("'check_result.py':'6c0b5b0c4e89a99462b51d9dd9c7ed8358ea2a73'")&&x.includes("'collect_evidence.py':'af7a12fefaffce2631fe20558996a4113d1d7f84'")));
 check("actual900-native300-restore-8GiB-serial-guards",logLines.includes("ulimit -v 8388608")&&logLines.includes("ulimit -t 900")&&logLines.includes("ulimit -t 300")&&logLines.some(x=>x.startsWith("timeout 900 python3 -B tools/verify.py --changed"))&&native.includes("[kernel replay] 2 chunk(s) of up to 1 modules, 1 at a time"));
 const restore=JSON.parse(logLines.find(x=>x.startsWith('{"accepted_dependency_modules"')));
 check("unchanged-initial-authority-restore-no-proof-execution",restore.accepted_dependency_modules===30&&restore.imported_dependency_modules===22&&restore.installed_build_products===210&&restore.installed_original_files===211&&restore.ownership_files===20&&restore.compiler_invocations===0&&restore.kernel_replay_invocations===0&&restore.lake_build_invocations===0);
 const collection=JSON.parse(logLines.find(x=>x.startsWith('{"copied_files"')));
 check("complete15809-custody-no-missing-errors",collection.copied_files===15809&&collection.missing.length===0&&collection.custody_errors.length===0);
 check("seven-original-raw-runtime-pins-well-formed",Object.keys(pins).length===7&&Object.values(pins).every(x=>Number.isInteger(x.bytes)&&x.bytes>0&&/^[0-9a-f]{40}$/.test(x.computed_git_blob)&&/^[0-9a-f]{64}$/.test(x.sha256)));
 check("raw-acceptance-distinguished-from-stdout",pins[rt+"-acceptance.json"].bytes===1378213&&pins[rt+"-acceptance.json"].computed_git_blob==="d7c362cb8db33255b36f7e8294843c24ae9806eb"&&raw.acceptance_stdout.length===1175893&&m.raw_original_receipts.includes("not a byte-identical replacement"));
 check("scope-remains-conditional-not-whole-F8-or196",a.scope_limit.includes("No whole F8 exclusion")&&a.evidence_limit.includes("No ledger entries are synthesized."));
 return {checks,check_count:checks.length,typeFindings,prior,pending,all_keys:originalKeys,collection,artifact,native_evidence_lines:native.filter(x=>x.startsWith("[kernel replay]")||x.startsWith("[axioms]")||x.startsWith("ALL CHECKS")),raw_runtime_pins:pins};
}