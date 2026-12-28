function sfSorted(x){return Array.isArray(x)?x.map(sfSorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sfSorted(x[k])])):x;}
function sfPythonJson(x){return (JSON.stringify(sfSorted(x),null,2)+"\n").replace(/[^\x00-\x7f]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function receiverBlocks(s){const ds=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],o={};for(let i=0;i<ds.length;i++)o[ds[i][1]]=s.slice(ds[i].index,i+1<ds.length?ds[i+1].index:s.length);return o;}
function methods(s){const body=receiverBlocks(s).NativeGate,ms=[...body.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(ms.map((m,i)=>[m[1],body.slice(m.index,ms[i+1]?.index??body.length)]));}
function blocks(s){const starts=[...s.matchAll(/^(?:private )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],r={};for(let k=0;k<starts.length;k++){let b=s.slice(starts[k].index,starts[k+1]?.index??s.indexOf("\nend ",starts[k].index));b=b.replace(/\n\n\/--[\s\S]*$/,"").trimEnd();r[starts[k][1]]=b;}return r;}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}
export function checkNative119ThreeReceiver(I,H) {
 const checks=[],eq=(a,b)=>JSON.stringify(sfSorted(a))===JSON.stringify(sfSorted(b));
 const check=(id,value)=>checks.push({id,passed:!!value}),pair=x=>({bytes:x.bytes,sha256:x.sha256}),pin=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 const aliases={receiver:"core/receive_originals.py",validator:"core/validate_originals.py",workflow:"core/workflow_candidate.yml.txt",stage:"core/NativeGate.stage.py.txt",plan:"core/RECEIVE_PLAN.json",contract:"core/REVIEW_CONTRACT.json",delta:"core/CONTROL_DELTA.json",functions:"core/FUNCTION_BINDINGS.json",manifest:"core/CURRENT_FILE_MANIFEST.json",authority:"core/INPUT_AUTHORITY.json",stage_bindings:"core/STAGE_RECORD_BINDINGS.json",correction:"core/RECEIPT_COUNT_CORRECTION.json",case:"core/cases/run-52209428152/CASE.json",scope:"core/cases/run-52209428152/ORIGINAL_SCOPE.json",binding:"author/binding/ACTUAL_SOURCE_BINDING.json",authorship:"author/SOURCE_AUTHORSHIP.json",author_review:"author/authoring/AUTHOR_REVIEW.json",author_receipt:"author/PUBLICATION_READBACK.json"};
 const f=k=>I.files[aliases[k]||k].content,j=k=>JSON.parse(f(k));
 const prefix="research/checkpoints/serotine95-receive-native119-three-original",source="9361e670427edc5d0db11a834d62db2846a3c406";
 const plan=j("plan"),contract=j("contract"),delta=j("delta"),fn=j("functions"),c=j("case"),result=j("native_result"),u=j("provider_union"),authority=j("authority"),binding=j("binding"),correction=j("correction"),types=j("native_types"),capture=j("capture");
 const modules=["P196.Actual196NongrowthAdjacency.TwoFourteenFourteenZeroBranchFourthSelection","P196.Actual196NongrowthAdjacency.OneNineTwelveThreePredecessorProfile","P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestGrowthSelection"];
 check("complete-52-ordinary-reference-boundary",Object.keys(I.files).length===52);
 for(const [key,r] of Object.entries(I.files)){
  check("complete-body-and-origin:"+key,eq(H(r.content),r.pin)&&/^[0-9a-f]{40}$/.test(r.origin.commit)&&!/(?:\.olean|\.zip|\.tar|\.gz)$|ORIGINAL[^/]*LOG/i.test(r.origin.path));
 }
 const md=I.metadata,chain=["d1b6bb194fccaa1631e7ef0cad9948e09db87024","e98b33154ffc1d3c2acaea29101a78a55a8cae4b","ab032cd9c20941ab9dc817f0df67341c30b56e69",source,"608bff992a1a74210b33346f38cae7648dedc00e","10ea630b6d102b5d9a3ca1b6a0715624e9e3ac15"];
 check("actual-initial-and-corrected-chain",eq(md.commits.map(x=>x.commit),chain)&&md.commits.slice(1).every((x,i)=>eq(x.parents,[chain[i]])));
 check("approved-inactive-origin-parent",eq(md.commits[0].parents,["31ab8f5fe74d66ecd24b78d0c94fed7bee975d64"]));
 for(let i=0;i<md.diffs.length;i++)check("actual-scoped-diff:"+i,md.diffs[i].commit===chain[i]&&md.diffs[i].files.length===[21,8,1,9,6,1][i]&&md.diffs[i].files.every(x=>x.path.startsWith(prefix+"/")));
 check("initial-source-docs-receipt-adds-only",md.diffs.slice(0,3).every(d=>d.files.every(x=>x.status==="added")));
 check("corrected-eight-modifications-one-add",md.diffs[3].files.filter(x=>x.status==="modified").length===8&&md.diffs[3].files.filter(x=>x.status==="added").length===1);
 check("current-six-doc-modifications-final-add",md.diffs[4].files.every(x=>x.status==="modified")&&md.diffs[5].files[0].path===prefix+"/PUBLICATION_READBACK.json"&&md.diffs[5].files[0].status==="added");
 check("actual-current-binding",binding.actual_source_commit===source&&binding.actual_tree===md.commits[3].tree&&binding.actual_parent===chain[2]&&binding.actual_prefix===prefix&&binding.source_file_count===22&&binding.actual_source_leaves.length===22);
 check("current-author-explicitly-excluded",j("authorship").author==="Root95 /root"&&j("authorship").source_commit===source&&eq(j("authorship").current_controls_must_exclude,["Root95 /root"])&&contract.author==="Root95 /root");
 for(const leaf of binding.actual_source_leaves){const rel=leaf.path.slice(prefix.length+1);check("actual-bound-source-leaf:"+rel,!!I.files["core/"+rel]&&eq(leaf.pin,H(f("core/"+rel)))&&I.files["core/"+rel].origin.commit===source);}
 for(const row of binding.actual_source_delta){
  const rel=row.path.slice(prefix.length+1),actual=md.diffs[3].files.find(x=>x.path===row.path);
  check("actual-correction-delta:"+rel,!!actual&&actual.git_blob===row.after&&row.after===H(f("core/"+rel)).git_blob&&(row.before===null?actual.status==="added":row.before===H(f("initial/"+rel)).git_blob));
 }
 check("complete-correction-delta",binding.actual_source_delta.length===9&&binding.supersedes_rejected_source===chain[0]);
 const man=j("manifest");
 check("manifest-exact-twenty-pins",Object.keys(man.files).length===20&&eq(man.excludes,["CURRENT_FILE_MANIFEST.json","AUTHOR_CHECKS.json","authoring/","binding/","control-reviews/"]));
 for(const [rel,p] of Object.entries(man.files))check("current-manifest:"+rel,!!I.files["core/"+rel]&&eq(p,H(f("core/"+rel))));
 check("prepared-eleven-inputs",Object.keys(plan.input_pins).length===11);
 for(const [rel,p] of Object.entries(plan.input_pins))check("plan-input:"+rel,!!I.files["core/"+rel]&&eq(p,H(f("core/"+rel))));
 check("plan-single-case-pin",plan.cases.length===1&&plan.cases[0].case_id===c.case_id&&plan.cases[0].path==="cases/run-52209428152/CASE.json"&&eq(plan.cases[0].pin,H(f("case"))));
 for(const [role,key] of [["receiver","receiver"],["validator","validator"],["workflow","workflow"],["prepared_plan","plan"]])check("contract-current-pin:"+role,eq(contract[role+"_pin"],H(f(key)))&&eq(j("author_review")[role+"_pin"],H(f(key))));
 function reversible(label,before,after,spec){
  check(label+":before-pin",eq(H(before),spec.baseline));check(label+":after-pin",eq(H(after),spec.current));
  let x=before;for(let i=0;i<spec.replacements.length;i++){const r=spec.replacements[i];check(label+":frame-count:"+i,x.split(r.before).length-1===r.count);x=x.split(r.before).join(r.after);}
  check(label+":complete-forward",x===after);
  for(const r of [...spec.replacements].reverse())x=x.split(r.after).join(r.before);
  check(label+":complete-inverse",x===before);
 }
 reversible("receiver",f("baseline_receiver"),f("receiver"),delta.receiver);
 reversible("workflow",f("baseline_workflow"),f("workflow"),delta.workflow);
 check("exact-fifteen-plus-two-frames",delta.receiver.replacements.length===15&&delta.workflow.replacements.length===2);
 check("validator-14690-wholly-literal",f("validator")===f("baseline_validator")&&H(f("validator")).bytes===14690&&eq(pin(delta.validator),H(f("validator"))));
 const blocks=receiverBlocks(f("receiver")),oldBlocks=receiverBlocks(f("baseline_receiver")),initialBlocks=receiverBlocks(f("initial/receive_originals.py"));
 check("exact-26-top-level-blocks",Object.keys(blocks).length===26&&fn.receiver_block_count===26&&fn.receiver_blocks.length===26);
 for(const b of fn.receiver_blocks)check("whole-block-pair:"+b.name,eq(H(blocks[b.name]),b.after)&&eq(H(oldBlocks[b.name]),b.before)&&b.whole_literal===(blocks[b.name]===oldBlocks[b.name]));
 check("only-four-declared-blocks-changed",fn.unchanged_receiver_blocks.length===22&&eq(fn.unchanged_receiver_blocks,fn.receiver_blocks.filter(x=>x.whole_literal).map(x=>x.name))&&eq(fn.receiver_blocks.filter(x=>!x.whole_literal).map(x=>x.name),["review_gate","publish_group","publish_batch","main"]));
 check("literal-5290-stage-from-actual-producer",H(f("stage")).bytes===5290&&methods(f("producer")).stage===f("stage")&&eq(H(f("stage")),pin(j("stage_bindings").original_stage)));
 check("producer-receipt-not-marker-serialization",f("producer").includes('json.dumps(value,indent=2,sort_keys=True)+"\\n"')&&f("stage").includes('record("stages/"+name+".json",receipt)')&&f("stage").includes('json.dumps({"name":name,**receipt})'));
 const rejectedText=f("initial/receive_originals.py"),oldExpr='"original_stage_receipts": 9 * len(verified)',newExpr='"original_stage_receipts": 3 * len(verified)';
 check("rejected-receiver-has-both-wrong-multipliers",rejectedText.split(oldExpr).length-1===2&&initialBlocks.receive.includes(oldExpr)&&initialBlocks.publish_group.includes(oldExpr));
 check("correction-is-exact-two-line-change",rejectedText.split(oldExpr).join(newExpr)===f("receiver")&&eq(H(rejectedText),correction.rejected_receiver_pin)&&eq(H(f("receiver")),correction.corrected_receiver_pin));
 check("corrected-per-group-receipt-multipliers",blocks.receive.includes(newExpr)&&blocks.publish_group.includes(newExpr)&&f("receiver").split(newExpr).length-1===2&&!f("receiver").includes(oldExpr));
 check("batch-receipt-literal-remains-nine",blocks.publish_batch.includes('"original_stage_receipts": 9,')&&!blocks.publish_batch.includes("len(verified)"));
 check("batch-only-frame-not-global-replacement",delta.receiver.replacements.filter(x=>x.before.includes('"original_stage_receipts"')).length===1&&delta.receiver.replacements.find(x=>x.before.includes('"original_stage_receipts"')).before==='"original_stage_receipts": 3,\n        "received_original_requests"'&&delta.receiver.replacements.find(x=>x.before.includes('"original_stage_receipts"')).count===1);
 const countExpr=b=>Number(/"original_stage_receipts": (\d+) \* len\(verified\)/.exec(b)?.[1]);
 check("independent-three-by-three-count",c.providers.length===3&&c.providers.every(p=>p.saved_stage_records.length===3)&&c.providers.flatMap(p=>p.saved_stage_records).length===9&&countExpr(blocks.receive)*c.providers.length===9&&countExpr(blocks.publish_group)*c.providers.length===9);
 check("regression-rejects-previous-twenty-seven",countExpr(initialBlocks.receive)*c.providers.length===27&&countExpr(initialBlocks.publish_group)*c.providers.length!==c.providers.flatMap(p=>p.saved_stage_records).length);
 check("correction-history-and-author-gap-disclosed",correction.rejected_source_commit===chain[0]&&correction.rejected_author_final===chain[2]&&correction.discovered_by==="Native117 /root/native117_retry"&&correction.prior_author_checks.passed===84&&correction.prior_author_checks.failed===0&&correction.prior_author_checks.limitation.includes("failed to test the emitted count independently")&&correction.original_archive_requests===0&&correction.activation_occurred===false);
 const originalAuthor=j("initial/AUTHOR_CHECKS.json"),currentAuthor=j("core/AUTHOR_CHECKS.json"),ar=j("author_review"),receipt=j("author_receipt");
 check("author-evidence-kept-separate",originalAuthor.checks_passed===84&&currentAuthor.checks_passed===91&&currentAuthor.checks_failed===0&&ar.checks_passed===91&&receipt.returned_checker.passed===91&&receipt.returned_checker.failed===0&&eq(currentAuthor.checks.slice(0,84),originalAuthor.checks.map((x,i)=>i===78?{name:"22-literal-function-blocks",ok:true}:x))&&originalAuthor.checks[78].name==="21-literal-function-blocks"&&currentAuthor.checks.length===91);
 check("actual-author-final-binding",receipt.source_commit===source&&receipt.author_commit===chain[4]&&receipt.source_file_count===22&&receipt.author_file_count===8&&receipt.superseded_rejected_source===chain[0]);

 check("inactive-prepared-plan",plan.status==="PREPARED_INACTIVE_CURRENT_CONTROLS_PENDING"&&["activation_base","reviewed_source_commit","root_review","independent_review","prepared_plan_sha256"].every(k=>plan[k]===null)&&binding.activation_fields_unbound===true);
 check("exact-three-four-twentyfour-scope",plan.group_count===1&&plan.selected_module_count===3&&plan.full_endpoint_count===4&&plan.selected_member_count===24&&c.providers.length===3&&c.selected_member_count===24&&c.providers.reduce((n,p)=>n+p.endpoints.length,0)===4);
 check("exact-selected-module-order",eq(plan.module_order,modules)&&eq(c.providers.map(x=>x.module),modules)&&eq(c.providers.map(x=>x.original_target_index),[1,2,3]));
 const identity={run_id:52209428152,head:"c757a2d81040fce83f456b1a79f3a86d71ab5a97",run_attempt:1,job_id:161449575712};
 check("exact-original-native-identity",eq(result.identity,identity)&&Object.keys(identity).every(k=>c.original[k]===identity[k])&&capture.run_id===identity.run_id&&capture.job_id===identity.job_id&&capture.activation===identity.head);
 check("formal-partial-acceptance-not-cohort",result.checks_passed===370&&result.checks_failed===0&&result.partial_acceptance_verified===true&&result.full_cohort_native_acceptance===false&&c.full_cohort_acceptance_present===false&&c.original_conclusion==="failure");
 check("formal-three-four-acceptance-count",result.accepted_module_count===3&&result.accepted_endpoint_count===4&&result.accepted.length===3&&result.stages.length===10&&result.stages.slice(0,9).every(x=>x.status==="PASS"));
 check("exact-failed-fourth-unattempted-fifth",eq(c.original_partition,result.partition)&&eq(c.original_partition.accepted,modules)&&eq(c.original_partition.failed,["P196.Actual196NongrowthAdjacency.SixteenNineSmallOldestForwardFourthProfile"])&&eq(c.original_partition.unattempted,["P196.Actual196NongrowthAdjacency.TwoFourteenFourteenWidthFourteen"])&&c.original_partition.incomplete_unaccepted.length===0);
 check("original-accepted-records-literal",eq(c.original_accepted_records,result.accepted)&&eq(c.original_accepted_records,c.providers.map(p=>p.accepted_record)));
 check("source-packet-77c915",c.original_source_packet_commit==="77c91587f6d053e1a0e923f1506034d53efc221d"&&authority.source_packet===c.original_source_packet_commit&&capture.source_core===c.original_source_packet_commit);
 check("current-transport-exact",eq(c.original,authority.bundle_transport_receipt)&&c.original.artifact_id===18014523882&&c.original.zip_bytes===11047033&&c.original.tar_bytes===11093291&&c.original.tar_member==="r95-affine-nine-consumers-evidence.tar.gz");
 check("current-transport-complete-digests",c.original.zip_sha256==="b2006fcdb1347331f272eb4dd469b5a95a78e88a31cbcc716f0373c461ad2138"&&c.original.tar_sha256==="f928b7349b95ab44c87db0d9c1c4655e179bea9c8191cc33abef7ee4a84e51da");
 check("ordinary-artifact-metadata-binding",authority.artifact_metadata.id===c.original.artifact_id&&authority.artifact_metadata.name===c.original.artifact_name&&authority.artifact_metadata.digest==="sha256:"+c.original.zip_sha256&&authority.artifact_metadata.size_in_bytes===c.original.zip_bytes&&authority.artifact_metadata.workflow_run.head_sha===identity.head&&authority.artifact_metadata.workflow_run.id===identity.run_id&&capture.artifact_metadata.artifacts.filter(x=>x.id===c.original.artifact_id).length===1&&eq(capture.artifact_metadata.artifacts.find(x=>x.id===c.original.artifact_id),authority.artifact_metadata));
 check("ordinary-result-whole-origin",eq({commit:authority.original_result.commit,path:authority.original_result.path},I.files.native_result.origin)&&eq(pin(authority.original_result),H(f("native_result"))));
 check("saved-log-pin-only-no-log-body-input",authority.original_log_pin.bytes===91011&&authority.original_log_pin.sha256===result.terminal_log_sha256&&result.terminal_log_bytes===91011&&!Object.values(I.files).some(x=>/ORIGINAL[^/]*LOG/i.test(x.origin.path)));
 check("full-frozen-scope-literal",f("scope")===f("native_scope")&&eq(c.original_scope,j("scope"))&&eq(c.original_scope_pin,H(f("scope"))));
 check("original-five-seven-fifteen-119-scope",c.original_scope.new_module_count===5&&c.original_scope.new_endpoint_count===7&&c.original_scope.new_native_stages===15&&c.original_scope.old_module_count===119&&c.original_scope.targets.length===5&&types.new_module_count===5&&types.new_endpoint_count===7&&types.modules.length===5);
 check("all-five-target-orders-and-types",eq(c.original_scope.targets.map(x=>x.module),types.modules.map(x=>x.module))&&c.original_scope.targets.every((t,i)=>eq(t.endpoints,types.modules[i].endpoints)));
 check("historical119-unique-whole-context",u.provider_count===119&&u.source_object_files===238&&u.providers.length===119&&new Set(u.providers.map(x=>x.module)).size===119&&eq(u.order,u.providers.map(x=>x.module)));
 const old=Object.fromEntries(u.providers.map(x=>[x.module,pair(x.object)]));
 check("complete-original119-object-map",c.original_old_module_count===119&&eq(c.expected_old_objects,old)&&authority.old_module_count===119);
 check("three-additional-prospective-providers-only",modules.every(m=>!(m in old))&&authority.prospective_import_provider_count===122&&authority.accepted_module_count===3&&authority.accepted_full_endpoint_count===4);
 check("existing-union-origin-pin",eq(pin(authority.existing_provider_union),H(f("provider_union")))&&authority.existing_provider_union.commit===c.original_source_packet_commit);
 const by=Object.fromEntries(u.providers.map(x=>[x.module,x])),apiSummaries=[];
 const rawLengths=[[222,2686],[4123],[4301]],callCounts=[[9,9],[7],[10]],objectSizes=[2383960,2557560,3289816];
 const objectHashes=["de6d8203436d9268247c7d16b43514b2f3fde05f8481bb06e841a4dc5baa61ea","a15d3dbd3a1d2c00c27e57fb9c3e6dd6fa7eceb5efcbcd2ef23511184526b3fc","2e2b67fe05bb2e74ba0017d9cac557ff9c55d0e38a81670aff79a3201ca9224f"];
 for(let i=0;i<c.providers.length;i++){
  const p=c.providers[i],a=j("accepted_"+i),short=p.module.split(".").at(-1),src=f("core/cases/run-52209428152/sources/"+short+".lean.txt"),aud=f("core/cases/run-52209428152/audits/"+short+".lean.txt"),api=extractNative119(src,aud,p.module),target=c.original_scope.targets[i];
  check("formal-provider-authority:"+i,eq(pin(authority.formal_acceptances[i]),H(f("accepted_"+i)))&&eq({commit:authority.formal_acceptances[i].commit,path:authority.formal_acceptances[i].path},I.files["accepted_"+i].origin)&&authority.formal_acceptances[i].module===p.module);
  check("formal-provider-current-identity:"+i,eq(a.identity,identity)&&a.module===p.module&&a.source_core===c.original_source_packet_commit&&a.verification.checks_passed===370&&a.verification.checks_failed===0&&a.verification.original_log_requests===1&&a.verification.original_parser_invocations===1&&a.verification.artifact_requests===0);
  check("accepted-record-exact:"+i,eq(p.accepted_record,a.accepted_record)&&eq(p.accepted_record,result.accepted[i])&&p.accepted_record.original_source_packet_commit===c.original_source_packet_commit&&p.accepted_record.source_commit===identity.head);
  check("source-origin-and-whole-pin:"+i,eq(p.source_authority,a.source)&&eq(a.source,authority.source_origins[i])&&eq(p.source,H(src))&&eq(p.source,pin(a.source))&&target.source_origin_commit===a.source.commit&&target.source_origin_path===a.source.path);
  check("original-audit-authority-and-whole-pin:"+i,eq(p.audit_authority,a.audit)&&eq(a.audit,authority.audit_origins[i])&&eq(p.audit,H(aud))&&eq(p.audit,pin(a.audit))&&target.audit_origin_commit===a.audit.commit&&target.audit_origin_path===a.audit.path);
  check("accepted-object-metadata-only:"+i,eq(p.object,a.accepted_record.object)&&p.object.bytes===objectSizes[i]&&p.object.sha256===objectHashes[i]);
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])check("all-complete-api-maps:"+i+":"+field,eq(api[field],p.full_type[field])&&eq(api[field],a.full_type[field])&&eq(api[field],types.modules[i][field]));
  check("exact-public-endpoints-and-numeric-explicit-count:"+i,eq(api.public_names,p.endpoints)&&eq(p.endpoints,p.full_type.endpoints)&&eq(p.endpoints,target.endpoints)&&api.example_count===p.endpoints.length&&p.accepted_record.explicit_imported_types===p.endpoints.length&&target.explicit_imported_types===p.endpoints.length);
  check("exact-raw-byte-counts-and-caller-counts:"+i,eq(p.endpoints.map(n=>H(api.raw_public_types[n]).bytes),rawLengths[i])&&eq(p.endpoints.map(n=>api.explicit_argument_counts[n]),callCounts[i]));
  for(const endpoint of p.endpoints)check("complete-imported-caller:"+endpoint,api.calls[endpoint].endpoint===endpoint&&eq(api.calls[endpoint].args,api.argument_order[endpoint])&&api.raw_public_types[endpoint]===api.raw_expanded_types[endpoint]);
  check("standard-axioms-only:"+i,Object.keys(p.accepted_record.observed_axioms).length===p.endpoints.length&&p.endpoints.every(n=>eq(p.accepted_record.observed_axioms[n],["Classical.choice","Quot.sound","propext"])));
  check("no-canonical-replay-or-proof-promotion:"+i,p.accepted_key===null&&p.acceptance_kind==="ORIGINAL_STANDALONE_ACCEPTANCE_RECEIVED_GIT"&&p.accepted_record.canonical_replay_key===null&&p.accepted_record.trace===null&&p.accepted_record.canonical_verifier_invoked===false&&p.accepted_record.ledger_written===false&&p.accepted_record.old_module_builds===0&&p.accepted_record.old_module_replays===0&&a.canonical_key===null&&a.no_rebuild_or_replay===true&&a.p196==="UNDECIDED");
  check("source-import-order:"+i,eq([...src.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),p.imports)&&eq(p.imports,target.imports));
  check("exact-direct-import-keys:"+i,p.imports.length===[3,5,6][i]&&eq(Object.keys(p.direct_dependency_pins).sort(),[...p.imports].sort()));
  for(const dep of p.imports)check("direct-source-object-pair:"+i+":"+dep,!!by[dep]&&eq(p.direct_dependency_pins[dep],{source:pair(by[dep].source),object:pair(by[dep].object)}));
  by[p.module]=p;
  apiSummaries.push({module:p.module,endpoints:p.endpoints,raw_type_bytes:p.endpoints.map(n=>H(api.raw_public_types[n]).bytes),full_type_bytes:p.endpoints.map(n=>H(api.full_public_types[n]).bytes),caller_arguments:p.endpoints.map(n=>api.explicit_argument_counts[n])});
 }
 const stageBindings=j("stage_bindings"),kinds=["compile","replay","audit"],sourceMap=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,t.source_sha256]));
 let objects=Object.fromEntries(c.original_scope.targets.map(t=>[t.module,null]));
 check("exact-nine-stage-bindings",stageBindings.accepted_receipts.length===9&&stageBindings.bindings.length===9&&eq(stageBindings.modules,modules)&&eq(stageBindings.original,identity)&&eq(stageBindings.accepted_receipts,c.providers.flatMap(p=>p.accepted_record.stage_receipts)));
 for(let i=0;i<c.providers.length;i++){
  const p=c.providers[i],a=j("accepted_"+i),before={...objects},after={...objects,[p.module]:p.object},directObjects=Object.fromEntries(p.imports.map(n=>[n,p.direct_dependency_pins[n].object]));
  check("exact-three-saved-receipts:"+i,p.saved_stage_records.length===3&&a.saved_stage_records.length===3&&p.accepted_record.stage_receipts.length===3);
  for(let si=0;si<3;si++){
   const s=p.saved_stage_records[si],name=String(i+1).padStart(2,"0")+"-"+kinds[si],marked=a.saved_stage_records[si],without=Object.fromEntries(Object.entries(marked).filter(([k])=>k!=="name")),ri=3*i+si;
   check("whole-original-marker-only-name:"+name,marked.name===name&&eq(s,without)&&eq(marked,result.stages[ri])&&!Object.hasOwn(s,"name")&&eq(Object.keys(s),stageBindings.saved_stage_record_keys));
   check("reconstructed-original-receipt-sha256:"+name,H(sfPythonJson(s)).sha256===p.accepted_record.stage_receipts[si].sha256&&p.accepted_record.stage_receipts[si].sha256===stageBindings.accepted_receipts[ri].sha256&&stageBindings.bindings[ri].receipt_sha256===stageBindings.accepted_receipts[ri].sha256&&stageBindings.bindings[ri].name===name);
   check("original-stage-pass:"+name,s.module===p.module&&s.kind===kinds[si]&&s.status==="PASS"&&s.returncode===0&&s.failure===null&&s.warning_seen===false&&s.timed_out===false&&s.interrupted===false);
   check("complete-five-target-source-map:"+name,eq(s.source_hashes_before,sourceMap)&&eq(s.source_hashes_after,sourceMap));
   check("same-object-complete-five-target-map:"+name,eq(s.object_hashes_before,si===0?before:after)&&eq(s.object_hashes_after,after));
   check("exact-direct-dependency-context:"+name,eq(s.direct_dependency_bindings,directObjects)&&s.dependency_context_sha256===c.dependency_context_sha256&&s.dependency_context_sha256===p.accepted_record.dependency_context_sha256);
   check("original-one-core-8GiB-1200s:"+name,s.address_space_limit_bytes===8589934592&&s.cpu_affinity.length===1&&Number.isInteger(s.cpu_affinity[0])&&s.cpu_affinity[0]>=0&&[s.elapsed_seconds,s.aggregate_wall_seconds].every(v=>Number.isFinite(v)&&v>=0&&v<=1200));
   check("original-one-thread-environment:"+name,["LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE"].every(k=>s.environment[k]==="1")&&s.environment.LEAN_PATH===c.runtime.context_path&&s.environment.LC_ALL==="C");
   const exe=si===1?p.accepted_record.checker.path:s.environment.LEAN_SYSROOT+"/bin/lean",path=p.module.replaceAll(".","/");
   const command=si===0?[exe,...c.runtime.flags,"-o",path+".olean",path+".lean"]:si===1?[exe,"-v",p.module]:[exe,...c.runtime.flags,"ImportedAudit"+(i+1)+".lean"];
   check("exact-original-command:"+name,eq(s.command,command)&&s.cwd===c.runtime.context_path);
  }
  objects=after;
 }
 check("complete-original-runtime-flags",eq(c.runtime.flags,["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"])&&c.runtime.address_space_limit_bytes===8589934592&&c.runtime.max_native_wall_seconds===1200);
 check("stage-receipt-count-equals-nine-pass-metadata",result.stages.filter(s=>s.status==="PASS").length===9&&stageBindings.accepted_receipts.length===Number(/"original_stage_receipts": (\d+),/.exec(blocks.publish_batch)?.[1]));
 const wanted=[...Object.values(c.shared_member_paths),...c.providers.flatMap(p=>Object.values(p.member_paths))];
 check("exact-three-shared-seven-each-members",Object.keys(c.shared_member_paths).length===3&&c.providers.every(p=>Object.keys(p.member_paths).length===7)&&wanted.length===24&&new Set(wanted).size===24&&wanted.every(x=>!x.startsWith("/")&&!x.includes("\\")&&!x.split("/").some(y=>!y||y==="."||y==="..")));
 const baselineCase=j("baseline_case");
 for(const [key,value] of Object.entries(c.limits))check("fixed-or-decreased-cap:"+key,Number.isSafeInteger(value)&&value>0&&value<=baselineCase.limits[key]);
 check("measured-archive-and-object-caps",c.limits.max_zip_bytes===c.original.zip_bytes&&c.limits.max_tar_gzip_bytes===c.original.tar_bytes&&c.limits.max_zip_uncompressed_bytes===c.original.tar_bytes&&c.limits.max_object_bytes===Math.max(...c.providers.map(p=>p.object.bytes))&&c.limits.max_metadata_bytes===1048576&&c.limits.max_selected_total_bytes===17877636);
 const selectedBound=c.providers.reduce((n,p)=>n+p.source.bytes+p.audit.bytes+p.object.bytes+p.saved_stage_records.reduce((s,r)=>s+H(sfPythonJson(r)).bytes,0)+c.limits.max_metadata_bytes,0)+3*c.limits.max_metadata_bytes;
 check("selected-payload-fits-inherited-aggregate-cap",selectedBound<=c.limits.max_selected_total_bytes&&c.limits.max_selected_total_bytes<=c.limits.max_total_uncompressed_bytes&&c.limits.max_total_uncompressed_bytes===134217728);
 check("unrequested-owner-archive-latch",c.archive_latch.owner==="Root95"&&c.archive_latch.state==="UNREQUESTED0"&&c.archive_latch.requests===0&&c.archive_latch.maximum_requests===1&&c.archive_latch.evidence.includes("18014523882")&&c.archive_latch.evidence.includes("31ab8f5fe74d66ecd24b78d0c94fed7bee975d64"));
 check("original-log-and-parser-closed",c.original_terminal_latch==="CLOSED_SPENT1"&&c.saved_parser_latch==="CLOSED_SPENT1"&&authority.original_terminal_latch==="CLOSED_SPENT1"&&authority.saved_parser_latch==="CLOSED_SPENT1");

 check("one-request-no-retry-plan",plan.original_download_limit===1&&plan.per_original_download_limit===1&&plan.automatic_retry===false&&plan.forbidden_ref_mutation===true&&plan.native_processes===0&&plan.accepted_proof_replays===0);
 check("only-git-object-api-mutations",eq(plan.allowed_api_mutations,["git/blobs","git/trees","git/commits"])&&blocks.api.includes('(method == "POST" and suffix in ("git/blobs", "git/trees", "git/commits"))'));
 check("exact-current-original-allowlist",f("receiver").includes("ORIGINAL_IDS = ((52209428152, 18014523882),)")&&!blocks.api.includes("/logs"));
 check("persisted-latch-precedes-only-payload-call",blocks.receive.indexOf('group_state.update({"status": "UNKNOWN_NO_RETRY", "original_download_requests": 1})')<blocks.receive.indexOf('with api("actions/artifacts/"')&&blocks.receive.indexOf('record_state()')<blocks.receive.indexOf('with api("actions/artifacts/"')&&blocks.receive.split('with api("actions/artifacts/"').length-1===1);
 check("partial-bytes-flushed-and-retained",blocks.copy_bounded.includes("saved.write(block)")&&blocks.copy_bounded.includes("saved.flush()")&&blocks.copy_bounded.includes("partial bytes retained")&&blocks.main.includes('"retained_zip"')&&blocks.main.includes('"retained_tar_gzip"'));
 check("no-automatic-retry-on-failure",blocks.main.includes('"FAILED_NO_AUTOMATIC_RETRY"')&&blocks.api.includes("no retry")&&blocks.main.includes('require(not OUT.exists() and not OUT.is_symlink()'));
 check("anonymous-bounded-signed-redirect",blocks.api.includes('parsed.scheme == "https"')&&blocks.api.includes('anonymous = urllib.request.Request(location, headers={"User-Agent": SAFE_HEADERS["User-Agent"]})')&&blocks.NoRedirect.includes("return None"));
 check("zip-single-member-complete-integrity",blocks.receive.includes("Duplicate ZIP name")&&blocks.receive.includes("Special/encrypted ZIP member")&&blocks.receive.includes("Single exact raw bundle member")&&blocks.receive.includes("Actual original ZIP pin")&&blocks.receive.includes("Actual raw tar.gz pin"));
 check("tar-regular-nonsparse-exact-selection",blocks.receive.includes("Duplicate tar member")&&blocks.receive.includes("Only regular nonsparse tar members")&&blocks.receive.includes("Every exact selected original member required")&&blocks.receive.includes("Selected aggregate cap"));
 check("validator-complete-original-stage-contract",f("validator").includes('stage["source_hashes_before"] == stage["source_hashes_after"] == source_hashes')&&f("validator").includes('stage["object_hashes_before"] == (before if kind == "compile" else after)')&&f("validator").includes("stage == saved[0]"));
 check("validator-entire-source-object-and-record",f("validator").includes('artifact["files"][name] == pair(pins(raw))')&&f("validator").includes('record == provider["accepted_record"] == accepted[module]')&&f("validator").includes('require(pins(members[paths[role]]) == provider[role]'));
 check("no-native-subprocess-command",f("receiver").match(/subprocess\./g).length===2&&blocks.git_show.includes('["git", "show"')&&blocks.actual_head.includes('["git", "rev-parse", "HEAD"]')&&!f("validator").includes("subprocess"));
 check("actual-git-commit-tree-leaf-readback",blocks.publish_files.includes('actual["tree"]["sha"] == tree["sha"]')&&blocks.publish_files.includes('[p["sha"] for p in actual["parents"]] == [parent]')&&blocks.publish_files.includes("Actual receiving leaf metadata")&&blocks.publish_blob.includes('result["sha"] == pins(raw)["git_blob"]'));
 check("new-carrier-leaves-only",blocks.publish_files.includes("Receiving publication would overwrite")&&blocks.write_new.includes("Refuse overwrite")&&blocks.write_new.includes("Symlink destination"));
 check("literal-v2-descriptor-with-actual-origins",blocks.publish_group.includes('"schema": "p196-verified-original-modules-receiving-v2"')&&blocks.publish_group.includes('"commit": core["sha"], "tree": core["tree"]["sha"], "members": origins')&&blocks.publish_group.includes('"canonical_keys": {module: None for module in verified}')&&blocks.publish_group.includes('"historical_context_provider_count": case["original_old_module_count"]'));
 check("one-group-publication-before-batch",blocks.main.indexOf("parent = publish_group")<blocks.main.indexOf("publish_batch")&&blocks.publish_batch.includes('STATE["original_download_requests"] == 1')&&blocks.publish_batch.includes('"selected_member_count": 24'));
 check("exact-six-activation-fields",blocks.review_gate.includes('changed = ("status", "activation_base", "reviewed_source_commit", "root_review", "independent_review", "prepared_plan_sha256")'));
 check("two-distinct-current-controls-exclude-root-author",blocks.review_gate.includes('report["reviewer"] != "Root95 /root"')&&blocks.review_gate.includes("require(len(reviewers) == 2")&&blocks.review_gate.includes('report["source_commit"] == source')&&blocks.review_gate.includes('pins(raw) == expected["pin"]')&&contract.two_distinct_non_author_reviewers_required===true);
 check("reports-bind-four-current-hashes",blocks.review_gate.includes('report["receiver_sha256"] == sha(receiver_raw)')&&blocks.review_gate.includes('report["validator_sha256"] == sha(validator_raw)')&&blocks.review_gate.includes('report["workflow_sha256"] == sha(workflow_raw)')&&blocks.review_gate.includes('report["prepared_plan_sha256"] == sha(prepared)'));
 check("push-attempt-one-only",blocks.review_gate.includes('os.environ.get("GITHUB_EVENT_NAME") == "push"')&&blocks.review_gate.includes('os.environ.get("GITHUB_RUN_ATTEMPT") == "1"'));
 check("candidate-workflow-absent",!md.workflow_listing.names.includes(plan.workflow_path.split("/").at(-1))&&md.workflow_listing.commit===source);
 check("all-fifteen-retired-workflows-absent",plan.forbidden_active_workflows.length===15&&eq(plan.forbidden_active_workflows,contract.forbidden_active_workflows)&&plan.forbidden_active_workflows.every(p=>!md.workflow_listing.names.includes(p.split("/").at(-1))));
 check("receiver-workflow-measured-resources",f("workflow").includes("ulimit -v 1048576")&&f("workflow").includes("ulimit -t 180")&&f("workflow").includes("timeout --signal=TERM --kill-after=10s 600")&&f("workflow").includes("timeout-minutes: 12"));
 check("workflow-credentials-and-failure-custody",f("workflow").includes("persist-credentials: false")&&f("workflow").includes("cancel-in-progress: false")&&f("workflow").includes("if: always()")&&f("workflow").includes("include-hidden-files: true"));
 check("future-reception-not-claimed",authority.status==="ORIGINAL_NATIVE_ACCEPTED_PORTABLE_OBJECTS_PENDING"&&authority.original_archive_requests===0&&ar.original_requests_by_this_authoring_step===0&&receipt.original_requests===0&&receipt.original_log_parser_reexecuted===false);
 check("source-review-has-no-execution-credit",ar.native_processes===0&&ar.opaque_body_reads===0&&ar.accepted_proof_replays===0&&ar.ref_mutations===0&&ar.p196==="UNDECIDED"&&result.original196_status==="UNRESOLVED; this transcript parser does not prove or disprove P196.");
 check("unique-review-check-identifiers",new Set(checks.map(x=>x.id)).size===checks.length);
 const failed=checks.filter(x=>!x.passed);
 return {schema:"p196-native119-three-independent-native117-checks-v1",source_commit:source,passed:checks.length-failed.length,failed:failed.length,checks};
}
