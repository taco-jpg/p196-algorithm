(function validateOriginal639Provider(files, hash, transform) {
const checks=[];
function check(name,pass,detail){checks.push({name,pass:Boolean(pass),...(detail===undefined?{}:{detail})});}
function canonical(x){if(x===null||typeof x!=="object")return JSON.stringify(x);if(Array.isArray(x))return "["+x.map(canonical).join(",")+"]";return "{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";}
const same=(a,b)=>canonical(a)===canonical(b),json=p=>JSON.parse(files[p]);
const spec=json("copy639_spec.json"),core=json("core655.json"),priorCore=json("history/core654.json"),acc=json("original639_acceptance.json"),art=json("retained_artifact_metadata.json"),plan=json("original639_target_plan.json"),catalog=json("original639_provider_catalog.json"),prior=json("prior_selected320_pairs.json"),selected=json("selected321_pairs.json"),closure=json("root_authority/accepted321_closure.json"),contract=json("consumer_contract.json");
const source=files["copy_original639_selected321.py"],oldSource=files["history/copy_original637_selected320.py"],oldSpec=json("history/copy637_spec.json"),wf=files["evidence/original_workflow.yml.txt"];
check("core655 cardinality",core.accepted_count===655&&core.pairs.length===655);
check("exact Root acceptance schema",acc.schema==="p196-original639-one-prefix-root-acceptance/v1"&&acc.status==="ACCEPTED_EXACT_FIRST_ORIGINAL_MODULE_ONLY");
check("one appended admission",acc.previous_accepted_count===654&&acc.accepted_count===655&&same(acc.accepted_ordinals,[655])&&same(acc.new_pairs,core.pairs.slice(654))&&acc.accepted_prefix_unchanged===true&&acc.whole_batch_passed===false&&acc.whole_batch_acceptance===false);
for(let i=0;i<654;i++)check("old accepted tuple "+(i+1),same(core.pairs[i],priorCore.pairs[i]));
check("core matches Root admission",same(hash(files["core655.json"]),acc.core));
check("original639 run/job/head",acc.run===52059354202&&acc.job===160968527416&&acc.attempt===1&&acc.original_candidate==="adfaf2ff79070df719d5003eafa44e8980ac188c");
check("closed original authority",acc.console.acquisitions===1&&acc.console.endpoint==="PERMANENTLY_CLOSED");
check("exact artifact wrapper",Object.keys(art).join(",")==="artifacts"&&art.artifacts.length===1&&same(art.artifacts[0],acc.original_artifact));
const a=art.artifacts[0];
check("exact artifact pins",a.id===17955377833&&a.size_in_bytes===1055085114&&a.digest==="sha256:9eea8e51f81ace0830c3490aca25d7733acc8f21b1b23678a24aa7dec9d3b773"&&a.workflow_run.id===acc.run&&a.workflow_run.head_sha===acc.original_candidate);
check("original39/239 plan",plan.accepted_catalog_unchanged===654&&plan.targets.length===39&&plan.targets.reduce((n,t)=>n+t.expected_audits.length,0)===239);
check("original320 catalog",catalog.current_tuple_authority===654&&catalog.union_pairs===320&&catalog.selected_pairs===320&&catalog.excluded_superset_modules.length===0&&Object.keys(catalog.providers).join(",")==="original637");
check("exact prior selection",same(prior,catalog.providers.original637.slice().sort((a,b)=>a.ordinal-b.ordinal))&&prior.length===320);
check("executed plan catalog binding",plan.provider_catalog.sha256===hash(files["original639_provider_catalog.json"]).sha256&&plan.provider_catalog.selected_bytes===234989556);
check("one original success",acc.successful_targets.length===1&&acc.successful_targets[0].position===1&&acc.successful_targets[0].module===plan.targets[0].module);
check("failed second and37 unattempted",acc.failed_target.position===2&&acc.failed_target.module===plan.targets[1].module&&acc.failed_target.source_sha256===plan.targets[1].source_sha256&&same(acc.unattempted_targets,plan.targets.slice(2).map(t=>t.module))&&acc.unattempted_targets.length===37);
const root="p196_native639_opening_rows_remaining/lean",runtimeSuffix="p196_native639_original637_copy320/runtime/P196_Completion36_Runtime_51818078399.zip";
check("actual main root",plan.paths.new_target_work_child+"/lean"===root);
check("actual provider root",same(plan.paths.provider_work_children,{original637:"p196_native639_original637_copy320"})&&plan.paths.accepted_staging==="lean");
check("actual upload roots",["p196_native639_opening_rows_remaining","p196_native639_original637_copy320"].every(r=>wf.includes("            $"+"{{ runner.temp }}/"+r+"\n")));
check("compression0/hidden",wf.includes("          compression-level: 0\n")&&wf.includes("          include-hidden-files: true\n"));
check("single old enclosing ZIP exclusion",wf.split("\n").filter(l=>l.trim().startsWith("!")).length===1&&wf.includes("!$"+"{{ runner.temp }}/p196_native639_original637_copy320/P196_Original637_52046888282.zip"));
const selectedSet=new Set(),emitted=new Set(),oldBy=new Map(prior.map(r=>[r.module,r]));let bytes=0;const groups={};
for(const row of selected){
 const auth=core.pairs[row.ordinal-1],origin=oldBy.get(row.module),isNew=row.ordinal===655;
 check("selected tuple "+row.ordinal,same({module:row.module,imports:row.imports,source_sha256:row.source_sha256,object_sha256:row.object_sha256},auth)&&!selectedSet.has(row.module));
 check("dependency order "+row.ordinal,row.imports.every(dep=>!dep.startsWith("P196.")||emitted.has(dep)));
 check("provenance "+row.ordinal,row.original_location===root&&row.provenance===(isNew?"ORIGINAL639_ACCEPTED_SUCCESS_PREFIX":"ORIGINAL639_SELECTED320_INPUT"));
 if(!isNew)check("prior tuple "+row.ordinal,!!origin&&["ordinal","module","imports","source_sha256","object_sha256"].every(k=>same(origin[k],row[k])));
 else check("new655 actual tuple",row.module===acc.successful_targets[0].module&&row.source_sha256===acc.successful_targets[0].source_sha256&&row.object_sha256===acc.successful_targets[0].object_sha256);
 for(const [kind,ext]of [["source",".lean"],["object",".olean"]]){
  const pin=row[kind],rel=row.module.replace(/\./g,"/")+ext,wanted=isNew?(kind==="source"?plan.targets[0].source_bytes:acc.successful_targets[0].object_bytes):origin[kind].bytes;
  check("relative "+row.ordinal+" "+kind,pin.relative===rel&&pin.archive_suffix===root+"/"+rel&&pin.original_absolute_path==="/home/runner/work/_temp/"+root+"/"+rel);
  check("bytes/hash "+row.ordinal+" "+kind,pin.bytes===wanted&&pin.bytes>0&&pin.bytes<=67108864&&pin.sha256===row[kind+"_sha256"]);
  check("unobserved identity "+row.ordinal+" "+kind,pin.full_archive_member===null&&pin.crc32===null&&pin.archive_mode===null&&pin.mode==="0444"&&pin.mode_semantics==="COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN");
  bytes+=pin.bytes;
 }
 selectedSet.add(row.module);emitted.add(row.module);groups[row.provenance]=(groups[row.provenance]||0)+1;
}
check("321 ordered pairs",selected.length===321&&selected.every((r,i)=>i===0||r.ordinal>selected[i-1].ordinal));
check("exact groups",same(groups,{"ORIGINAL639_SELECTED320_INPUT":320,"ORIGINAL639_ACCEPTED_SUCCESS_PREFIX":1}));
check("proof byte total",bytes===237176409&&selected[320].source.bytes===16141&&selected[320].object.bytes===2170712);
check("failed target excluded",!selectedSet.has(acc.failed_target.module));
check("current exact closure",closure.pair_count===321&&closure.authority_count===655&&closure.authority_commit===spec.authority.accepted_publication&&same(closure.pairs,selected.map(r=>({ordinal:r.ordinal,module:r.module,imports:r.imports,source_sha256:r.source_sha256,object_sha256:r.object_sha256}))));
const auth=new Map(core.pairs.map(x=>[x.module,x])),remaining=plan.targets.slice(1),pending=new Map(remaining.map(x=>[x.module,x])),needed=new Set();
function walk(name){if(!name.startsWith("P196."))return;if(pending.has(name)){for(const x of pending.get(name).direct_imports)walk(x);return;}if(needed.has(name))return;if(!auth.has(name))throw Error("Missing accepted import "+name);needed.add(name);for(const x of auth.get(name).imports)walk(x);}
for(const t of remaining)walk(t.module);
check("remaining38 exact accepted closure",same([...needed].sort(),[...selectedSet].sort()));
for(const [p,pin]of Object.entries(spec.input_pins))check("spec pin "+p,same(hash(files[p]),pin));
check("core/spec source constants",source.includes('CORE_SHA = "'+hash(files["core655.json"]).sha256+'"')&&source.includes('SPEC_SHA = "'+hash(files["copy639_spec.json"]).sha256+'"'));
check("selected manifest pin",same(hash(files["selected321_pairs.json"]),{bytes:spec.selected_manifest.bytes,sha256:spec.selected_manifest.sha256,git_blob:spec.selected_manifest.git_blob})&&spec.selected_manifest.path==="selected321_pairs.json");
check("spec counts",spec.selected_pairs===321&&spec.selected_source_object_members===642&&spec.selected_pair_bytes===237176409&&spec.selected_total_bytes===797592987&&spec.opened_member_body_limit===643);
check("archive guards",spec.guards.max_archive_members===10000&&spec.guards.max_archive_expanded_bytes===1055085114&&spec.guards.max_accepted_source_or_object_member_bytes===67108864&&spec.guards.transport_disk_free_minimum_bytes===1919786965);
check("other copy guards literal",Object.keys(oldSpec.guards).filter(k=>!["max_archive_expanded_bytes","transport_disk_free_minimum_bytes"].includes(k)).every(k=>same(oldSpec.guards[k],spec.guards[k])));
const rt=spec.auxiliary_runtime_archive;
check("runtime exact body",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&rt.archive_suffix===runtimeSuffix&&rt.original_absolute_path==="/home/runner/work/_temp/"+runtimeSuffix&&rt.relative==="runtime/P196_Completion36_Runtime_51818078399.zip");
check("runtime source provenance",rt.original_artifact_id===17860608186&&rt.original_run_id===51818078399&&rt.mode==="0444"&&rt.full_archive_member===null&&rt.crc32===null&&rt.archive_mode===null);
check("runtime true historical suffix",plan.paths.provider_work_children.original637+"/"+plan.providers[0].runtime_archive.relative===rt.archive_suffix);
check("all selected byte total",bytes+rt.bytes===797592987);
const fields={ARTIFACT_ID:17955377833,ARTIFACT_BYTES:1055085114,RUNTIME_BYTES:560416578,PAIR_BYTES:237176409,MAX_TOTAL:797592987};
for(const [k,v]of Object.entries(fields))check("source constant "+k,source.includes(k+" = "+v+"\n"));
check("historical runtime literal",source.includes('RUNTIME_SUFFIX = "'+runtimeSuffix+'"'));
check("archive and opening caps",source.includes("len(infos) <= 10000")&&source.includes("expanded <= MAX_ARCHIVE_EXPANDED")&&source.includes("len(resolved) == 643")&&source.includes('receipt["opened_archive_member_bodies"] <= 643'));
check("fresh exact download name",source.includes('download = work / "P196_Original639_52059354202.zip"'));
const rebuilt=transform(oldSource,{artifact_sha256:spec.artifact.sha256,core_sha256:hash(files["core655.json"]).sha256,spec_sha256:hash(files["copy639_spec.json"]).sha256,head:spec.original.head});
check("whole forward and inverse",rebuilt.source===source&&rebuilt.inverse_exact===true);
function funcs(s){const hits=[...s.matchAll(/^def ([a-zA-Z_]\w*)\(/gm)];return Object.fromEntries(hits.map((m,i)=>[m[1],s.slice(m.index,i+1<hits.length?hits[i+1].index:s.indexOf('\nif __name__',m.index))]));}
const currentFns=funcs(source),oldFns=funcs(oldSource);
check("12 complete functions",Object.keys(currentFns).length===12);
for(const name of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])check("literal utility "+name,currentFns[name]===oldFns[name]);
check("copy-selected cap-only delta",currentFns.copy_selected_member===oldFns.copy_selected_member.replace("<= 641","<= 643"));
check("main dispatch-only delta",currentFns.main===oldFns.main.replace("return copy637(packet, work)","return copy639(packet, work)"));
check("literal downloader",hash(files["historical_inventory_downloader.py"]).sha256==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
check("contract source/spec pins",same(contract.script_identity,hash(source))&&same(contract.specification_identity,hash(files["copy639_spec.json"])));
check("contract321 receipt",contract.receipt_expected.copied_pairs===321&&contract.receipt_expected.copied_source_files===321&&contract.receipt_expected.copied_object_files===321&&contract.receipt_expected.opened_archive_member_bodies===643&&contract.receipt_expected.selected_bytes===797592987&&contract.receipt_expected.core655_sha256===spec.authority.core_sha256);
check("contract actual transport fields",contract.receipt_expected.actual_zip_sha256===spec.artifact.sha256&&contract.receipt_expected.download_status==="DOWNLOADED_EXACT_ZIP");
check("contract false acceptance flags",contract.receipt_expected.new_acceptance_claim===false&&contract.receipt_expected.ready_for_new_proof_gate===false&&contract.receipt_expected.original639_gate_or_intake_reexecuted===false);
check("contract nested shape",contract.pair_hashes_are_nested===true&&contract.flat_source_object_hashes_in_emitted_pair===false&&contract.members_file==="selected321_members.json"&&contract.receipt_file==="copy639_receipt.json");
check("no stale current constants",!["17951717523","160928504420","52046888282","core654","p196_native637_whole_ten_exclusion","795406134"].some(x=>source.includes(x)));
return {schema:"p196-original639-selected321-static-author-validation/v1",checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass),total:checks.length,subject_executed:false,provider_executed:false,original_endpoint_calls:0};
})