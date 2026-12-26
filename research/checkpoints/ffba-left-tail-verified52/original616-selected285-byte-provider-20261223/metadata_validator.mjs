function validateProviderMetadata(files,H){
const checks=[]; const check=(id,p)=>checks.push({id,pass:!!p}); const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const spec=JSON.parse(files["copy616_spec.json"]),core=JSON.parse(files["core620.json"]),sel=JSON.parse(files["selected285_pairs.json"]),acc=JSON.parse(files["original616_acceptance.json"]),arts=JSON.parse(files["retained_artifact_metadata.json"]).artifacts,cb=JSON.parse(files["original_candidate_binding.json"]),plan=JSON.parse(files["original_target_plan.json"]),cat=JSON.parse(files["original_provider_catalog.json"]),cl=JSON.parse(files["original_selected269_closure.json"]);
const auth=new Map(core.pairs.map((r,i)=>[r.module,{...r,ordinal:i+1}])),old=new Map(cl.pairs.map(r=>[r.module,r])),fresh=new Map(acc.targets.map(r=>[r.module,r])),providers=new Map(Object.entries(cat.providers).flatMap(([provider,rows])=>rows.map(r=>[r.module,{...r,provider}])));
check("620-authority",core.accepted_count===620&&core.pairs.length===620&&auth.size===620&&H.sha256(files["core620.json"])==="4e30eb4859bb227fe9f9857423fba7a27311957cec8eda7524fc922aab5c24a5");
check("original-acceptance",acc.status==="ACCEPTED_FIVE_NEW_MODULES_FROM_ORIGINAL_NATIVE_EVIDENCE"&&acc.accepted_before===615&&acc.accepted_after===620&&acc.original.run===51973578663&&acc.original.job===160693775337&&acc.original.attempt===1);
check("original-artifact",arts.length===1&&arts[0].id===17921299720&&arts[0].size_in_bytes===2028791234&&arts[0].digest==="sha256:ea5e6bdaf76b35fe3c531484b72ef77555150101d8c04731c117fd69a86923ac");
check("original-head",arts[0].workflow_run.head_sha===acc.original.head&&cb.candidate===acc.original.head&&acc.original.head==="feec363da7e234004491513449a239a70a584ec4");
check("actual-workflow",cb.workflow.path===".github/workflows/ffba-k7-five-native616.yml"&&cb.workflow.sha256===H.sha256(files["evidence/original_workflow.yml.txt"]));
for(const[p,v]of Object.entries(spec.input_pins))check("input/"+p,typeof files[p]==="string"&&H.sha256(files[p])===v.sha256&&H.utf8(files[p]).length===v.bytes&&H.gitBlobOfText(files[p],H.utf8)===v.git_blob);
check("manifest-pin",spec.selected_manifest.sha256===H.sha256(files["selected285_pairs.json"])&&spec.selected_manifest.bytes===H.utf8(files["selected285_pairs.json"]).length);
check("old-catalog",providers.size===283&&cat.providers.original38.length===232&&cat.providers.original50.length===50&&cat.providers.original609.length===1&&old.size===269&&fresh.size===5);
check("target-order",eq(acc.targets.map(r=>r.ordinal),[616,617,618,619,620])&&eq(plan.targets.map(r=>r.module),acc.targets.map(r=>r.module)));
for(const r of providers.values())check("old-tuple/"+r.ordinal,["module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],auth.get(r.module)[k])));
let total=0,last=0;const groups={},seen=new Set(sel.map(r=>r.module));
check("selection-285",sel.length===285&&seen.size===285);
for(const r of sel){const a=auth.get(r.module),n=fresh.has(r.module),o=fresh.get(r.module)||providers.get(r.module),staged=n||old.has(r.module),root=staged?"p196_native616_k7_five/lean":"p196_native616_original50_copy/lean",g=n?"ORIGINAL616_NEW_TARGET":old.has(r.module)?"ORIGINAL616_SELECTED269_INPUT":"ORIGINAL616_RETAINED_ORIGINAL50_INPUT";
check("tuple/"+r.ordinal,r.ordinal===a.ordinal&&r.ordinal>last&&["module","imports","source_sha256","object_sha256"].every(k=>eq(r[k],a[k])&&eq(r[k],o[k])));last=r.ordinal;
check("location/"+r.ordinal,r.original_location===root&&r.provenance===g&&(staged||o.provider==="original50"));groups[g]=(groups[g]||0)+1;
for(const[k,e]of [["source",".lean"],["object",".olean"]]){const p=r[k],rel=r.module.replaceAll(".","/")+e,b=n?o[k+"_bytes"]:o[k].bytes;
check("member/"+r.ordinal+"/"+k,p.relative===rel&&p.archive_suffix===root+"/"+rel&&p.original_absolute_path==="/home/runner/work/_temp/"+p.archive_suffix&&p.bytes===b&&b>0&&b<=67108864&&p.sha256===r[k+"_sha256"]&&p.mode==="0444"&&p.full_archive_member===null);total+=b;}
check("closure/"+r.ordinal,r.imports.every(x=>!x.startsWith("P196.")||seen.has(x)));
if(n)check("original-command/"+r.ordinal,o.compile.command.at(-3)==="-o"&&o.compile.command.at(-2)===r.object.original_absolute_path&&o.compile.command.at(-1)===r.source.original_absolute_path);
}
check("groups",Object.keys(groups).length===3&&Object.entries(spec.selected_groups).every(([k,v])=>groups[k]===v)&&groups.ORIGINAL616_SELECTED269_INPUT===269&&groups.ORIGINAL616_NEW_TARGET===5&&groups.ORIGINAL616_RETAINED_ORIGINAL50_INPUT===11);
check("pair-bytes",total===168614288&&spec.selected_pair_bytes===total);
const rt=spec.auxiliary_runtime_archive;
check("runtime",rt.bytes===560416578&&rt.sha256==="52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"&&rt.archive_suffix==="p196_native616_runtime36_restore/P196_Completion36_Runtime_51818078399.zip"&&rt.full_archive_member===null&&rt.mode==="0444");
check("total-bodies-bytes",spec.opened_member_body_limit===571&&spec.selected_source_object_members===570&&spec.selected_total_bytes===729030866&&total+rt.bytes===729030866);
check("unobserved-prefix",spec.member_identity.full_zip_prefix_observed===false&&spec.member_identity.crc32_observed===false);
for(const root of ["p196_native616_k7_five","p196_native616_original50_copy","p196_native616_runtime36_restore"])check("retention/"+root,files["evidence/original_workflow.yml.txt"].includes("            $"+"{{ runner.temp }}/"+root+"\n"));
check("runtime-previous-download",files["evidence/restore_runtime36.py.txt"].includes('archive = work / "P196_Completion36_Runtime_51818078399.zip"')&&files["evidence/restore_runtime36.py.txt"].includes('ZIP_SHA = "'+rt.sha256+'"'));
const s=files["copy_original616_selected285.py"],prev=files["history/copy_original609_pair.py.txt"];
function body(t,n){const i=t.indexOf("def "+n+"("),j=t.indexOf("\ndef ",i+1);return i<0?null:t.slice(i,j<0?t.length:j).trimEnd();}
for(const n of ["require","sha","encoded","file_sha","canonical_local","member_name","read_pinned_json","safe_error"])check("utility/"+n,body(s,n)===body(prev,n));
check("source-spec-pin",s.includes('SPEC_SHA = "'+H.sha256(files["copy616_spec.json"])+'"'));
check("downloader-literal",H.sha256(files["historical_inventory_downloader.py"])==="904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb");
check("fixed-code-structure",(s.match(/^def /gm)||[]).length===12&&(s.match(/module\.download_artifact\(/g)||[]).length===1&&(s.match(/archive\.open\(/g)||[]).length===1&&!s.includes(".extractall(")&&!s.includes("subprocess")&&!s.includes("os.system("));
for(const x of ['require(len(infos) <= 10000, "Archive member count cap")','require(expanded <= 2 * 1024 * 1024 * 1024, "Archive expanded-byte cap")',"MAX_MEMBER = 64 * 1024 * 1024",'destination.open("xb")',"destination.chmod(0o444)",'require(current_prefix == prefix, "All selected members need one archive prefix")','"ready_for_new_proof_gate": False','"new_acceptance_claim": False'])check("guard/"+x,s.includes(x));
return {schema:"p196-original616-provider-metadata-validation/v1",status:checks.every(x=>x.pass)?"PASS_STATIC_METADATA_AND_SOURCE_BINDINGS":"FAIL_STATIC_METADATA_AND_SOURCE_BINDINGS",checks_total:checks.length,checks_passed:checks.filter(x=>x.pass).length,checks,execution:{provider_calls:0,python_parse_or_import:false,payload_downloads:0,archive_extractions:0,native_calls:0,original_log_reads:0,ref_or_workflow_actions:0},scope:"Pure JavaScript identity and data checks. The Python provider and unseen ZIP have not been exercised."};
}

export { validateProviderMetadata };
