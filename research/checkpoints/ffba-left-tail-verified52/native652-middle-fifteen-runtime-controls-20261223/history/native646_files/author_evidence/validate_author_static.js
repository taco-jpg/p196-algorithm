function validateNative646(d,H,final=false){
function cleanLean(s){let out="",depth=0,quote=false;for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";}else if(quote){if(c==="\\"){out+="  ";i++;}else if(c==='"'){quote=false;out+=" ";}else out+=c==="\n"?"\n":" ";}else if(c==="/"&&n==="-"){depth=1;out+="  ";i++;}else if(c==="-"&&n==="-"){while(i<s.length&&s[i]!=="\n"){out+=" ";i++;}if(i<s.length)out+="\n";}else if(c==='"'){quote=true;out+=" ";}else out+=c;}return out;}
const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),sum=(a,f)=>a.reduce((n,x)=>n+f(x),0);
function ck(name,ok){checks.push({name,pass:!!ok});if(!ok)throw Error("Native646 static: "+name);}
const p=d.plan,old=d.oldPlan,rows=d.scope.targets,files=d.files,refs=d.refs,core=JSON.parse(files["core677.json"]),closure=JSON.parse(files["accepted344_closure.json"]).pairs,cat=JSON.parse(files["provider_catalog.json"]),pairs=cat.providers.original645,A=new Map(core.pairs.map((r,i)=>[r.module,{ordinal:i+1,...r}])),S=new Map(pairs.map(r=>[r.module,r]));
ck("frozen Root143 base",p.base_authority.commit==="f54ea005b767b74a7acee54b7d3b5da38c39bab1"&&p.base_authority.tree==="1e12a2ffbf88c7c98b5766cc64600a3ead67ac8e");
ck("current677 exact core",core.accepted_count===677&&A.size===677&&H.id(files["core677.json"]).sha256==="78c20de4d693cc7f949d0b62b6c67654d2cb129019897a77d658183a0de223f7");
ck("Root48 totals",p.targets.length===48&&sum(rows,r=>r.theorem_body_count)===527&&sum(rows,r=>r.expected_audits.length)===313&&sum(rows,r=>r.source_bytes)===1207199);
ck("344 exact inputs",closure.length===344&&pairs.length===344&&cat.union_pairs===344&&cat.selected_pairs===344);
ck("344 exact pair bytes",sum(pairs,r=>r.source.bytes+r.object.bytes)===271663093);
ck("689 opened bodies including runtime",pairs.length*2+1===689&&271663093+p.runtime.zip_bytes===832079671);
ck("single original645 provider",eq(p.providers.map(x=>x.id),["original645"])&&eq(Object.keys(cat.providers),["original645"]));
const seen=new Set();
for(const r of closure){
 const a=A.get(r.module),x=S.get(r.module);ck("closure member "+r.module,!!a&&!!x&&!seen.has(r.module));
 for(const k of ["ordinal","module","imports","source_sha256","object_sha256"])ck("tuple "+r.module+"/"+k,eq(r[k],a[k])&&eq(x[k],a[k]));
 for(const c of r.imports)if(c.startsWith("P196."))ck("accepted order "+r.module+"/"+c,seen.has(c));
 for(const k of ["source","object"]){const z=x[k];ck("unique exact suffix "+r.module+"/"+k,z.archive_suffix==="p196_native645_middle_fifteen/lean/"+z.relative&&z.full_archive_member===null&&z.crc32===null&&z.archive_mode===null&&z.mode==="0444");}
 seen.add(r.module);
}
ck("161 and154 retained",S.get("P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts")?.ordinal===161&&S.get("P196.UniformCapLeftTailDynamics.ShiftedZeroPrefix")?.ordinal===154);
for(const n of [676,677]){const a=core.pairs[n-1];ck("new accepted prefix byte only "+n,S.get(a.module)?.ordinal===n&&!p.targets.some(t=>t.module===a.module));}
const previous=JSON.parse(d.oldFiles["provider_catalog.json"]).providers.original644;
for(const a of previous){const b=S.get(a.module);ck("old342 authority literal "+a.module,!!b&&["ordinal","module","imports","source_sha256","object_sha256"].every(k=>eq(a[k],b[k]))&&a.source.bytes===b.source.bytes&&a.object.bytes===b.object.bytes);}
ck("only two accepted additions",pairs.length-previous.length===2&&pairs.filter(x=>!previous.some(a=>a.module===x.module)).every(x=>x.ordinal===676||x.ordinal===677));
const done=new Set(),reach=new Set(),audits=new Set(),auditTable=JSON.parse(files["audits/native646_qualification_table.json"]);
function visit(m){if(!m.startsWith("P196.")||reach.has(m))return;ck("reachable "+m,A.has(m));reach.add(m);for(const c of A.get(m).imports)visit(c);}
for(let i=0;i<p.targets.length;i++){
 const t=p.targets[i],r=rows[i],oldTarget=old.targets[i+2],s=files[t.source_file],id=H.id(s);
 ck("fixed target "+(i+1),t.position===i+1&&t.previous_native645_position===i+3&&t.module===r.module&&t.source_git_blob===r.source_git_blob&&t.source_sha256===r.source_sha256&&t.source_bytes===r.source_bytes&&eq(t.direct_imports,r.direct_imports)&&eq(t.expected_audits,r.expected_audits));
 ck("full source identity "+t.module,id.git_blob===t.source_git_blob&&id.sha256===t.source_sha256&&id.bytes===t.source_bytes);
 ck("target never accepted "+t.module,!A.has(t.module)&&!done.has(t.module));
 ck("options "+t.module,s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000"));
 const imports=[...s.matchAll(/^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(x=>x[1]);ck("literal imports "+t.module,eq(imports,t.direct_imports));
 const count=[...cleanLean(s).matchAll(/^(?:private[ \t]+)?(?:theorem|lemma)[ \t]+/gm)].length;ck("body declaration count "+t.module,count===t.theorem_body_count);
 const selectors=[...s.matchAll(/^#print[ \t]+axioms[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$/gm)].map(x=>x[1]), bindings=auditTable.bindings.filter(x=>x.module===t.module);
 ck("source audit count "+t.module,selectors.length===t.expected_audits.length&&bindings.length===selectors.length);
 ck("complete current source peer "+t.module,t.source_review.complete_report_retained===true&&refs[t.source_review.path]?.git_blob===t.source_review.git_blob);
 if(files[t.source_review.path])ck("full report identity "+t.module,H.id(files[t.source_review.path]).git_blob===t.source_review.git_blob);
 for(let j=0;j<bindings.length;j++){const a=bindings[j];ck("public source audit "+t.module+"/"+j,a.position===t.position&&a.selector===selectors[j]&&a.public===true&&a.global_name===t.expected_audits[j]&&a.global_name===a.declaration_namespace+"."+a.declaration_name&&a.source_identity.git_blob===t.source_git_blob&&!audits.has(a.global_name));audits.add(a.global_name);}
 ck("old audit names literal "+t.module,eq(t.expected_audits,oldTarget.expected_audits));
 if(i>0)ck("other47 complete source and peer literal "+t.module,s===d.oldFiles[t.source_file]&&eq(t.source_review,oldTarget.source_review));
 for(const c of t.direct_imports)if(c.startsWith("P196.")){ck("target order "+t.module+"/"+c,done.has(c)||A.has(c));if(!done.has(c))visit(c);}
 done.add(t.module);
}
ck("exact recursive344 closure",reach.size===344&&[...reach].every(m=>seen.has(m)));
ck("313 unique public names",audits.size===313);
ck("only48 current source files",Object.keys(refs).filter(x=>x.startsWith("source/")).length===48);
ck("resources literal",eq(p.resources,old.resources));
ck("acceptance rules literal",eq(p.acceptance,old.acceptance));
ck("runtime fixed tools",["root","lean","checker","lean_sysroot","manifest","install_receipt","lean_sha256","checker_sha256","manifest_sha256","installer_sha256","artifact_id","zip_sha256","zip_bytes","regular_file_bytes"].every(k=>eq(p.runtime[k],old.runtime[k])));
ck("runtime zero downloads",p.runtime.zip_bytes===560416578&&p.runtime.transport.additional_downloads===0&&p.runtime.transport.provider_id==="original645");
ck("one exact upload exclusion",eq(p.upload_only_exclusions,["p196_native646_original645_copy344/P196_Original645_52110225957.zip"]));
ck("exact646 branch",p.activation_branch==="ci/ffba-middle-fifteen-native646-20261223");
const c=d.consumer,q=p.providers[0],providerFiles=d.providerFiles;
ck("full Copy344 receipt contract",eq(q.receipt_expected,c.receipt_expected)&&eq(q.zero_counters,c.zero_counters)&&eq(q.runtime_archive,c.runtime_archive));
ck("provider source pin",q.script===c.script&&q.script_sha256===H.id(providerFiles[q.script]).sha256);
ck("provider sibling directory",q.packet_directory==="original645-selected344-byte-provider-20261223");
ck("provider manifest bound",H.id(files[q.input_manifest_file]).sha256===q.input_manifest_sha256);
for(const row of JSON.parse(files[q.input_manifest_file]).files){const id=H.id(providerFiles[row.path]);ck("provider pinned "+row.path,id.bytes===row.bytes&&id.sha256===row.sha256&&id.git_blob===row.git_blob);}
ck("source input consumed677",q.receipt_expected.core677_sha256===H.id(files["core677.json"]).sha256&&q.receipt_expected.provider_authority_count===677);
ck("native same677 closure",p.authority.core_sha256===H.id(files["core677.json"]).sha256&&p.authority.closure_sha256===H.id(files["accepted344_closure.json"]).sha256);
ck("catalog identity",p.provider_catalog.sha256===H.id(files["provider_catalog.json"]).sha256);
const script=files["run_new_targets.py"],runtime=files["restore_runtime36.py"];
ck("harness exact plan and core pins",script.includes('PLAN_SHA = "'+H.id(files["target_plan.json"]).sha256+'"')&&script.includes('CORE_SHA = "'+H.id(files["core677.json"]).sha256+'"'));
ck("runtime exact plan pin",runtime.includes('PLAN_SHA = "'+H.id(files["target_plan.json"]).sha256+'"'));
ck("selected byte guard current",script.includes('selected_bytes == plan["provider_catalog"]["selected_bytes"] == 271663093'));
ck("archive expanded bound current",script.includes('receipt["actual_archive_expanded_bytes"] <= 1162733399'));
ck("transport disk bound current",script.includes('receipt["transport_disk_free_before"] >= 2061921934'));
ck("staged exact688",script.includes("len(actual_staged) == 688"));
ck("staging label current",script.includes('"SELECTED344_STAGING_STARTED"'));
ck("postbindings current",script.includes('"all344_provider_pairs_runtime_zip_and_receipts_unchanged"')&&script.includes('"all344_and48_sources_tools_and_verified_prefix_unchanged"'));
for(const path of ["run_new_targets.py","restore_runtime36.py","validate_static.py"])ck("no stale current labels "+path,!/\b675\b|\b342\b|\b50\b|\b323\b|269448253|SELECTED342|selected342|original644|copy644|native645|all342|and50|50-target/.test(files[path]));
function body(t,n){const st=t.indexOf("def "+n+"(");if(st<0)throw Error(n);const next=t.slice(st+1).search(/^def |^if __name__/m);return next<0?t.slice(st):t.slice(st,st+1+next);}
ck("strict success verifier whole literal",body(script,"verify_success")===body(d.oldFiles["run_new_targets.py"],"verify_success"));
for(const path of ["trusted_build.py","install_runtime36.py","historical_inventory_downloader.py"])ck("trusted executable literal "+path,files[path]===d.oldFiles[path]);
const inv=JSON.parse(files["inherited_workflow_inventory.json"]),oldInv=JSON.parse(d.oldFiles["inherited_workflow_inventory.json"]);
ck("actual frozen71 inventory",inv.observed_count===71&&inv.base_commit===p.base_authority.commit&&eq(inv.files,oldInv.files));
ck("no646 workflow inherited",!inv.files.some(x=>x.path===".github/workflows/ffba-middle-fifteen-native646.yml"));
ck("no645 workflow inferred",!inv.files.some(x=>x.path===".github/workflows/ffba-middle-fifteen-native645.yml"));
for(const [path,t] of Object.entries(files)){const id=H.id(t);ck("complete current text binding "+path,refs[path]?.git_blob===id.git_blob&&refs[path]?.sha256===id.sha256&&refs[path]?.bytes===id.bytes);}
const invRows=JSON.parse(files["author_evidence/complete_predecessor_inverse.json"]).files;
ck("complete665 predecessor inverse rows",invRows.length===665);
for(const r of invRows){const z=refs[r.reconstruct_from];ck("old actual reconstruction "+r.old_path,z&&z.git_blob===r.old_identity.git_blob&&z.sha256===r.old_identity.sha256&&z.bytes===r.old_identity.bytes);}
function applyInverse(current,edits){let t=current;for(const e of edits.slice().reverse()){ck("exact inverse interval "+e.after_offset,t.slice(e.after_offset,e.after_offset+e.after.length)===e.after);t=t.slice(0,e.after_offset)+e.before+t.slice(e.after_offset+e.after.length);}return t;}
const py=JSON.parse(files["author_evidence/python_positional_delta.json"]);
for(const row of py.files)ck("whole Python inverse "+row.path,applyInverse(files[row.path],row.edits)===d.oldFiles[row.path]);
const wd=JSON.parse(files["author_evidence/workflow_positional_delta.json"]);ck("whole workflow inverse",applyInverse(files["workflow.template.yml.txt"],wd.edits)===d.oldFiles["workflow.template.yml.txt"]);
for(const [label,path]of [["plan","target_plan.json"],["catalog","provider_catalog.json"]]){const delta=JSON.parse(files["author_evidence/"+label+"_complete_delta.json"]);ck("whole JSON inverse "+label,applyInverse(files[path],delta.text_edits)===d.oldFiles[path]);}

if(final){
 ck("provider peer complete",p.providers[0].peer.complete_report_adopted===true&&p.reuse_history.copy344_full_provider_peer_adopted===true);
 const mf=JSON.parse(files["controls_manifest.json"]),wf=files["workflow.template.yml.txt"];
 for(const row of mf.files)ck("runtime manifest row "+row.path,refs[row.path]?.git_blob===row.git_blob&&refs[row.path]?.sha256===row.sha256&&refs[row.path]?.bytes===row.bytes);
 ck("workflow exact manifest",wf.includes("--manifest-sha "+H.id(files["controls_manifest.json"]).sha256));
 ck("workflow exact branch",wf.includes("refs/heads/"+p.activation_branch));
 ck("workflow one attempt",wf.includes("github.run_attempt == 1"));
 const exclusions=wf.split("\n").filter(x=>x.trim().startsWith("!"));
 ck("one exact negative upload path",exclusions.length===1&&exclusions[0].trim()==="!"+"$"+"{{ runner.temp }}/"+p.upload_only_exclusions[0]);
 ck("workflow current provider args",wf.includes("copy_original645_selected344.py")&&wf.includes("--copy645-work")&&!/native645-middle-fifteen-runtime-controls|copy_original644_selected342|--copy644-work/.test(wf));
}
return {schema:"p196-native646-author-static-validation/v1",status:"PASS",final_binding_checked:final,checks:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,results:checks,subject_execution:false,python_ast_executed:false,compiler_calls:0,provider_calls:0,ref_actions:0};
}