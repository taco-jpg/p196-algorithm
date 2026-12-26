function validateNative632(M,A,W,H){
const C=[],ck=(id,p)=>C.push({id,pass:!!p}),j=JSON.parse,b=M.binding,p=M.sections.provider.files,c=M.sections.controls.files,pr=M.sections.preparation.files;
const pin=(s,r)=>typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&H.gitBlobOfText(s,H.utf8)===(r.computed_git_blob||r.git_blob||r.source_git_blob);
ck("fixed base",b.candidate.parent==="0a5fcaf3cc16fe04a7c3813cccda0d068c2caf09"&&b.candidate.parent_tree==="f9f56298af4ff5f00120c81f63f0281595c611be");
for(const r of b.files)ck("author:"+r.section+"/"+r.path,pin(M.sections[r.section].files[r.path],r));
ck("96 bodies5377367B",b.files.length===96&&b.files.reduce((s,r)=>s+r.bytes,0)===5377367&&Object.values(M.sections).reduce((s,x)=>s+Object.keys(x.files).length,0)===96);
ck("exact author binding",JSON.stringify(j(M.binding_text))===JSON.stringify(b)&&pin(M.binding_text,M.binding_identity));
ck("full prior Cap2847",H.sha256(c["adopted_peers/native631_cap_full_review.json"])==="2528e60c3c19b24576b1b93c81f4908cdfd66aca1e8ec98b453e63b2fde59c93"&&p["adopted_peers/native631_cap_full_review.json"]===c["adopted_peers/native631_cap_full_review.json"]);
ck("full prior Root1699",H.sha256(c["adopted_peers/native631_root_gate.json"])==="8c9c71978c75c4897dc0fee90f5ab4c9d5c986bed2a54759ee17498f587de022"&&p["adopted_peers/native631_root_gate.json"]===c["adopted_peers/native631_root_gate.json"]);
ck("full repair Cap95",H.sha256(c["adopted_peers/target_01_repair_cap_peer.json"])==="21ff70898c015edec123f2d56ff47af97e794a00bbbbe4ee1a26ff19d912388a");
ck("full original Cap343",H.sha256(c["adopted_peers/target_01_prior_cap343.json"])==="01bd1f36781cd3eeec0ec812c9aa3c5196ccbc47d01ed70e5a4486e188bc7ec3");
const core=j(c["core636.json"]),plan=j(c["target_plan.json"]),old=j(p["original631_target_plan.json"]),sel=j(p["selected301_pairs.json"]),prior=j(p["prior_selected300_pairs.json"]),closure=j(c["accepted301_closure.json"]),acc=j(p["original631_acceptance.json"]);
ck("literal core636",c["core636.json"]===p["core636.json"]&&H.sha256(c["core636.json"])==="94daf1f156615d420a8dff04eb6902244cefab06da18e0840d989ef991a16956"&&core.pairs.length===636);
ck("literal acceptance636",p["original631_acceptance.json"]===c["adopted_authority/current_native_acceptance.json"]&&H.sha256(p["original631_acceptance.json"])==="82be88245f9fa4a042905ff9f02b367040e7bd24d9aba4c08f127fd0c4762606");
ck("fixed17/84/301",plan.targets.length===17&&plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===84&&sel.length===301&&closure.pairs.length===301&&closure.targets.length===17);
ck("literal old3-18 records",JSON.stringify(plan.targets.slice(1))===JSON.stringify(old.targets.slice(2)));
ck("fixed7c798 repair first",plan.targets[0].source_sha256==="7c7989f3f34d36661cb0230f2072193dff4874584214a5dc757aa7cedcccec87");
ck("source total235178B",plan.targets.reduce((s,t)=>s+t.source_bytes,0)===235178);
ck("new1 literal current tuple",JSON.stringify(acc.new_pairs)===JSON.stringify(core.pairs.slice(635))&&JSON.stringify(acc.accepted_ordinals)===JSON.stringify([636]));
const accepted=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),targets=new Map(plan.targets.map((t,i)=>[t.module,{...t,index:i}])),used=new Set(),seen=new Set();
function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=accepted.get(m);if(a){used.add(m);a.imports.forEach(visit);}else{const t=targets.get(m);if(!t)throw Error("unknown "+m);t.direct_imports.forEach(visit);}}
for(const [i,t]of plan.targets.entries()){const s=c[t.source_file],z=H.inspectLeanSource(s);
ck("source:"+t.module,H.sha256(s)===t.source_sha256&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob&&H.utf8(s).length===t.source_bytes);
ck("imports/audits:"+t.module,JSON.stringify(z.imports)===JSON.stringify(t.direct_imports)&&JSON.stringify(z.audits)===JSON.stringify(t.expected_audits));
ck("new ordered target:"+t.module,!accepted.has(t.module)&&t.direct_imports.every(m=>!m.startsWith("P196.")||accepted.has(m)||(targets.has(m)&&targets.get(m).index<i)));
ck("proof guards:"+t.module,s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000")&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(H.stripLeanCommentsAndStrings(s)));visit(t.module);}
ck("independent accepted closure",used.size===301&&sel.every(r=>used.has(r.module))&&closure.pairs.every(r=>used.has(r.module)));
let prev=0,total=0;const oldBy=new Map(prior.map(r=>[r.module,r])),newBy=new Map(acc.successful_targets.map(r=>[r.module,r]));
for(const r of sel){const a=accepted.get(r.module);ck("tuple:"+r.module,!!a&&r.ordinal===a.ordinal&&r.ordinal>prev&&JSON.stringify(r.imports)===JSON.stringify(a.imports)&&r.source_sha256===a.source_sha256&&r.object_sha256===a.object_sha256);prev=r.ordinal;
for(const k of ["source","object"]){const q=r[k],rel=r.module.replaceAll(".","/")+(k==="source"?".lean":".olean");ck("body:"+r.module+"/"+k,q.relative===rel&&q.archive_suffix==="p196_native631_two_zero_following_remaining/lean/"+rel&&q.full_archive_member===null&&q.mode==="0444"&&q.sha256===r[k+"_sha256"]);total+=q.bytes;}
const o=oldBy.get(r.module);if(o)ck("literal prior300:"+r.module,r.provenance==="ORIGINAL631_SELECTED300_INPUT"&&["source","object"].every(k=>["relative","bytes","sha256","mode"].every(v=>r[k][v]===o[k][v])));else{const n=newBy.get(r.module),t=old.targets.find(x=>x.module===r.module);ck("new original631 prefix:"+r.module,!!n&&!!t&&r.ordinal===635+n.position&&r.provenance==="ORIGINAL631_ACCEPTED_PREFIX_TARGET"&&r.source.bytes===t.source_bytes&&r.source.sha256===t.source_sha256&&r.object.bytes===n.object_bytes&&r.object.sha256===n.object_sha256);}}
ck("exact selected bytes",total===203501013&&total+560416578===763917591&&prior.length===300&&newBy.size===1);
const pd=j(p["source_delta.json"]),ed=j(pr["execution_delta.json"]);
function inverse(name,d,before,after){ck(name+" old",pin(before,d.before));ck(name+" new",pin(after,d.after));const a=before.split(/(?<=\n)/),z=after.split(/(?<=\n)/);for(const e of d.edits){ck(name+" line"+e.line,a[e.line-1]===e.before&&z[e.line-1]===e.after);a[e.line-1]=e.after;z[e.line-1]=e.before;}ck(name+" whole inverse",a.join("")===after&&z.join("")===before);}
inverse("provider",pd.line_inverse,p["history/copy_original630_selected300.py"],p["copy_original631_selected301.py"]);
for(const[n,d]of Object.entries(ed.files))inverse(n,d,p["evidence/"+{"run_new_targets.py":"original_run_new_targets.py.txt","restore_runtime36.py":"original_restore_runtime36.py.txt","workflow.template.yml.txt":"original_workflow.yml.txt"}[n]],c[n]);
for(const[n,r]of Object.entries(ed.unchanged_execution_files))ck("unchanged execution:"+n,pin(c[n],r));
ck("native resource record literal",JSON.stringify(plan.resources)===JSON.stringify(old.resources));
const wf=c["workflow.template.yml.txt"],branch="ci/ffba-two-late-zero-repair632-20261223";
ck("only branch/attempt1",wf.includes("      - "+branch+"\n")&&wf.includes("github.ref == 'refs/heads/"+branch+"' && github.run_attempt == 1"));
ck("manifest anchored",wf.includes("--manifest-sha "+H.sha256(c["controls_manifest.json"])));
ck("sole exact ZIP exclusion",wf.split("\n").filter(l=>l.trimStart().startsWith("!")).length===1&&wf.includes("!$"+"{{ runner.temp }}/p196_native632_original631_copy301/P196_Original631_52021080606.zip"));
const inventory=j(c["inherited64_workflow_inventory.json"]);ck("64 actual workflows",A.length===64&&inventory.files.length===64&&W.length===64);
for(const r of inventory.files){const a=A.find(x=>x.path===r.path),w=W.find(x=>x.path===r.path);ck("actual workflow:"+r.path,!!a&&r.git_blob===a.sha&&r.bytes===a.size);ck("adopted complete workflow body:"+r.path,!!w&&H.gitBlobOfText(w.text,H.utf8)===r.git_blob&&H.utf8(w.text).length===r.bytes);}
ck("631 present;632 absent",A.some(x=>x.path.endsWith("ffba-two-zero-following-native631.yml"))&&!A.some(x=>x.path.endsWith("native632.yml")));
ck("no accepted proof replay",plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.accepted_compile_or_checker_targets.length===0);
return{status:C.every(x=>x.pass)?"PASS_STATIC_CURRENT_PEER_AND_ACTUAL_CANDIDATE_STILL_REQUIRED":"FAIL",checks:C.length,failures:C.filter(x=>!x.pass),details:C};}
