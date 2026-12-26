function validateNative631(M,A,W,H){
const C=[],ck=(id,p)=>C.push({id,pass:!!p}),j=JSON.parse,b=M.binding,p=M.sections.provider.files,c=M.sections.controls.files,pr=M.sections.preparation.files;
const pin=(s,r)=>typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&H.gitBlobOfText(s,H.utf8)===(r.computed_git_blob||r.git_blob||r.source_git_blob);
ck("fixed base",b.candidate.parent==="4f63fe36f617404d5f5a03d9a2604026bf37861e"&&b.candidate.parent_tree==="db51878efb81482b5544b06739df218d621a880d");
for(const r of b.files)ck("author:"+r.section+"/"+r.path,pin(M.sections[r.section].files[r.path],r));
ck("96 bodies5357269B",b.files.length===96&&b.files.reduce((s,r)=>s+r.bytes,0)===5357269&&Object.values(M.sections).reduce((s,x)=>s+Object.keys(x.files).length,0)===96);
ck("exact author binding",JSON.stringify(j(M.binding_text))===JSON.stringify(b)&&pin(M.binding_text,M.binding_identity));
ck("full prior Cap2871",H.sha256(c["adopted_peers/native630_cap_full_review.json"])==="01d8a63a23a04bf455fa2dc61f3cf7e648951ee083f9c4c4b610c93da0a0fdff"&&p["adopted_peers/native630_cap_full_review.json"]===c["adopted_peers/native630_cap_full_review.json"]);
ck("full prior Root1655",H.sha256(c["adopted_peers/native630_root_gate.json"])==="5c600dedcd2b721fc980abf95e8a4b73bdcd6981cfc928ce460086467a13b06b"&&p["adopted_peers/native630_root_gate.json"]===c["adopted_peers/native630_root_gate.json"]);
ck("full repair Root48",H.sha256(c["adopted_peers/target_01_repair_root_peer.json"])==="d3a998b4460d626bcd2f237e67cbf52f0119a2b938a42c7fcb7e40cc37dd976d");
ck("full original Cap287",H.sha256(c["adopted_peers/target_01_prior_cap287.json"])==="6671d8a671518987886842ebdf88227bce017318e26dd9d1135dd6f6ebf3c340");
const core=j(c["core635.json"]),plan=j(c["target_plan.json"]),old=j(p["original630_target_plan.json"]),sel=j(p["selected300_pairs.json"]),prior=j(p["prior_selected294_pairs.json"]),closure=j(c["accepted300_closure.json"]),acc=j(p["original630_acceptance.json"]);
ck("literal core635",c["core635.json"]===p["core635.json"]&&H.sha256(c["core635.json"])==="dc603d29c1ffbc1ed6b1b58c506c2407211d5c5fd5deff440df7693785d7fff2"&&core.pairs.length===635);
ck("literal acceptance635",p["original630_acceptance.json"]===c["adopted_authority/current_native_acceptance.json"]&&H.sha256(p["original630_acceptance.json"])==="1d9119fcd8343983bc4786502e8c47214fc96b5cef16f6dffa62d416546c009b");
ck("fixed18/88/300",plan.targets.length===18&&plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===88&&sel.length===300&&closure.pairs.length===300&&closure.targets.length===18);
ck("literal old8-24 records",JSON.stringify(plan.targets.slice(1))===JSON.stringify(old.targets.slice(7)));
ck("fixed10c4 first",plan.targets[0].source_sha256==="10c46555cb0e037735b9ae74be09dddc336908dd00d76d0043874bb9a22bfb4a");
ck("source total243440B",plan.targets.reduce((s,t)=>s+t.source_bytes,0)===243440);
ck("new6 literal current tuples",JSON.stringify(acc.new_pairs)===JSON.stringify(core.pairs.slice(629))&&JSON.stringify(acc.accepted_ordinals)===JSON.stringify([630,631,632,633,634,635]));
const accepted=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),targets=new Map(plan.targets.map((t,i)=>[t.module,{...t,index:i}])),used=new Set(),seen=new Set();
function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=accepted.get(m);if(a){used.add(m);a.imports.forEach(visit);}else{const t=targets.get(m);if(!t)throw Error("unknown "+m);t.direct_imports.forEach(visit);}}
for(const [i,t]of plan.targets.entries()){const s=c[t.source_file],z=H.inspectLeanSource(s);
ck("source:"+t.module,H.sha256(s)===t.source_sha256&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob&&H.utf8(s).length===t.source_bytes);
ck("imports/audits:"+t.module,JSON.stringify(z.imports)===JSON.stringify(t.direct_imports)&&JSON.stringify(z.audits)===JSON.stringify(t.expected_audits));
ck("new ordered target:"+t.module,!accepted.has(t.module)&&t.direct_imports.every(m=>!m.startsWith("P196.")||accepted.has(m)||(targets.has(m)&&targets.get(m).index<i)));
ck("proof guards:"+t.module,s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000")&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(H.stripLeanCommentsAndStrings(s)));visit(t.module);}
ck("independent accepted closure",used.size===300&&sel.every(r=>used.has(r.module))&&closure.pairs.every(r=>used.has(r.module)));
let prev=0,total=0;const oldBy=new Map(prior.map(r=>[r.module,r])),newBy=new Map(acc.successful_targets.map(r=>[r.module,r]));
for(const r of sel){const a=accepted.get(r.module);ck("tuple:"+r.module,!!a&&r.ordinal===a.ordinal&&r.ordinal>prev&&JSON.stringify(r.imports)===JSON.stringify(a.imports)&&r.source_sha256===a.source_sha256&&r.object_sha256===a.object_sha256);prev=r.ordinal;
for(const k of ["source","object"]){const q=r[k],rel=r.module.replaceAll(".","/")+(k==="source"?".lean":".olean");ck("body:"+r.module+"/"+k,q.relative===rel&&q.archive_suffix==="p196_native630_prefix_ports_remaining/lean/"+rel&&q.full_archive_member===null&&q.mode==="0444"&&q.sha256===r[k+"_sha256"]);total+=q.bytes;}
const o=oldBy.get(r.module);if(o)ck("literal prior294:"+r.module,r.provenance==="ORIGINAL630_SELECTED294_INPUT"&&["source","object"].every(k=>["relative","bytes","sha256","mode"].every(v=>r[k][v]===o[k][v])));else{const n=newBy.get(r.module),t=old.targets.find(x=>x.module===r.module);ck("new original630 prefix:"+r.module,!!n&&!!t&&r.ordinal===629+n.position&&r.provenance==="ORIGINAL630_ACCEPTED_PREFIX_TARGET"&&r.source.bytes===t.source_bytes&&r.source.sha256===t.source_sha256&&r.object.bytes===n.object_bytes&&r.object.sha256===n.object_sha256);}}
ck("exact selected bytes",total===202850250&&total+560416578===763266828&&prior.length===294&&newBy.size===6);
const pd=j(p["source_delta.json"]),ed=j(pr["execution_delta.json"]);
function inverse(name,d,before,after){ck(name+" old",pin(before,d.before));ck(name+" new",pin(after,d.after));const a=before.split(/(?<=\n)/),z=after.split(/(?<=\n)/);for(const e of d.edits){ck(name+" line"+e.line,a[e.line-1]===e.before&&z[e.line-1]===e.after);a[e.line-1]=e.after;z[e.line-1]=e.before;}ck(name+" whole inverse",a.join("")===after&&z.join("")===before);}
inverse("provider",pd.line_inverse,p["history/copy_original629_selected294.py"],p["copy_original630_selected300.py"]);
for(const[n,d]of Object.entries(ed.files))inverse(n,d,p["evidence/"+{"run_new_targets.py":"original_run_new_targets.py.txt","restore_runtime36.py":"original_restore_runtime36.py.txt","workflow.template.yml.txt":"original_workflow.yml.txt"}[n]],c[n]);
for(const[n,r]of Object.entries(ed.unchanged_execution_files))ck("unchanged execution:"+n,pin(c[n],r));
ck("native resource record literal",JSON.stringify(plan.resources)===JSON.stringify(old.resources));
const wf=c["workflow.template.yml.txt"],branch="ci/ffba-two-zero-following-repair631-20261223";
ck("only branch/attempt1",wf.includes("      - "+branch+"\n")&&wf.includes("github.ref == 'refs/heads/"+branch+"' && github.run_attempt == 1"));
ck("manifest anchored",wf.includes("--manifest-sha "+H.sha256(c["controls_manifest.json"])));
ck("sole exact ZIP exclusion",wf.split("\n").filter(l=>l.trimStart().startsWith("!")).length===1&&wf.includes("!$"+"{{ runner.temp }}/p196_native631_original630_copy300/P196_Original630_52016707711.zip"));
const inventory=j(c["inherited63_workflow_inventory.json"]);ck("63 actual workflows",A.length===63&&inventory.files.length===63&&W.length===63);
for(const r of inventory.files){const a=A.find(x=>x.path===r.path),w=W.find(x=>x.path===r.path);ck("actual workflow:"+r.path,!!a&&r.git_blob===a.sha&&r.bytes===a.size);ck("adopted complete workflow body:"+r.path,!!w&&H.gitBlobOfText(w.text,H.utf8)===r.git_blob&&H.utf8(w.text).length===r.bytes);}
ck("630 present;631 absent",A.some(x=>x.path.endsWith("ffba-prefix-ports-native630.yml"))&&!A.some(x=>x.path.endsWith("native631.yml")));
ck("no accepted proof replay",plan.acceptance.recompile_accepted===false&&plan.acceptance.replay_accepted===false&&plan.acceptance.accepted_compile_or_checker_targets.length===0);
return{status:C.every(x=>x.pass)?"PASS_STATIC_CURRENT_PEER_AND_ACTUAL_CANDIDATE_STILL_REQUIRED":"FAIL",checks:C.length,failures:C.filter(x=>!x.pass),details:C};}

