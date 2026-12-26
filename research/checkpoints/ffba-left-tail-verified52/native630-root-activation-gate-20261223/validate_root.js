function validateNative630(M,Cap,actual,H){
const C=[],ck=(id,p)=>C.push({id,pass:!!p}),j=JSON.parse,b=M.binding,p=M.sections.provider.files,c=M.sections.controls.files;
const pin=(s,r)=>typeof s==="string"&&H.utf8(s).length===r.bytes&&H.sha256(s)===r.sha256&&H.gitBlobOfText(s,H.utf8)===(r.computed_git_blob||r.git_blob||r.source_git_blob);
ck("fixed base",b.candidate.parent==="9f4df081973112834df014ea3e84cd6cff86c93b"&&b.candidate.parent_tree==="cfd7e14fd520c5c6e2ef6130d00487568172e91c");
for(const r of b.files)ck("author:"+r.section+"/"+r.path,pin(M.sections[r.section].files[r.path],r));
ck("104 bodies4360674B",b.files.length===104&&b.files.reduce((s,r)=>s+r.bytes,0)===4360674);
ck("exact author binding",JSON.stringify(j(M.binding_text))===JSON.stringify(b)&&pin(M.binding_text,M.binding_identity));
for(const r of j(Cap.files["LOCAL_BINDING.json"]).files)ck("Cap peer:"+r.path,pin(Cap.files[r.path],r));
ck("full Cap2871",H.sha256(Cap.files["review.json"])==="01d8a63a23a04bf455fa2dc61f3cf7e648951ee083f9c4c4b610c93da0a0fdff");
ck("full repair225",H.sha256(c["adopted_peers/target_01_repair_cap_peer.json"])==="21c7de077160b97cc533872f2c8dcc6063a207be8cc79b481872760add23697b");
ck("full old Root877",H.sha256(c["adopted_peers/native629_root_gate.json"])==="aa8d1a21aca21b7af0478158c1bc87c890ee4e15aedf1d9557eb1206eefb567b");
const core=j(c["core629.json"]),plan=j(c["target_plan.json"]),old=j(p["original629_target_plan.json"]),sel=j(p["selected294_pairs.json"]),prior=j(p["prior_selected293_pairs.json"]),closure=j(c["accepted294_closure.json"]);
ck("literal core629",c["core629.json"]===p["core629.json"]&&H.sha256(c["core629.json"])==="dbc909ad0df2efbc1059d4d2913b7ce024f9a28577a306bca75aa0582b5e37b9"&&core.pairs.length===629);
ck("fixed24/103/294",plan.targets.length===24&&plan.targets.reduce((s,t)=>s+t.expected_audits.length,0)===103&&sel.length===294&&closure.pairs.length===294);
ck("literal old3-25 records",JSON.stringify(plan.targets.slice(1))===JSON.stringify(old.targets.slice(2)));
ck("fixed f72e first",plan.targets[0].source_sha256==="f72e0e830b675e129673ab4361d2d6c4de749b1a7f0e60c31b268c46e9bb4769");
const accepted=new Map(core.pairs.map((x,i)=>[x.module,{...x,ordinal:i+1}])),targets=new Map(plan.targets.map((t,i)=>[t.module,{...t,index:i}])),used=new Set(),seen=new Set();
function visit(m){if(!m.startsWith("P196.")||seen.has(m))return;seen.add(m);const a=accepted.get(m);if(a){used.add(m);a.imports.forEach(visit);}else{const t=targets.get(m);if(!t)throw Error("unknown "+m);t.direct_imports.forEach(visit);}}
for(const [i,t] of plan.targets.entries()){
 const s=c[t.source_file],z=H.inspectLeanSource(s);
 ck("source:"+t.module,H.sha256(s)===t.source_sha256&&H.gitBlobOfText(s,H.utf8)===t.source_git_blob&&H.utf8(s).length===t.source_bytes);
 ck("imports/audits:"+t.module,JSON.stringify(z.imports)===JSON.stringify(t.direct_imports)&&JSON.stringify(z.audits)===JSON.stringify(t.expected_audits));
 ck("new ordered target:"+t.module,!accepted.has(t.module)&&t.direct_imports.every(m=>!m.startsWith("P196.")||accepted.has(m)||(targets.has(m)&&targets.get(m).index<i)));
 ck("proof guards:"+t.module,s.includes("set_option autoImplicit false")&&s.includes("set_option maxHeartbeats 4000000")&&!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(H.stripLeanCommentsAndStrings(s)));visit(t.module);
}
ck("independent accepted closure",used.size===294&&sel.every(r=>used.has(r.module))&&closure.pairs.every(r=>used.has(r.module)));
let prev=0,total=0;const oldBy=new Map(prior.map(r=>[r.module,r]));
for(const r of sel){const a=accepted.get(r.module);ck("tuple:"+r.module,r.ordinal===a.ordinal&&r.ordinal>prev&&JSON.stringify(r.imports)===JSON.stringify(a.imports)&&r.source_sha256===a.source_sha256&&r.object_sha256===a.object_sha256);prev=r.ordinal;
 for(const k of ["source","object"]){const q=r[k],rel=r.module.replaceAll(".","/")+(k==="source"?".lean":".olean");ck("body:"+r.module+"/"+k,q.relative===rel&&q.archive_suffix==="p196_native629_triple_sources_remaining/lean/"+rel&&q.full_archive_member===null&&q.mode==="0444"&&q.sha256===r[k+"_sha256"]);total+=q.bytes;}
 const o=oldBy.get(r.module);if(o)ck("literal prior293:"+r.module,["source","object"].every(k=>["relative","bytes","sha256","mode"].every(v=>r[k][v]===o[k][v])));else ck("only new629",r.ordinal===629&&r.module===old.targets[0].module&&r.source.bytes===15796&&r.object.bytes===4519976);
}
ck("exact selected bytes",total===189866654&&total+560416578===750283232&&prior.length===293);
const pd=j(p["source_delta.json"]),ed=j(M.sections.preparation.files["execution_delta.json"]);
function inverse(name,d,before,after){ck(name+" old",pin(before,d.before));ck(name+" new",pin(after,d.after));const a=before.split(/(?<=\n)/),z=after.split(/(?<=\n)/);for(const e of d.edits){ck(name+" line"+e.line,a[e.line-1]===e.before&&z[e.line-1]===e.after);a[e.line-1]=e.after;z[e.line-1]=e.before;}ck(name+" whole inverse",a.join("")===after&&z.join("")===before);}
inverse("provider",pd.line_inverse,p["history/copy_original628_selected293.py"],p["copy_original629_selected294.py"]);
for(const [n,d] of Object.entries(ed.files))inverse(n,d,p["evidence/"+{"run_new_targets.py":"original_run_new_targets.py.txt","restore_runtime36.py":"original_restore_runtime36.py.txt","workflow.template.yml.txt":"original_workflow.yml.txt"}[n]],c[n]);
for(const [n,r] of Object.entries(ed.unchanged_execution_files))ck("unchanged execution:"+n,pin(c[n],r));
ck("native resource record literal",JSON.stringify(plan.resources)===JSON.stringify(old.resources));
const wf=c["workflow.template.yml.txt"],branch="ci/ffba-prefix-ports-repair630-20261223";
ck("only branch/attempt1",wf.includes("      - "+branch+"\n")&&wf.includes("github.ref == 'refs/heads/"+branch+"' && github.run_attempt == 1"));
ck("manifest anchored",wf.includes("--manifest-sha "+H.sha256(c["controls_manifest.json"])));
ck("sole exact ZIP exclusion",wf.split("\n").filter(l=>l.trimStart().startsWith("!")).length===1&&wf.includes("!$"+"{{ runner.temp }}/p196_native630_original629_copy294/P196_Original629_52011750824.zip"));
const inventory=j(c["inherited62_workflow_inventory.json"]);ck("62 live workflows",actual.length===62&&inventory.files.length===62);
for(const r of inventory.files){const a=actual.find(x=>x.path===r.path);ck("live workflow:"+r.path,!!a&&r.git_blob===a.sha&&r.bytes===a.bytes);}
ck("629 present;628/630 absent",actual.some(x=>x.path.endsWith("ffba-triple-sources-native629.yml"))&&!actual.some(x=>/native628|native630/.test(x.path)));
return{status:C.every(x=>x.pass)?"PASS":"FAIL",checks:C.length,failures:C.filter(x=>!x.pass),details:C};
}
