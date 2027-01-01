return function check(H,T,INPUTraw,R) {
"use strict";
const I=JSON.parse(INPUTraw),checks=[];
function canon(v){if(Array.isArray(v))return v.map(canon);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])]));return v;}
function eq(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function ok(label,value){checks.push({label,pass:value===true});if(value!==true)throw Error("CHECK: "+label);}
function pin(s){return H.pin(s);}
function J(role){return JSON.parse(R[role]);}
const TARGET={commit:"09ba20ed4e311a3aff58ee99c63c56d46b18230f",tree:"4786488432d04cc2d9b09577772a367b4ee2fea9",lean_tree:"5fa6e4f639ddea7b55ff360eb034c0b1af605d3f"};
const CI={commit:"b9f861b86a8625c355ff60617d9355d11c6d7a84",tree:"1d607e4332f4d2e42ba258e22ed6c8e32730116f",files:837};
ok("fixed input schema",I.schema==="p196.public-full.common03-fresh-measurement-checker-input.v1");
ok("whole finite role domain",eq(Object.keys(R).sort(),I.inputs.map(r=>r.role).sort()));
for(const row of I.inputs)ok("whole input "+row.role,typeof R[row.role]==="string"&&eq(pin(R[row.role]),row.identity));
ok("fixed target",eq(I.target,TARGET));ok("fixed current CI",eq(I.ci_before,CI));
const B=new Function(R.builder)()(H,R);
ok("exact deterministic builder output",eq(pin(JSON.stringify(B,null,2)+"\n"),I.expected_build));
ok("five submitted whole pairs",eq(JSON.parse(R.pairs).pairs,B.pairs));
ok("complete current map",R["measurement-current-map"]===B.measurement_map);
ok("complete measurement source",R["measurement-core-source"]===B.measurement_source);
const byPath=Object.fromEntries(B.pairs.map(p=>[p.path,p]));
ok("distinct exact five modifications",B.pairs.length===5&&Object.keys(byPath).length===5&&eq(B.counts,{added:0,modified:5,deleted:0,old_files:837,new_files:837,all_other_files_literal:832}));
for(const pair of B.pairs){
 ok("whole pair before "+pair.path,eq(pin(pair.complete_before),pair.before));
 ok("whole pair after "+pair.path,eq(pin(pair.complete_after),pair.after));
 ok("ordinary modified file "+pair.path,pair.mode==="100644"&&pair.type==="blob"&&pair.spans.length>0);
 let raw=pair.complete_before;
 for(const s of pair.spans){
  ok("sequential before join "+pair.path+" "+s.label,eq(pin(raw),s.before_whole)&&raw.slice(s.offset_utf16,s.offset_utf16+s.before.length)===s.before&&pin(raw.slice(0,s.offset_utf16)).bytes===s.offset_utf8);
  raw=raw.slice(0,s.offset_utf16)+s.after+raw.slice(s.offset_utf16+s.before.length);
  ok("sequential after join "+pair.path+" "+s.label,eq(pin(raw),s.after_whole));
 }
 ok("whole forward "+pair.path,raw===pair.complete_after);
 for(const s of [...pair.spans].reverse())raw=raw.slice(0,s.offset_utf16)+s.before+raw.slice(s.offset_utf16+s.after.length);
 ok("whole inverse "+pair.path,raw===pair.complete_before);
}
const path=".github/public-p196-full-domain-measure/";
const q=".github/public-p196-full-domain-custody/";
const m=JSON.parse(byPath[path+"measurement.json"].complete_after),oldm=J("measurement-config");
ok("measurement exact target and unchanged counts",eq(m.snapshot,TARGET)&&eq(m.expected_counts,oldm.expected_counts)&&eq(m.expected_counts,{expected_input_files:8228,expected_lean_files:8218,expected_modules:7525,expected_registry_fragments:688}));
const mrestore=JSON.parse(JSON.stringify(m));mrestore.snapshot=oldm.snapshot;mrestore.current_source_join=oldm.current_source_join;
ok("only two logical measurement fields",eq(mrestore,oldm));
const observation=J("target-observation");
ok("current source evidence join",eq(m.current_source_join.input,observation.source_input)&&eq(m.current_source_join.checker,observation.source_checker)&&eq(m.current_source_join.result,observation.source_result)&&eq(m.current_source_join.actual_target_observation,pin(R["target-observation"])));
const entry=byPath[path+"measure_public_domain.py"];
ok("entry only literal pin assignment",entry.spans.length===1&&entry.spans[0].label==="MEASUREMENT_PIN"&&entry.complete_after.replace(entry.spans[0].after,entry.spans[0].before)===entry.complete_before);
ok("no native phases added to entry",!/\bruntime\.(prepare|preflight|compile|finalize|restore)\(/.test(entry.complete_after));
for(const literal of ["runtime.fixtures()","runtime.inputs()","D.P.plan(","D.S.plan(","and runtime.call_evidence()=={}","MAX_OUTPUT_BYTES = 16777216","MAX_TOTAL_OUTPUT_BYTES = 67108864","PART_BYTES = 262144","signal.alarm(900)","C.limits(cpu=1200,address=8589934592)()"])
 ok("literal source-only guard "+literal,entry.complete_after.includes(literal));
const custody=JSON.parse(byPath[q+"custody.json"].complete_after),oldc=J("custody-config");
const crestore=JSON.parse(JSON.stringify(custody));
for(const k of ["snapshot","measurement_source","measurement_file_map","measurement_files"])crestore[k]=oldc[k];
ok("only four logical custody fields",eq(crestore,oldc));
ok("current custody target",eq(custody.snapshot,TARGET));
ok("custody whole current source and map",eq(custody.measurement_source,pin(B.measurement_source))&&eq(custody.measurement_file_map,pin(B.measurement_map)));
ok("all custody limits literal",eq(custody.limits,oldc.limits));
ok("archival Git-only bridge literal",eq(custody.bridge,oldc.bridge)&&custody.bridge.identity.git_blob==="623ea21ce372b1cd25723214acbcc129bd2759e2");
ok("no prior original artifact or product selection",custody.original_native_product_ZIP_requests===0&&custody.original_artifact_endpoint_requests===0&&custody.remote_ref_writes===0&&custody.native_acceptance===false);
const pub=byPath[q+"publish_measurement.py"];
ok("publisher only literal config pin",pub.spans.length===1&&pub.spans[0].label==="CONFIG_PIN"&&pub.complete_after.replace(pub.spans[0].after,pub.spans[0].before)===pub.complete_before);
for(const literal of ['J["same_run_ZIP_requests"]','all_regular_member_CRCs_read','validate_custody_cases(','source_encoded(four)==files["current-four-plan.json"]','source_encoded(shared)==files["current-shared-plan.json"]','cfg["snapshot"]'])
 ok("literal custody evidence guard "+literal,pub.complete_after.includes(literal));
const manifest=J("measurement-manifest"),map=JSON.parse(B.measurement_map);
ok("unchanged ten-file inner manifest",Object.keys(manifest.files).length===10&&eq(custody.measurement_files["control_manifest.json"],pin(R["measurement-manifest"])));
for(const [n,id] of Object.entries(manifest.files))ok("literal predecessor control "+n,eq(custody.measurement_files[n],id));
ok("complete thirteen-file current map",map.files.length===13&&eq(Object.fromEntries(map.files.map(r=>[r.path.slice(path.length),r.identity])),custody.measurement_files));
for(const row of map.files)ok("ordinary source file "+row.path,row.mode==="100644"&&row.type==="blob"&&row.path.startsWith(path));
for(const [role,n,count] of [["measurement-test25","test_public_full.py",25],["measurement-test40","test_public_schedule.py",40]]){
 const methods=[...R[role].matchAll(/^    def (test[^ (\n]+)\(self\):/gm)].map(m=>m[1]).sort();
 ok("literal source test pin "+n,eq(pin(R[role]),manifest.files[n]));
 ok("complete named source cases "+n,methods.length===count&&eq(methods,custody.fixture_methods[n]));
}
const methods=[...R["custody-tests"].matchAll(/^    def (test[^ (\n]+)\(self\):/gm)].map(m=>m[1]).sort();
ok("literal twelve custody cases",methods.length===12&&eq(pin(R["custody-tests"]),custody.custody_test_source)&&custody.custody_owned_cases===12);
ok("literal measurement driver and predecessor input",eq(pin(R["measurement-driver"]),manifest.files["public_full_verify.py"])&&eq(pin(R["measurement-input"]),manifest.files["public_input.json"]));
const cfg=J("measurement-input");
ok("literal driver bounds",cfg.resource_policy.address_space_bytes===8589934592&&cfg.resource_policy.cpu_seconds_per_native_call===1200&&cfg.resource_policy.wall_seconds_per_native_call===1200&&cfg.resource_policy.lean_threads===1&&cfg.resource_policy.replay_jobs===1);
ok("five unchanged original audit argv domains",cfg.audits.length===5&&cfg.audits.every(a=>Array.isArray(a.command)&&a.command[0]==="lake"&&a.command[1]==="env"&&a.command[2]==="lean")&&cfg.audits[1].command.includes("-j1")&&cfg.audits[2].command.includes("-j1"));
const wf=byPath[".github/workflows/measure-public-p196-current.yml"].complete_after;
const wfMaps=[...wf.matchAll(/^          expected=(\{[^\n]+\})$/gm)].map(x=>JSON.parse(x[1]));
ok("workflow two exact map domains",wfMaps.length===2&&Object.keys(wfMaps[0]).length===13&&Object.keys(wfMaps[1]).length===17);
for(const row of map.files)for(let k=0;k<2;k++)ok("workflow current whole pin "+k+" "+row.path,eq(wfMaps[k][row.path],row.identity));
for(const [name,id] of Object.entries({"immutable_custody_helpers.py":pin(R["custody-helper"]),"publish_measurement.py":pub.after,"custody.json":byPath[q+"custody.json"].after,"test_publish_measurement.py":pin(R["custody-tests"])}))ok("workflow custody pin "+name,eq(wfMaps[1][q+name],id));
ok("workflow only measure and custody jobs",eq([...wf.matchAll(/^  ([a-z0-9_]+):$/gm)].map(x=>x[1]).filter(x=>x==="measure"||x==="custody"),["measure","custody"])&&!wf.includes("verify-public-p196-shared"));
ok("exact target checkout and concurrency",wf.includes("ref: "+TARGET.commit)&&wf.includes("group: p196-full-current-source-"+TARGET.commit)&&!wf.includes(oldm.snapshot.commit));
ok("path trigger remains narrow",wf.includes("      - .github/workflows/measure-public-p196-current.yml\n      - .github/public-p196-full-domain-measure/**\n      - .github/public-p196-full-domain-custody/**"));
ok("job permission and token boundary literal",wf.includes("permissions:\n  contents: read")&&wf.includes("      actions: read\n      contents: write")&&wf.includes("P196_EVIDENCE_TOKEN:")&&(wf.match(/persist-credentials: false/g)||[]).length===3);
ok("case command precedes API-bearing publisher",wf.indexOf("Require twelve local custody cases before API access")<wf.indexOf("Retain same-run source evidence as immutable public blobs"));
ok("whole artifact and failure retention literal",(wf.match(/include-hidden-files: true/g)||[]).length===2&&(wf.match(/overwrite: false/g)||[]).length===2);
for(const role of ["actual-target-root","actual-target-lean","current-tools","current-ci-root","current-ci-github","current-ci-workflows","current-ci-shared"]){
 const p=J(role);ok("whole native provider "+role,p.truncated!==true&&T(H,p.tree).sha===p.sha);
}
const tc=J("actual-target-commit"),tr=J("actual-target-root"),tl=J("actual-target-lean");
ok("fresh actual target commit/root/sole parent",tc.sha===TARGET.commit&&tc.tree.sha===TARGET.tree&&eq(tc.parents.map(p=>p.sha),["07f80453869d3ddc8a6612655add77908eef20e5"]));
ok("fresh actual target Lean",tr.sha===TARGET.tree&&tr.tree.find(e=>e.path==="lean").sha===TARGET.lean_tree&&tl.sha===TARGET.lean_tree);
const tool=J("current-tools");
ok("target tools complete literal tree",tr.tree.find(e=>e.path==="tools").sha===tool.sha);
for(const [name,id] of Object.entries(cfg.native_files)){
 const provider=name.startsWith("tools/")?tool:name.startsWith("lean/")?tl:tr;
 const key=name.startsWith("tools/")?name.slice(6):name.startsWith("lean/")?name.slice(5):name;
 const e=provider.tree.find(e=>e.path===key);
 ok("current target native control "+name,!!e&&e.mode==="100644"&&e.type==="blob"&&e.sha===id.git_blob&&e.size===id.bytes);
}
for(let i=0;i<5;i++){
 const p=J("target-audit-"+i+"-provider"),a=cfg.audits[i];
 ok("fresh whole audit path and bytes "+i,p.encoding==="utf-8"&&eq(pin(p.content),a.identity)&&p.sha===a.identity.git_blob&&p.display_url.includes(TARGET.commit)&&p.display_url.endsWith(a.path));
}
const actual=J("root-actual-two-M");
ok("Root actual target and exact two-M scope",actual.after.commit===TARGET.commit&&actual.after.tree===TARGET.tree&&actual.after.active_Lean===TARGET.lean_tree&&actual.counts.M===2&&actual.counts.A===0&&actual.counts.D===0&&actual.counts.R===0);
for(let i=0;i<2;i++){
 const p=J("target-changed-"+i+"-provider"),op=actual.operations[i];
 ok("fresh repaired path/body "+i,p.encoding==="utf-8"&&p.sha===op.after.git_blob&&pin(p.content).git_blob===op.after.git_blob&&pin(p.content).bytes===op.after.bytes&&p.display_url.includes(TARGET.commit)&&p.display_url.endsWith(op.path));
}
const cic=J("current-ci-commit"),cir=J("current-ci-root"),cig=J("current-ci-github"),ciw=J("current-ci-workflows"),cis=J("current-ci-shared");
ok("fresh current CI commit/root",cic.sha===CI.commit&&cic.tree.sha===CI.tree&&cir.sha===CI.tree);
ok("complete current CI directory joins",cir.tree.find(e=>e.path===".github").sha===cig.sha&&cig.tree.find(e=>e.path==="workflows").sha===ciw.sha&&cig.tree.find(e=>e.path==="public-p196-shared").sha===cis.sha);
ok("existing native workflow remains selected literally",ciw.tree.find(e=>e.path==="verify-public-p196-shared.yml").sha==="66da3bac5a5767cd43617411157ea4d610c41ece");
const P=J("ci-proposal");
ok("computed five-M native proposal and whole inverse",P.status==="COMPUTED_DETACHED_TREE_PROPOSAL_NO_COMMIT_OR_REF_WRITE"&&eq(P.before,CI)&&P.operations.length===5&&P.whole_inverse===CI.tree&&P.actual_commit===null&&P.activation===null);
const dirs={};
for(const row of P.complete_before_native_providers){
 const o=JSON.parse(row.complete_provider);ok("proposal whole before "+row.path,eq(pin(row.complete_provider),row.identity)&&T(H,o.tree).sha===o.sha&&o.truncated!==true);
 dirs[row.path]={before:o.tree,after:o.tree.map(e=>({...e})),sha:o.sha};
}
for(const op of P.operations){
 const pair=byPath[op.path],k=op.path.lastIndexOf("/"),dir=op.path.slice(0,k),name=op.path.slice(k+1),e=dirs[dir].after.find(e=>e.path===name);
 ok("actual selected beforeimage "+op.path,op.operation==="M"&&e.mode===op.before.mode&&e.type===op.before.type&&e.sha===op.before.git_blob&&e.size===op.before.bytes&&eq(op.after,{mode:"100644",type:"blob",git_blob:pair.after.git_blob,bytes:pair.after.bytes}));
 e.sha=op.after.git_blob;e.size=op.after.bytes;e.url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"+e.sha;
}
const order=Object.keys(dirs).sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length||a.localeCompare(b));
for(const path of order){
 const sha=T(H,dirs[path].after).sha,row=P.complete_changed_directories.find(x=>x.path===path);
 ok("complete after native tree "+path,!!row&&row.before_tree===dirs[path].sha&&row.after_tree===sha&&eq(row.complete_after_entries,dirs[path].after));
 if(path){const k=path.lastIndexOf("/"),par=k<0?"":path.slice(0,k),name=path.slice(k+1),e=dirs[par].after.find(e=>e.path===name);e.sha=sha;e.url="https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+sha;}
}
ok("complete proposed root",T(H,dirs[""].after).sha===P.after_tree);
for(const op of P.operations){const k=op.path.lastIndexOf("/"),dir=op.path.slice(0,k),name=op.path.slice(k+1),e=dirs[dir].after.find(e=>e.path===name);e.sha=op.before.git_blob;e.size=op.before.bytes;}
for(const path of order){
 const sha=T(H,dirs[path].after).sha;ok("full native inverse "+path,sha===dirs[path].sha);
 if(path){const k=path.lastIndexOf("/"),par=k<0?"":path.slice(0,k),name=path.slice(k+1);dirs[par].after.find(e=>e.path===name).sha=sha;}
}
ok("new source observations and native outcomes remain pending",B.native_continuation.new_measurement===null&&B.native_continuation.new_native_input===null&&B.native_continuation.cross_run_restore===false&&B.native_continuation.old_products.length===0);
return {
 schema:"p196.public-full.common03-fresh-measurement-source-result.v1",
 status:"PASS_SOURCE_AND_COMPUTED_FIVE_M_TREE_ONLY",
 target:TARGET,ci_before:CI,proposed_tree:P.after_tree,
 checks,condition_count:checks.length,
 exact_build:I.expected_build,exact_five_pairs:pin(R.pairs),
 changed_files:B.files,counts:B.counts,
 preserved:{source_fixture_cases:65,custody_fixture_cases:12,predecessor_measurement_files:11,active_native_workflow:true,all_limits:true,seven_complete_output_domains:true,archival_only_Git_bridge:true},
 pending:{actual_new_measurement:null,actual_65_cases:null,actual_12_custody_cases:null,actual_native_result:null,source_or_product_acceptance:null,activation:null},
 qualification:"This is deterministic whole-source, current-target and computed native-tree verification. No Python, Lean, original Actions acquisition, artifact admission, ref write or current native success was performed by this checker."
};
};