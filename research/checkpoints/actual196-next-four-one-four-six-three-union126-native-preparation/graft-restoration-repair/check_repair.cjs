"use strict";
function checkRepair(texts,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),json=n=>JSON.parse(texts[n]);
 const prefix="research/checkpoints/actual196-next-four-one-four-six-three-union126-native-preparation",baselinePrefix="research/checkpoints/actual196-next-one-one-five-thirteen-nine-union126-native-preparation";
 const bindings=json("bindings"),contract=json("contract"),scope=json("scope"),before=json("parent-tree"),after=json("current-tree"),baseline=json("baseline-tree"),cm=json("current-meta"),pm=json("parent-meta"),bm=json("baseline-meta");
 const blobMap=t=>new Map(t.tree.filter(e=>e.type==="blob").map(e=>[e.path,e])),allMap=t=>new Map(t.tree.map(e=>[e.path,e]));
 const b=blobMap(before),a=blobMap(after),d=blobMap(baseline),aa=allMap(after),bb=allMap(before),dd=allMap(baseline);
 ck("actual repaired commit",cm.sha==="ccb847ce3b0932967f6092c970d0cb75a7d99791"&&cm.tree.sha==="dbbdddc55b153ddecf9d1b4be0d921ce82e4c507");
 ck("sole actual retired parent",cm.parents.length===1&&cm.parents[0].sha===pm.sha&&pm.sha==="f7e7adbcc169898febcabea27c2afd03f15290b1");
 ck("actual baseline d06",bm.sha==="d06c3647d214c0af59e5f964caf565d65fc5d440"&&bm.tree.sha==="3cc569804e2ec7f42f9df57fe6cec06b58e1c2f2");
 for(const [tag,meta,list,parts] of [["baseline",bm,baseline,baselinePrefix.split("/")],["parent",pm,before,prefix.split("/")],["current",cm,after,prefix.split("/")]]){
  const levels=[json(tag+"-level0"),json(tag+"-level1"),json(tag+"-level2")];
  ck(tag+" actual root tree binding",levels[0].sha===meta.tree.sha);
  for(let i=0;i<3;i++){const leaf=levels[i].tree.find(e=>e.path===parts[i]),target=i<2?levels[i+1].sha:list.sha;ck(tag+" exact prefix link "+parts[i],!!leaf&&leaf.type==="tree"&&leaf.mode==="040000"&&leaf.sha===target);}
  ck(tag+" complete untruncated preparation metadata",list.truncated===false&&list.tree.every(e=>typeof e.path==="string"&&/^[0-9a-f]{40}$/.test(e.sha)));
 }
 for(let i=0;i<3;i++){
  const x=json("parent-level"+i),y=json("current-level"+i),selected=prefix.split("/")[i],norm=t=>t.tree.filter(e=>e.path!==selected);
  ck("unchanged sibling Git trees at prefix depth"+i,eq(norm(x),norm(y)));
 }
 ck("exact original111 binding schema",bindings.schema==="p196-r95-affine-nine-consumers-original-git-bindings-v1"&&bindings.original_payload_downloads===0&&bindings.grafts.length===111);
 ck("unique safe physical paths",new Set(bindings.grafts.map(g=>g.path)).size===111&&bindings.grafts.every(g=>!g.path.startsWith("/")&&!g.path.split("/").some(s=>s==="."||s==="..")&&!g.path.includes("\\")));
 const same=(e,g)=>!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===g.git_blob&&e.size===g.bytes;
 const rows=bindings.grafts.map(g=>{
  ck(g.path+" accepted baseline Git identity",same(d.get(g.path),g));
  ck(g.path+" current physical Git identity",same(a.get(g.path),g));
  return {path:g.path,bytes:g.bytes,git_blob:g.git_blob,sha256:g.sha256,origin_commit:g.origin_commit,origin_path:g.origin_path,baseline_matched:same(d.get(g.path),g),before_present:b.has(g.path),before_matched:same(b.get(g.path),g),current_matched:same(a.get(g.path),g)};
 });
 const missing=rows.filter(r=>!r.before_present);
 ck("regression before-state has exactly3 present108 absent",missing.length===108&&rows.filter(r=>r.before_present&&r.before_matched).length===3);
 ck("before-state has no wrong-identity existing graft",rows.every(r=>!r.before_present||r.before_matched));
 ck("missing set equals107 original members plus one tar",missing.filter(r=>r.path.startsWith("original-members/")).length===107&&missing.filter(r=>r.path==="original92-actual-evidence.tar.gz").length===1);
 const added=[...a.keys()].filter(p=>!b.has(p)).sort(),removed=[...b.keys()].filter(p=>!a.has(p)),modified=[...b.keys()].filter(p=>a.has(p)&&!eq(b.get(p),a.get(p)));
 ck("exact108 added physical leaves",eq(added,missing.map(r=>r.path).sort()));
 ck("zero removed prior leaves",removed.length===0);
 ck("every prior661 file leaf remains literal",b.size===661&&modified.length===0);
 ck("exact current769 file leaves",a.size===769);
 ck("literal107-member subtree linked",aa.get("original-members")?.sha==="62b1b5611cee8407d8cb129424e0f6cb4cfefdfc"&&aa.get("original-members")?.sha===dd.get("original-members")?.sha&&!bb.has("original-members"));
 ck("literal original92 tar blob linked",a.get("original92-actual-evidence.tar.gz")?.sha==="1f70556031ef5f7113c9a85e8c8b6829f9af1c4f"&&a.get("original92-actual-evidence.tar.gz")?.size===5577941);
 ck("all107 member leaves match baseline tree",eq(baseline.tree.filter(e=>e.path.startsWith("original-members/")),after.tree.filter(e=>e.path.startsWith("original-members/"))));
 ck("newly present byte total11449485",missing.reduce((n,r)=>n+r.bytes,0)===11449485);
 ck("five existing olean identities only",missing.filter(r=>r.path.endsWith(".olean")).length===5);
 ck("unchanged77-role contract",Object.keys(contract.roles).length===77);
 const roleRows=[];
 for(const [role,p] of Object.entries(contract.roles)){const path=p.path.slice(prefix.length+1),leaf=a.get(path);ck(role+" literal current role leaf",p.path.startsWith(prefix+"/")&&same(leaf,p)&&eq(leaf,b.get(path)));roleRows.push({role,path,bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256,match:same(leaf,p)});}
 for(const [alias,path] of [["bindings","ORIGINAL_GIT_BINDINGS.json"],["contract","CONTROL_REVIEW_CONTRACT.json"],["scope","scope.json"],["controller","prepare_next_history_gate.py"]]){
  const p=H(texts[alias]),leaf=a.get(path);ck(alias+" complete held ordinary bytes",leaf?.sha===p.git_blob&&leaf?.size===p.bytes);
 }
 ck("complete controller unchanged211002",H(texts.controller).bytes===211002&&H(texts.controller).git_blob==="9eebd5f85535f4970036865db930ebf1fb52d963");
 ck("physical file guard not weakened",texts.controller.includes('assert path.is_file() and path.stat().st_size==item["bytes"]')&&texts.controller.includes('assert git("rev-parse","HEAD:"+str(path.relative_to(ROOT))).decode().strip()==item["git_blob"]')&&texts.controller.includes('if item["sha256"] is not None:\n            check(path,item["sha256"],item["bytes"])'));
 const cacheBefore=before.tree.filter(e=>e.path.startsWith("origin-cache/")),cacheAfter=after.tree.filter(e=>e.path.startsWith("origin-cache/"));
 ck("entire origin-cache subtree literal",cacheBefore.length>0&&eq(cacheBefore,cacheAfter));
 ck("529 origin-cache leaves remain actual",cacheAfter.filter(e=>e.type==="blob").length===529);
 ck("selected126 union unchanged",a.get("PROVIDER_UNION126.json")?.sha==="6b96166978f4d94df5f56612a9cf4471d9af79db");
 ck("current full source audit and genuine files unchanged",before.tree.filter(e=>e.type==="blob"&&/^(?:sources|audits|source-reviews)\//.test(e.path)).every(e=>eq(a.get(e.path),e)));
 ck("frozen source scope is historical9d",scope.status==="FROZEN"&&scope.source_commit==="9d803febb3cec0ece9cabbc2f5b2d4952626a74b"&&contract.reviewed_commit===scope.source_commit);
 ck("four selected targets retained",scope.targets.length===4&&scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===9);
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-next-four-physical-graft-repair-checks-v1",repair_commit:cm.sha,runtime_code_origin:"9d803febb3cec0ece9cabbc2f5b2d4952626a74b",parent:pm.sha,checks_passed:checks.length-failures.length,checks_failed:failures.length,checks,failures,original_binding_rows:rows,role_rows:roleRows,exact_delta:{added,modified,removed},source_program_changes:0,role_changes:0,source_audit_changes:0,original_payload_reads:0,original_requests:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,native_executions:0,accepted_replays:0,ref_mutations:0,workflow_mutations:0,activation_approved:false,qualification:"Metadata-only physical completeness and literal preservation checks. The inherited frozen scope/control fields describe the closed failed run; fresh Root and independent readiness amendments are still required for any future activation."};
}
module.exports={check:checkRepair};
