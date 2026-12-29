return function(I,H,U){
"use strict";
const checks=[],same=(id,a,b)=>checks.push({id,pass:U.eq(a,b),...(U.eq(a,b)?{}:{observed:a,expected:b})}),ck=(id,b)=>checks.push({id,pass:!!b});
const P=JSON.parse(I.composition.raw),SRC=JSON.parse(I.source.raw),PEER=JSON.parse(I.peer.raw),PHY=JSON.parse(I.physical.raw),A=JSON.parse(I.root_actual.raw),CM=JSON.parse(I.commit.raw);
const R=Object.fromEntries(PHY.records.map(r=>[r.path,r])),O=JSON.parse(R["physical/overlay.json"].complete_utf8);
const typed=e=>e?{mode:e.mode,type:e.type??"blob",sha:e.sha??e.git_blob,size:e.type==="tree"?null:(e.size??e.bytes)}:null,ord=a=>a.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0),eset=a=>ord(a.map(e=>({path:e.path,...typed(e)}))),dir=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",bn=p=>p.slice(p.lastIndexOf("/")+1),join=(a,b)=>a?a+"/"+b:b;
same("current complete SOURCE identity",H.pin(I.source.raw),P.source);same("Root complete source review",H.pin(I.peer.raw),P.source_review);same("Root review exact source",PEER.source,P.source);same("Root source decision",PEER.decision,"PASS_COMPLETE_FINITE_SOURCE_ONLY");
same("complete physical source",H.pin(I.physical.raw),PEER.current.physical_source);
for(const r of SRC.records)same("complete current source record "+r.path,H.pin(r.complete_utf8),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
for(const r of PHY.records)same("complete physical record "+r.path,H.pin(r.complete_utf8),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob});
same("Main26-only composition base",P.base,{commit:"0a83631f9a37c766210d1a456b3570ce073e9858",tree:"a34bb2290d2db3641f6de08e8f761dfe32835c3a"});
same("operations unchanged from independently accepted physical SOURCE",P.operations,O.operations);same("five physical operations",P.operations.map(o=>o.operation),["D","A","M","M","M"]);
same("current source preimages same before Main26",O.base,PHY.base);
same("actual commit whole provider",H.pin(I.commit.raw),I.commit.identity);same("genuine actual commit",CM.sha,"165cb7644f71f44442ee4ee873865cae72bef1c1");same("actual tree",CM.tree.sha,"deaf2d756d29a5ac2cc872097273618b3742bdcb");same("sole actual parent",CM.parents.map(p=>p.sha),[P.base.commit]);same("actual composition target",P.computed_tree,CM.tree.sha);
same("Root actual agreement",[A.commit,A.tree,A.ordered_parents],[CM.sha,CM.tree.sha,[P.base.commit]]);same("Root current source",A.source,P.source);same("Root source review",A.source_review,P.source_review);
const nodes=new Map(),cache=new Map();
same("six fresh actual directories",I.fresh.length,6);
for(const f of I.fresh){const d=JSON.parse(f.raw),p=P.raw_node_pairs.find(p=>p.path===f.path);same("whole actual provider "+f.path,H.pin(f.raw),f.identity);ck("complete nonrecursive provider "+f.path,d.truncated===false&&d.tree.every(e=>!e.path.includes("/")));same("actual raw hash "+f.path,U.treeHash(d.tree),d.sha);same("expected actual hash "+f.path,d.sha,p.after_sha);same("full actual typed set "+f.path,eset(d.tree),eset(p.after_entries));same("full before raw hash "+f.path,U.treeHash(p.before_entries),p.before_sha);nodes.set(p.path,{pair:p,sha:d.sha,entries:d.tree});cache.set(d.sha,d.tree);}
function resolve(path){let sha=CM.tree.sha;for(const [i,n]of path.split("/").entries()){const es=cache.get(sha),e=es?.find(e=>e.path===n);if(!e)return null;if(i===path.split("/").length-1)return typed(e);if(e.type!=="tree")return {error:"nondirectory"};sha=e.sha;}return null;}
const paths=[];
for(const o of P.operations){const actual=resolve(o.path);same("actual full typed path "+o.path,actual,typed(o.after));paths.push({path:o.path,before:typed(o.before),after:actual});}
const terms=[],boundaries=[];
for(const p of P.raw_node_pairs){const b=new Map(p.before_entries.map(e=>[e.path,e])),a=new Map(nodes.get(p.path).entries.map(e=>[e.path,e]));
for(const n of [...new Set([...b.keys(),...a.keys()])].sort()){const be=b.get(n),ae=a.get(n),path=join(p.path,n);if(U.eq(typed(be),typed(ae))){boundaries.push({path,entry:typed(be)});continue;}if(be?.type==="tree"||ae?.type==="tree"){const sub=nodes.get(path);ck("changed directory closure "+path,!!sub);if(sub)same("exact child edges "+path,[be?.sha??null,ae?.sha??null],[sub.pair.before_sha,sub.pair.after_sha]);}else terms.push({path,before:typed(be),after:typed(ae)});}}
same("whole actual leaf difference",ord(terms),ord(paths));same("44 unchanged immediate boundaries",boundaries.length,44);
const restored=new Map();
for(const p of P.raw_node_pairs.slice().sort((a,b)=>b.path.split("/").length-a.path.split("/").length||b.path.length-a.path.length)){
 const m=new Map(nodes.get(p.path).entries.map(e=>[e.path,e]));
 for(const o of P.operations.filter(o=>dir(o.path)===p.path)){same("inverse leaf preimage "+o.path,typed(m.get(bn(o.path))),typed(o.after));if(o.before)m.set(bn(o.path),{path:bn(o.path),...typed(o.before)});else m.delete(bn(o.path));}
 for(const child of P.raw_node_pairs.filter(q=>q.path&&dir(q.path)===p.path))m.set(bn(child.path),{path:bn(child.path),mode:"040000",type:"tree",sha:restored.get(child.path),size:null});
 const es=[...m.values()];same("whole actual inverse entries "+p.path,eset(es),eset(p.before_entries));same("whole actual inverse raw hash "+p.path,U.treeHash(es),p.before_sha);restored.set(p.path,U.treeHash(es));
}
same("whole inverse restores accepted Main26",restored.get(""),P.base.tree);
const actualRoot=nodes.get("").entries,beforeRoot=nodes.get("").pair.before_entries;
for(const e of beforeRoot.filter(e=>e.path!=="research"))same("unchanged nonresearch root "+e.path,typed(actualRoot.find(a=>a.path===e.path)),typed(e));
const currentResearch=nodes.get("research"),beforePrefix=currentResearch.pair.before_entries.find(e=>e.path==="prefixes");
same("Main26 preserved exact generator preimage subtree",beforePrefix.sha,"c83df1106cc52e19a7ee2dec3e36e676478a3c87");
same("whole generator body is literally retained",I.bodies[P.operations[1].path].raw,R["originals/generator.py"].complete_utf8);
same("generator before/after exact byte tuple",P.operations[0].before,P.operations[1].after);
const pairs=[["REPORT.md","REPORT.md"],["run.sh","run.sh"],["src/compare_forward_sources.py","compare_forward_sources.py"]];
for(const [dest,name]of pairs){const before=R["originals/"+name],after=R["derived/"+name],path="research/prefixes/forward-invariant-census/"+dest,fresh=I.bodies[path],op=P.operations.find(o=>o.path===path);same("fresh whole after "+path,H.pin(fresh.raw),{bytes:op.after.bytes,git_blob:op.after.git_blob,sha256:op.after.sha256});same("fresh literal SOURCE after "+path,fresh.raw,after.complete_utf8);same("exact one basename source occurrence "+path,before.complete_utf8.split("gen_fwd_agent124.py").length-1,1);same("exact one basename replacement "+path,before.complete_utf8.replace("gen_fwd_agent124.py","generate_forward_invariant_census.py"),after.complete_utf8);same("whole text inverse "+path,after.complete_utf8.replace("generate_forward_invariant_census.py","gen_fwd_agent124.py"),before.complete_utf8);}
for(const [path,b]of Object.entries(I.bodies)){const o=P.operations.find(o=>o.path===path);same("whole fresh body pin "+path,H.pin(b.raw),{bytes:o.after.bytes,git_blob:o.after.git_blob,sha256:o.after.sha256});}
same("old generator absent",resolve(P.operations[0].path),null);same("new generator mode",resolve(P.operations[1].path)?.mode,"100644");same("executable caller mode",resolve("research/prefixes/forward-invariant-census/run.sh")?.mode,"100755");
same("net bytes",P.operations.reduce((s,o)=>s+(o.after?.bytes??0)-(o.before?.bytes??0),0),51);same("net file count",P.operations.filter(o=>o.operation==="A").length-P.operations.filter(o=>o.operation==="D").length,0);same("derived only file count",P.derived_files,37725);same("no actual Python/native claim",[A.python,A.native],[null,null]);
return {schema:"p196.generator.independent-actual-checks.v1",total:checks.length,failed:checks.filter(x=>!x.pass).length,checks,failures:checks.filter(x=>!x.pass),commit:CM.sha,tree:CM.tree.sha,parent:P.base.commit,paths,boundaries,whole_inverse_root:restored.get(""),fresh_providers:7,fresh_whole_body_reads:4,net_bytes:51,net_files:0,derived_files:37725,python:null,native:null,final_map_admission:null,final_fit:null};
}