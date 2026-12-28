(function(I,G){
const C=[],ck=(id,p)=>C.push({id,pass:!!p}),str=x=>JSON.stringify(x),same=(a,b)=>str(a)===str(b),pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.sha256===b.sha256&&a.bytes===b.bytes;
const text={},pins={};for(const [r,v]of Object.entries(I.roles)){text[r]=v.text;pins[r]=G.textPin(v.text);for(const k of ["git_blob","sha256","bytes"])ck("input."+r+"."+k,pins[r][k]===v.pin[k]);}
const p=r=>JSON.parse(text[r]),fresh=p("fresh"),plan=p("prediction"),treeCfg=p("treeConfig"),cfg=p("config"),packet=p("packet"),manifest=p("authorManifest"),primary=p("primaryManifest"),author=p("authorReport"),custody=p("authorCustody"),handoff=p("authorHandoff"),audit=p("authorActualAudit"),actualCfg=p("authorActualConfig"),recovery=p("readbackRecovery");
const SUBJECT="d3415d948f5f55c6100414e54fbcc782bbc5ebef",TREE="9771cc37d1aedafe4b3a834c4abbe5cf05453de5",PARENT="239e398699dae151000312a86137ad2187ff72de",PTREE="a896dac282bb9f3feb75553cf52e5c8810487ad6";
const core=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norm=es=>es.map(core).sort((a,b)=>a.path.localeCompare(b.path)),par=s=>s.includes("/")?s.slice(0,s.lastIndexOf("/")):"",name=s=>s.slice(s.lastIndexOf("/")+1);
const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,struct=(a,b)=>same(canon(a),canon(b));
ck("subject.exact_commit",fresh.commit.sha===SUBJECT&&fresh.commit.tree.sha===TREE&&fresh.commit.parents.length===1&&fresh.commit.parents[0].sha===PARENT);
ck("subject.fixed_parent",cfg.fixed_parent.commit===PARENT&&cfg.fixed_parent.tree===PTREE&&fresh.parent===PARENT&&fresh.parent_tree===PTREE);
ck("subject.prediction_and_actual",plan.parent===PARENT&&plan.base_tree===PTREE&&plan.predicted_tree===TREE&&audit.candidate===SUBJECT&&audit.tree===TREE&&audit.parent===PARENT);
ck("subject.author_canonical_complete",audit.status==="PASS"&&audit.failures.length===0&&audit.check_count===788&&audit.checks.every(c=>c.pass===true)&&audit.complete_nodes.length===14&&audit.additions.length===94);
ck("subject.actual_config",actualCfg.candidate===SUBJECT&&actualCfg.tree===TREE&&same(actualCfg.entries,treeCfg.entries));
const old={},now={},actualByPath=new Map(fresh.nodes.map(n=>[n.path,n])),plannedByPath=new Map(plan.complete_nodes.map(n=>[n.path,n]));
for(const n of plan.complete_nodes){
 if(n.base_sha){ck("base."+n.path+".canonical_hash",G.treeHash(n.base_entries)===n.base_sha);old[n.base_sha]={tree:n.base_entries};}
 const a=actualByPath.get(n.path);
 ck("tree."+n.path+".complete",a&&a.metadata.truncated===false&&Array.isArray(a.metadata.tree));
 ck("tree."+n.path+".canonical_hash",a&&G.treeHash(a.metadata.tree)===n.expected_sha&&a.canonical_sha===n.expected_sha);
 ck("tree."+n.path+".full_expected_entries",a&&same(norm(a.metadata.tree),norm(n.expected_entries)));
 ck("tree."+n.path+".reported_identity",a&&(n.path===""?a.reported_sha===SUBJECT:a.reported_sha===n.expected_sha));
 ck("tree."+n.path+".exact_selector",a&&a.requested==="https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/"+SUBJECT+(n.path?":"+n.path:""));
 now[n.expected_sha]=a.metadata;
 const authorNode=audit.complete_nodes.find(x=>x.path===n.path);
 ck("tree."+n.path+".author_actual_binding",authorNode&&authorNode.actual_sha===n.expected_sha&&same(norm(authorNode.actual_entries),norm(a.metadata.tree)));
}
Object.assign(now,old);
function resolve(root,path,nodes){
 if(path==="")return{path:"",type:"tree",mode:"040000",sha:root,chain:[]};
 let sha=root,e=null,chain=[];const parts=path.split("/");
 for(let i=0;i<parts.length;i++){const n=nodes[sha];if(!n)throw Error("missing canonical node "+sha+" "+path);e=n.tree.find(x=>x.path===parts[i]);if(!e)return null;chain.push({tree:sha,name:parts[i],mode:e.mode,type:e.type,sha:e.sha});if(i<parts.length-1){if(e.type!=="tree")return null;sha=e.sha;}}
 return{...e,path,chain};
}
const writes=new Map(treeCfg.entries.map(e=>[e.path,e]));
ck("overlay.unique94",writes.size===94&&treeCfg.entries.length===94&&treeCfg.entries.every(e=>e.mode==="100644"&&e.type==="blob"));
ck("overlay.full_configuration",struct(treeCfg.entries,audit.entries)&&struct(treeCfg.entries,plan.entries));
for(const n of plan.complete_nodes){
 const before=resolve(PTREE,n.path,old),a=actualByPath.get(n.path);
 ck("overlay."+n.path+".before_binding",(before?before.sha:null)===n.base_sha);
 const expected=new Map(n.base_entries.map(e=>[e.path,core(e)]));
 for(const w of treeCfg.entries)if(par(w.path)===n.path)expected.set(name(w.path),{...core(w),path:name(w.path)});
 for(const child of plan.complete_nodes)if(child.path&&par(child.path)===n.path)expected.set(name(child.path),{path:name(child.path),mode:"040000",type:"tree",sha:child.expected_sha});
 ck("overlay."+n.path+".complete_additive_equation",same(norm([...expected.values()]),norm(a.metadata.tree)));
 const after=new Map(a.metadata.tree.map(e=>[e.path,e]));
 ck("overlay."+n.path+".no_deletion",n.base_entries.every(e=>after.has(e.path)));
 ck("overlay."+n.path+".old_leaf_preservation",n.base_entries.every(e=>{const path=n.path?n.path+"/"+e.path:e.path;return plannedByPath.has(path)&&e.type==="tree"||same(core(e),core(after.get(e.path)));}));
}
const fullPins={};let total=0;
ck("custody.primary101",manifest.rows.length===101&&manifest.payload_count===101&&new Set(manifest.rows.map(r=>r.pin.git_blob)).size===101);
for(const r of manifest.rows){
 const body=I.corpus[r.pin.git_blob];ck("body."+r.pin.git_blob+".full_text",typeof body==="string"&&r.full_body_read===true);
 if(typeof body!=="string")continue;
 const actual=G.textPin(body);fullPins[actual.git_blob]=actual;total+=actual.bytes;
 for(const k of ["git_blob","sha256","bytes"])ck("body."+r.pin.git_blob+"."+k,actual[k]===r.pin[k]);
}
ck("custody.total6990435",total===6990435&&manifest.total_bytes===total&&manifest.identity_checks===303);
ck("custody.primary92_preserved",primary.payload_count===92&&primary.rows.length===92&&primary.total_bytes===5720239&&primary.rows.every(r=>pinEq(fullPins[r.pin.git_blob],r.pin)));
for(const w of treeCfg.entries){
 const leaf=resolve(TREE,w.path,now);
 ck("file."+w.path+".absent_parent",resolve(PTREE,w.path,old)===null);
 ck("file."+w.path+".mode_type_sha",leaf&&leaf.mode==="100644"&&leaf.type==="blob"&&leaf.sha===w.sha);
 ck("file."+w.path+".exact_size",leaf&&leaf.size===w.bytes);
 ck("file."+w.path+".full_ordinary_body",fullPins[w.sha]&&fullPins[w.sha].bytes===w.bytes);
}
const runtime=packet.current_runtime_paths,physical=[];
ck("physical.two_current_paths",runtime.length===2&&runtime[0]===cfg.control_directory+"/publish_original_artifacts.py"&&runtime[1]===cfg.workflow_path);
for(const [i,path]of runtime.entries()){
 const leaf=resolve(TREE,path,now),expected=i===0?pins.publisher:pins.workflow;
 ck("physical."+i+".body_sha_size",leaf&&leaf.sha===expected.git_blob&&leaf.size===expected.bytes&&leaf.mode==="100644"&&leaf.type==="blob");
 physical.push({path,pin:expected,actual:{sha:leaf.sha,size:leaf.size,mode:leaf.mode,type:leaf.type},chain:leaf.chain});
}
ck("physical.workflow_exact_guard",text.workflow.includes("p.stat().st_size == "+pins.publisher.bytes)&&text.workflow.includes("'"+pins.publisher.sha256+"'"));
ck("physical.workflow_exact_sparse_path",text.workflow.includes("/"+runtime[0])&&text.workflow.includes("python3 "+runtime[0]));
ck("historical.workflow_branch_isolated",text.baselineWorkflow.includes("branches: [research/e8-fourteen-seventh-boundary-carry625-02-first-result-collector01]")&&!text.baselineWorkflow.includes(cfg.branch));
ck("historical.old_workflow_unchanged",resolve(TREE,".github/workflows/research-e8-fourteen-seventh-boundary-carry625-02-first-result-collector01.yml",now).sha===pins.baselineWorkflow.git_blob);
ck("physical.current_branch_and_path",text.workflow.includes("branches: ["+cfg.branch+"]")&&text.workflow.includes(cfg.workflow_path));
const src=I.corpus[cfg.source.source.git_blob],sourceAPI=I.corpus[cfg.source.api.git_blob];
ck("source.pinned_complete_body",pinEq(fullPins[cfg.source.source.git_blob],cfg.source.source)&&typeof sourceAPI==="string");
ck("source.two_explicit_conditional_types",cfg.source.public_endpoints.length===2&&cfg.source.public_endpoints.every(e=>src.includes(e.header)&&pinEq(G.textPin(e.header),e.header_pin)&&e.header.includes("(he : sixthLastLowAtNine k R=0) (hf : sixthLastLowAtTen k R=1)")));
const required=JSON.parse(I.corpus["e83a6ba311e657c931d2c2505651bec0b5b99144"]),map=JSON.parse(I.corpus["a8697c361f4b7792863a24e82b6d6c379ebcf333"]);
ck("source.actual625_required105_counts",Object.keys(map).length===625&&Object.keys(required.records).length===105&&required.count===105&&required.ordered_required_modules.length===105);
for(const [module,record]of Object.entries(required.records))ck("supplier."+module+".whole_record",struct(record,map[module]));
ck("source.no_union_or_acceptance",required.input_union===false&&cfg.source.status==="SOURCE03_NATIVE02_FAILED_NO_ACCEPTANCE"&&cfg.new_kernel_credit===0&&cfg.actual_native_admission===null&&cfg.new_runtime_map===null);
ck("producer.exact_static_tuple",cfg.producer.head==="1d2cc28f41fd9656d0aee1492bf3d7d9e9f0c2af"&&cfg.producer.run===52378518677&&cfg.producer.job===162012701265&&cfg.producer.attempt===1&&cfg.producer.conclusion==="failure");
for(const [i,a]of cfg.selected_archives.entries()){const b=JSON.parse(text.originalGuard).originals[i];ck("original."+i+".exact_identity",a.id===b.id&&a.name===b.name&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.label===b.label);ck("original."+i+".root_exclusive",a.state==="UNREQUESTED_ROOT_EXCLUSIVE");}
ck("metadata.controls_selected",pinEq(cfg.controls.publisher,pins.publisher)&&pinEq(cfg.controls.workflow,pins.workflow)&&pinEq(packet.controls.publisher,pins.publisher)&&pinEq(packet.controls.workflow,pins.workflow));
ck("metadata.derivation_selected",pinEq(cfg.derivation.api,pins.API)&&pinEq(cfg.derivation.inverse,pins.inverse)&&pinEq(packet.config,pins.config));
ck("metadata.precommit_null_qualified",packet.candidate===null&&packet.actual_collector_run===null&&packet.actual_publication===null);
for(const [label,subject]of [["author",author.candidate],["custody",custody.candidate],["handoff",handoff.candidate]])ck("closure."+label+".candidate",subject.commit===SUBJECT&&subject.tree===TREE&&subject.parent===PARENT);
ck("closure.author_packet",pinEq(author.packet,pins.packet)&&pinEq(author.api,pins.API)&&pinEq(author.inverse,pins.inverse));
ck("closure.manifest_current",pinEq(manifest.packet,pins.packet)&&pinEq(manifest.author,pins.authorReport)&&manifest.candidate.commit===SUBJECT);
ck("closure.custody_pins",pinEq(custody.packet,pins.packet)&&pinEq(custody.author,pins.authorReport)&&pinEq(custody.manifest,pins.authorManifest)&&custody.payload_count===101&&custody.total_bytes===total);
ck("closure.handoff_pins",pinEq(handoff.packet,pins.packet)&&pinEq(handoff.author,pins.authorReport)&&pinEq(handoff.manifest,pins.authorManifest)&&pinEq(handoff.custody,pins.authorCustody));
ck("closure.no_new_action",Object.values(author.actions).every(x=>x===0)&&Object.values(custody.actions).every(x=>x===0)&&handoff.actual_collector_run===null&&handoff.actual_publication===null&&handoff.actual_native_admission===null);
ck("closure.no_detached",custody.detached_snapshot===false&&manifest.detached_snapshot===false);
ck("ordinary_recovery.complete_original_text",pinEq(G.textPin(recovery.complete_text),recovery.pin)&&recovery.pin.git_blob==="06cd86a1c114d0285cb2153eccc9a0faef489f99"&&recovery.object_recreated===false&&recovery.ref===SUBJECT);
const failed=C.filter(c=>!c.pass);
return{schema:"p196.q14-collector02.genuine-canonical-physical-custody-checks.v1",status:failed.length?"FAIL":"PASS",candidate:SUBJECT,tree:TREE,parent:PARENT,passed:C.length-failed.length,failed:failed.length,checks:C,physical_paths:physical,complete_changed_nodes:14,ordinary_additions:94,full_author_primary_bodies:101,full_author_primary_bytes:total,source_proofs_repeated:false,original_requests:0,ownlog_endpoint_requests:0,opaque_reads:0,LOCAL_reads:0,ref_actions:0,runtime_actions:0};
})
