(function verifyFifthNative03Peer(I,H,G){
"use strict";
const checks=[];const canon=x=>JSON.stringify(H.canon(x)),eq=(a,b)=>canon(a)===canon(b);
const C=(name,ok,detail)=>{checks.push({id:checks.length+1,name,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});return ok;};
const T=h=>{if(typeof I.bodies[h]!=="string")throw Error("Missing ordinary body "+h);return I.bodies[h];};
const R=r=>T(I.pins[r].git_blob),P=r=>JSON.parse(R(r)),J=h=>JSON.parse(T(h));
const clone=x=>JSON.parse(JSON.stringify(x));const pin=s=>G.textPin(s);
const pinOK=(s,p)=>{const q=pin(s);return q.git_blob===p.git_blob&&q.sha256===p.sha256&&q.bytes===p.bytes;};
const get=(o,path)=>path.reduce((v,k)=>v===undefined?undefined:v[k],o);
const exists=(o,path)=>!path.length||Object.prototype.hasOwnProperty.call(get(o,path.slice(0,-1))||{},path.at(-1));
const put=(o,path,value,have=true)=>{if(!path.length)return clone(value);let q=get(o,path.slice(0,-1));if(!q)throw Error("Missing path parent "+path.join("."));if(have)q[path.at(-1)]=clone(value);else delete q[path.at(-1)];return o;};
const js=o=>JSON.stringify(o,null,2)+"\n";
const positions=(s,t)=>{const a=[];for(let i=s.indexOf(t);i>=0;i=s.indexOf(t,i+t.length))a.push(i);return a;};
const fresh=J(I.fresh.git_blob),trees=fresh.trees;
const ent=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
const sorted=a=>a.map(ent).sort((x,y)=>x.path.localeCompare(y.path));
function resolve(root,path){let sha=root,e=null;for(const bit of path.split("/")){const tr=trees[sha];if(!tr)throw Error("Missing fresh complete tree "+sha);e=tr.tree.find(x=>x.path===bit);if(!e)return null;sha=e.sha;}return e;}
for(const [role,p] of Object.entries(I.pins))C("full ordinary input identity "+role,pinOK(T(p.git_blob),p),p);
C("fresh metadata pin",pinOK(T(I.fresh.git_blob),I.fresh));
for(const [sha,tr] of Object.entries(trees)){C("fresh canonical complete tree "+sha,tr.sha===sha&&tr.truncated===false&&G.treeHash(tr.tree)===sha);C("unique tree entry names "+sha,new Set(tr.tree.map(x=>x.path)).size===tr.tree.length);}
const packet=P("packet"),handoff=P("handoff"),api=P("api"),inv=P("inverse"),out=P("outer"),old=P("baseline_outer"),wf=R("workflow"),oldwf=R("baseline_workflow"),runtime=P("runtime"),whole=P("whole"),manifest=P("manifest"),custody=P("custody"),det=P("publication"),call=P("call_contract"),sourceContract=P("source_contract");
C("exact subject candidate",handoff.candidate.commit==="937dfc56b9dcf03647a45be7f8fd215f51883c85"&&handoff.candidate.tree==="c75fc2e9fff9bf1b55ce36eab992e9fbfaaae2c3");
C("exact fixed ROOT158 parent",handoff.candidate.sole_parent==="41adf6fa0ab571c6a529ff80a1a0631ab8198de4"&&handoff.candidate.parent_tree==="4a3e423127bb5e75d255b607ce9b3c7f84c43aa6");
for(const [sha,cm] of Object.entries(fresh.commits)){C("fresh commit identity "+sha,cm.sha===sha&&cm.tree&&Array.isArray(cm.parents));}
const cc=fresh.commits[handoff.candidate.commit],pc=fresh.commits[handoff.candidate.sole_parent];
C("candidate actual sole parent and tree",cc.tree.sha===handoff.candidate.tree&&eq(cc.parents.map(x=>x.sha),[handoff.candidate.sole_parent]));
C("parent actual tree",pc.tree.sha===handoff.candidate.parent_tree);
const base=fresh.commits["3f86458ef613025afe4575391294662da221ce57"];
C("actually executed native02 tree",base.tree.sha==="2e849b4a22effddfef43c399f6826e197500e836");
for(const x of fresh.baseline_resolutions.concat(fresh.extra_resolutions.filter(x=>x.role==="baseline_diagnostic"))){
 const e=resolve(x.root,x.path);C("deployed baseline leaf "+x.role,!!e&&eq(ent(e),ent(x.entry)),{path:x.path,sha:e&&e.sha});
 if(x.pin)C("baseline whole pin "+x.role,(x.pin.git_blob?e.sha===x.pin.git_blob:true)&&pinOK(T(e.sha),{git_blob:e.sha,sha256:x.pin.sha256,bytes:x.pin.bytes}));
}
C("selected old wrapper is current whole wrapper",R("baseline_wrapper")===T(inv.unchanged_wrapper.git_blob)&&inv.unchanged_wrapper.git_blob==="a772459646488bea9fd5bba9f95cd5e2047376f1");
C("outer exact group count",inv.outer_groups.length===30);
let o=clone(old);
for(const [i,g] of inv.outer_groups.entries()){const path=g.path.split(".");C("outer before "+i,exists(o,path)===g.before_exists&&(!g.before_exists||eq(get(o,path),g.before)),g.path);o=put(o,path,g.after);}
C("complete outer forward",js(o)===R("outer"));
let back=clone(out);
for(const [i,g] of [...inv.outer_groups].reverse().entries()){const path=g.path.split(".");C("outer reverse before "+i,eq(get(back,path),g.after),g.path);back=put(back,path,g.before,g.before_exists);}
C("complete outer reverse",js(back)===R("baseline_outer"));
const stripped=(v)=>{let z=clone(v);for(const g of inv.outer_groups)z=put(z,g.path.split("."),null,false);return z;};
C("no undeclared outer changes",eq(stripped(old),stripped(out)));
C("workflow groups and occurrence count",inv.workflow_groups.length===3&&inv.workflow_groups.reduce((s,g)=>s+g.occurrences,0)===40);
let w=oldwf;
for(const [i,g] of inv.workflow_groups.entries()){C("workflow intermediate before pin "+i,pinOK(w,g.before_pin));C("workflow exact occurrence locations "+i,eq(positions(w,g.before),g.offsets_utf16)&&positions(w,g.before).length===g.occurrences);w=w.split(g.before).join(g.after);C("workflow intermediate after pin "+i,pinOK(w,g.after_pin));}
C("complete workflow forward",w===wf);for(const g of [...inv.workflow_groups].reverse())w=w.split(g.after).join(g.before);C("complete workflow reverse",w===oldwf);
const mi=P("metadata_inverses");C("metadata unit count",mi.units.length===5);
for(const u of mi.units){
 let f=J(u.before.git_blob),b=J(u.after.git_blob);
 for(const [i,g] of u.groups.entries()){const path=g.path;C("metadata before "+u.role+"/"+i,exists(f,path)===g.before_exists&&(!g.before_exists||eq(get(f,path),g.before)));f=put(f,path,g.after);}
 C("complete metadata forward "+u.role,js(f)===T(u.after.git_blob));
 for(const [i,g] of [...u.groups].reverse().entries()){C("metadata reverse before "+u.role+"/"+i,eq(get(b,g.path),g.after));b=put(b,g.path,g.before,g.before_exists);}
 C("complete metadata reverse "+u.role,js(b)===T(u.before.git_blob));
}
const gi=P("generator_inverse");let gen=T(gi.before.git_blob);
for(const [i,g] of gi.groups.entries()){C("generator fixed literal present "+i,positions(gen,g.old).length>0);gen=gen.split(g.old).join(g.new);}
C("generator complete forward",gen===T(gi.after.git_blob));for(const g of [...gi.groups].reverse())gen=gen.split(g.new).join(g.old);C("generator complete reverse",gen===T(gi.before.git_blob));
function defs(s){const ms=[...s.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\([^\n]*?\)(?:[ \t]*->[^\n:]+)?[ \t]*:/gm)];return ms.map((m,i)=>({name:m[1],start:m.index,end:i+1<ms.length?ms[i+1].index:s.length,headerEnd:m.index+m[0].length,header:m[0],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));}
let fnCount=0;
for(const group of api.function_API.groups){
 const b=T(group.baseline_source.git_blob),n=T(group.current_source.git_blob),db=defs(b),dn=defs(n);
 C("complete unchanged helper "+group.file,b===n);C("all declared functions enumerated "+group.file,db.length===group.definition_count&&dn.length===db.length&&dn.length===group.definitions.length);
 for(let i=0;i<dn.length;i++){const d=group.definitions[i];for(const [tag,x,s] of [["baseline",db[i],b],["current",dn[i],n]]){const z=d[tag];C("function interval "+group.file+"/"+d.name+"/"+tag,z.name===x.name&&z.start_utf16===x.start&&z.end_utf16===x.end&&z.header_end_utf16===x.headerEnd&&z.header===x.header&&z.text===x.text&&s.slice(z.start_utf16,z.end_utf16)===z.text);C("function pin "+group.file+"/"+d.name+"/"+tag,pinOK(x.text,z.pin));C("header containment "+group.file+"/"+d.name+"/"+tag,z.start_utf16<z.header_end_utf16&&z.header_end_utf16<=z.end_utf16);}C("function whole and header unchanged "+group.file+"/"+d.name,db[i].text===dn[i].text&&db[i].header===dn[i].header);fnCount++;}
}
C("all65 functions byte exact",fnCount===65&&api.function_API.whole_unchanged===65&&api.function_API.changed===0&&api.function_API.headers_unchanged===65);
for(const [tag,s] of [["baseline",oldwf],["current",wf]])for(const [i,b] of api.workflow_python_blocks[tag].entries()){C("embedded Python full span "+tag+"/"+i,s.slice(b.start_utf16,b.end_utf16)===b.text&&pinOK(b.text,b.pin));}
const currentPlan=P("frozen_plan"),oldPlan=P("baseline_frozen_plan"),req=P("required104"),hist=P("historical_required104"),deps=P("source_dependencies"),inputMap=P("input_map"),inputReceipt=P("input_receipt"),inputPlan=P("input_plan"),source=R("source"),sourceAPI=P("source_api"),admit=P("actual_admission"),freeze=P("freeze");
const target="P196.NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound",carry="P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement",tail="P196.NeutralNineCap.EightBulkPhaseElevenTailRestriction";
C("only one target",eq(currentPlan.target_order,[target])&&eq(Object.keys(currentPlan.modules),[target])&&eq(out.proof.target_order,[target])&&out.proof.target_count===1);
const binding=currentPlan.modules[target];
C("two exact endpoints",binding.endpoints.length===2&&out.proof.endpoint_count===2&&eq(out.proof.endpoint_counts,[2])&&eq(binding.endpoints,api.complete_public_types.map(x=>x.name)));
C("source complete exact pin",pinOK(source,I.pins.source)&&I.pins.source.git_blob==="d8335b03e31ff6ff89d48e0dde9d3b73d2874292"&&binding.sha256===I.pins.source.sha256&&binding.bytes===I.pins.source.bytes);
C("source imports only accepted Carry",eq(binding.imports,[carry])&&eq([...source.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),[carry])&&eq(deps.imports,[carry]));
for(const [i,t] of api.complete_public_types.entries()){C("current exact public header "+i,source.includes(t.header)&&pinOK(t.header,t.pin));C("public header preserved from source02 "+i,R("old_source").includes(t.header));C("source API public type binding "+i,sourceAPI.public_types.some(x=>(x.header||x.type||x.text)===t.header||x.pin&&x.pin.sha256===t.pin.sha256));}
C("exact source options",eq([...source.matchAll(/^set_option .+$/gm)].map(x=>x[0]),binding.options)&&eq(binding.options,oldPlan.modules[target].options));
const activeNS=[];const selectors=[];for(const line of source.split("\n")){let m;if((m=/^namespace (.+)$/.exec(line)))activeNS.push(m[1]);else if(/^end(?: |$)/.test(line))activeNS.pop();else if((m=/^#print axioms (.+)$/.exec(line)))selectors.push(m[1].includes(".")?m[1]:activeNS.join(".")+"."+m[1]);}C("exact namespace resolved endpoint list",eq(selectors,binding.endpoints)&&activeNS.length===0);
const sd=P("source_inverse");let st=R("old_source");for(const g of sd.groups){C("single seven-byte source region",positions(st,g.old_text).length===g.count&&g.count===1);st=st.replace(g.old_text,g.new_text);}C("source repair full forward",st===source);for(const g of [...sd.groups].reverse())st=st.replace(g.new_text,g.old_text);C("source repair full reverse",st===R("old_source")&&I.pins.old_source.bytes-I.pins.source.bytes===7);
C("source proof authority current",P("source_genuine").status==="PASS_GENUINE_SOURCE_REPAIR_REVIEW_UNCOMPILED"&&admit.source_genuine.git_blob===I.pins.source_genuine.git_blob);
C("admitted full source freeze exact",eq(admit.freeze,freeze)&&admit.source.git_blob===I.pins.source.git_blob&&admit.source_plan.git_blob===I.pins.frozen_plan.git_blob);
C("LOCAL source identities bound without remote reads",out.proof.source_commit===freeze.source_commit&&out.proof.source_tree===freeze.source_tree&&out.proof.source_commit==="6428242b7134ae9138d8f7e5ab6cb1695b6a089f"&&out.proof.source_tree==="2a68427d7d7c4fd7e8ea9ee1252f2f146d39e1bf");
C("actual proof plan full binding",out.proof.plan_sha256===I.pins.frozen_plan.sha256&&out.proof.plan_bytes===I.pins.frozen_plan.bytes&&out.proof.plan_path===freeze.source_plan.path&&freeze.source_plan.sha256===I.pins.frozen_plan.sha256);
C("bundle freeze transport binding",out.proof.source_bundle.sha256===freeze.bundle.sha256&&out.proof.source_bundle.bytes===freeze.bundle.bytes&&out.proof.source_bundle.bytes===5328691&&runtime.direct_source_aliases.find(x=>x.opaque).pin.git_blob==="89f8f55555acb0ffa2c689d1e0f37a5f9e05995f");
C("exact accepted input624",Object.keys(inputMap).length===624&&currentPlan.native_input.pairs===624&&out.proof.accepted_input_pairs===624);
C("actual native input hashes",currentPlan.native_input.modules_sha256===I.pins.input_map.sha256&&currentPlan.native_input.intake_receipt_sha256===I.pins.input_receipt.sha256&&currentPlan.native_input.source_plan_sha256===I.pins.input_plan.sha256);
C("input receipt map and plan hashes",inputReceipt.modules_sha256===I.pins.input_map.sha256&&inputReceipt.source_plan_sha256===I.pins.input_plan.sha256&&inputReceipt.pairs===624);
C("all accepted prerequisite containers same104",Object.keys(req.records).length===104&&eq(req.records,hist.records)&&eq(req.records,deps.complete_accepted_records));
const visited=new Set(),active=new Set(),order=[];function visit(n){if(visited.has(n))return;if(active.has(n))throw Error("Dependency cycle "+n);if(!inputMap[n])throw Error("Missing accepted record "+n);active.add(n);for(const d of inputMap[n].imports||[])if(d.startsWith("P196."))visit(d);active.delete(n);visited.add(n);order.push(n);}visit(carry);
C("exact transitive accepted closure",eq([...visited].sort(),Object.keys(req.records).sort())&&visited.size===104);
const top=deps.topological_accepted_order,ix=new Map(top.map((x,i)=>[x,i]));
C("topological closure complete unique",top.length===104&&new Set(top).size===104&&eq([...top].sort(),[...visited].sort()));
for(const n of top){C("full accepted record preserved "+n,eq(req.records[n],inputMap[n]));for(const d of req.records[n].imports||[])if(d.startsWith("P196."))C("dependency before consumer "+n+"/"+d,ix.has(d)&&ix.get(d)<ix.get(n));C("source/object record identities "+n,typeof req.records[n].source==="string"&&typeof req.records[n].object==="string"&&/^[0-9a-f]{64}$/.test(req.records[n].source_sha256)&&/^[0-9a-f]{64}$/.test(req.records[n].object_sha256));}
C("102 originals plus Tail and Carry",req.original_record_count===102&&req.accepted_tail_count===1&&req.accepted_carry_count===1&&!!req.records[carry]&&!!req.records[tail]);
C("target absent from accepted input",!inputMap[target]&&!req.records[target]);
C("no pending providers or same-cohort target imports",deps.pending_provider_count===0&&eq(deps.pending_provider_modules,[])&&eq(req.pending_same_cohort,[])&&eq(out.scope.same_cohort_edges,[]));
const stage=currentPlan.phase_nine_fifth_carry624_staging;
C("actual staging full accepted names",eq([...stage.accepted_dependency_names].sort(),Object.keys(req.records).sort())&&stage.accepted_dependency_count===104&&stage.all104_required_imports_must_equal_actual_restored_map===true);
C("staging no accepted proof repetition",stage.no_accepted_proof_repetition===true&&out.scope.accepted_sources_recompiled===false&&out.scope.accepted_objects_replayed===false);
C("same compiler checker and proof limits",eq(currentPlan.runtime,oldPlan.runtime)&&eq(currentPlan.limits,oldPlan.limits)&&eq(out.limits,old.limits));
C("exact native proof resources",currentPlan.limits.proof_action_cpu_seconds===1200&&currentPlan.limits.proof_action_wall_seconds===1210&&currentPlan.limits.address_space_bytes===8589934592&&currentPlan.limits.cpu_affinity_count===1&&currentPlan.limits.threads===1);
C("current validated intake c6b and mandatory c458",currentPlan.intake_sha256===I.pins.input_validator.sha256&&currentPlan.intake_sha256==="e04b637797dbd19dab0936c3a60a38d44036d3205f280521a2873ea9c86b5858"&&stage.source_control_installations.some(x=>x.sha256===I.pins.historical_validator.sha256&&x.path.endsWith("/intake_after_scalar_moving622_c458_history.py")));
C("historical c458 pin retained",I.pins.historical_validator.git_blob==="c45838dcea434ff52728e78acfd5a5039999550d");
C("source03 original log distinct status",call.original_state.source03_producer_log==="UNREQUESTED_UNNECESSARY"&&call.original_state.source03_collector_log==="CONSUMED_FOREVER"&&call.original_state.source03_producer_archives==="CONSUMED_FOREVER");
C("no new native result or acceptance",packet.actual_native_result===null&&api.actual_native_result===null&&call.original_state.new_native03_log===null&&call.original_state.new_native03_archives===null&&handoff.current_native_result===null&&handoff.compiled===false&&handoff.accepted===false);
const wr=R("baseline_wrapper"),util=R("utility"),gate=R("gate"),pack=R("packer"),transport=R("transport");
const snippets=[
["wrapper assertion mode",wr,"if not __debug__:"],
["fresh run attempt",wr,'GITHUB_RUN_ATTEMPT'],
["strict same target ordering",wr,"TARGET_ORDER"],
["full restore",wr,"helper.recovered("],
["package exact helper",wr,out.helpers.packer.sha256],
["fixed gate controller",wr,out.proof.controller_sha256],
["fixed input validator",wr,out.proof.intake_sha256],
["fixed utility",wr,out.proof.utility_sha256],
["strict compile warnings error",util,"'-DwarningAsError=true'"],
["strict compile single worker",util,"'-j1'"],
["imported axiom audit",util,"'#print axioms '"],
["same object replay equality",util,"strict_object_and_replayed_object_identical=True"],
["repeated input checks",util,"check_inputs()"],
["accepted input no proof repetition",gate,'"existing_pairs_compilation": False, "existing_pairs_replay": False'],
["packer source plan digest",pack,'master["source_plan_sha256"] == manifest["source_pins.json"]'],
["packer intake digest",pack,'plan["intake_sha256"] == manifest["intake_source.py"]'],
["workflow overall bounded",wf,"timeout-minutes: 360"],
["workflow readonly permission",wf,"contents: read"],
["workflow actions readonly",wf,"actions: read"],
["workflow no cancellation",wf,"cancel-in-progress: false"],
["workflow exact plan hash",wf,I.pins.outer.sha256],
["workflow terminal success marker",wf,"VERIFIED_NEW_GATE_RETAINED"]
];
for(const [name,s,n] of snippets)C("retained guard "+name,s.includes(n));
C("import audit intentionally axioms only",!util.includes("'#check ")&&!util.includes("'#print '"));
C("all old fixed intake and runtime fields unchanged",eq(out.accepted_input,old.accepted_input)&&eq(out.intake_transport,old.intake_transport)&&eq(out.runtime_artifact,old.runtime_artifact));
C("official runtime exact selection",out.runtime_artifact.id===17787232837&&out.runtime_artifact.run_id===51633570641&&out.runtime_artifact.bytes===964151560&&out.runtime_artifact.sha256==="2f1439952fabfd420096a1392c1466d1e2dea76d3ee9e5858f9f94559d5041e0");
C("runtime path count98",runtime.entries.length===98&&new Set(runtime.entries.map(x=>x.path)).size===98&&fresh.current_resolutions.length===98);
const sparse=wf.match(/sparse-checkout:\s*\|\n((?:[ ]{12}\/[^\n]+\n)+)/);
if(!sparse)throw Error("Missing sparse checkout");
const paths=sparse[1].split("\n").map(x=>x.trim().replace(/^\//,"")).filter(Boolean);
C("workflow exact98 runtime paths",eq(paths,[...runtime.entries].map(x=>x.path)));
for(const x of runtime.entries){const e=resolve(handoff.candidate.tree,x.path);C("current runtime leaf "+x.path,e&&e.sha===x.pin.git_blob&&e.type==="blob"&&e.mode==="100644"&&e.size===x.pin.bytes);if(x.body_read)C("ordinary runtime complete pin "+x.path,pinOK(T(x.pin.git_blob),x.pin));else C("opaque runtime never read "+x.path,!Object.prototype.hasOwnProperty.call(I.bodies,x.pin.git_blob));}
for(const [role,h] of Object.entries(out.helpers)){const e=resolve(handoff.candidate.tree,h.path);C("current helper callable pin "+role,e&&pinOK(T(e.sha),{git_blob:e.sha,sha256:h.sha256,bytes:h.bytes}));}
for(const alias of runtime.direct_source_aliases){const a=resolve(handoff.candidate.tree,alias.path),b=resolve(handoff.candidate.parent_tree,alias.origin_path);C("direct exact preserved source alias "+alias.path,a&&b&&a.sha===b.sha&&a.sha===alias.pin.git_blob&&a.size===alias.pin.bytes);if(alias.opaque)C("opaque alias no body read",!Object.prototype.hasOwnProperty.call(I.bodies,alias.pin.git_blob));}
const graft=runtime.original_source_subtree;
C("original381-file graft exact retained subtree",resolve(handoff.candidate.tree,graft.path).sha===graft.sha&&resolve(handoff.candidate.parent_tree,graft.path).sha===graft.sha&&graft.files===381);
function diffTrees(oldsha,newsha,path,changes,nodes){if(oldsha===newsha)return;nodes.push(path);const a=oldsha?trees[oldsha]?.tree:[],b=trees[newsha]?.tree;if(!a||!b)throw Error("Missing changed whole tree "+path);const am=new Map(a.map(e=>[e.path,e])),bm=new Map(b.map(e=>[e.path,e]));for(const name of new Set([...am.keys(),...bm.keys()])){const x=am.get(name),y=bm.get(name),p=path?path+"/"+name:name;if(x&&y&&eq(ent(x),ent(y)))continue;if(y?.type==="tree"&&(!x||x.type==="tree"))diffTrees(x?.sha,y.sha,p,changes,nodes);else changes.push({path:p,before:x?ent(x):null,after:y?ent(y):null});}}
const actual=[],nodes=[];diffTrees(handoff.candidate.parent_tree,handoff.candidate.tree,"",actual,nodes);
const expected=[...packet.members.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob})),{path:packet.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:I.pins.packet.git_blob},...packet.opaque_existing_aliases.map(x=>({path:x.path,mode:"100644",type:"blob",sha:x.pin.git_blob}))];
C("exact85 ordinary plus1 opaque candidate additions",actual.length===86&&actual.every(x=>x.before===null)&&nodes.length===12&&expected.length===86&&new Set(expected.map(x=>x.path)).size===86);
const em=new Map(expected.map(x=>[x.path,x]));
for(const x of actual)C("candidate complete allowed addition "+x.path,em.has(x.path)&&eq({...x.after,path:x.path},em.get(x.path)));
C("no overwrite deletion or unlisted edit",actual.every(x=>x.before===null&&x.after?.type==="blob")&&eq(actual.map(x=>x.path).sort(),expected.map(x=>x.path).sort()));
const dc=fresh.commits[det.evidence_candidate];
C("author detached sole candidate parent",dc.tree.sha===det.evidence_tree&&eq(dc.parents.map(x=>x.sha),[handoff.candidate.commit]));
const da=[],dn=[];diffTrees(handoff.candidate.tree,det.evidence_tree,"",da,dn);
C("author detached exact five files four nodes",da.length===5&&dn.length===4&&da.every(x=>x.before===null));
for(const x of da){const f=det.files.find(f=>f.path===x.path);C("author detached exact file "+x.path,!!f&&x.after.sha===f.pin.git_blob&&pinOK(T(f.pin.git_blob),f.pin));}
C("complete author87 payload inventory",manifest.payloads.length===87&&manifest.payload_count===87&&manifest.payload_bytes===12049640&&new Set(manifest.payloads.map(x=>x.pin.git_blob)).size===85);
let bytes=0;
for(const x of manifest.payloads){bytes+=x.pin.bytes;C("full author payload custody "+x.role+"/"+x.path,pinOK(T(x.pin.git_blob),x.pin));}
C("full author payload byte total",bytes===manifest.payload_bytes);
C("custody exact manifest binding",custody.manifest?.git_blob===I.pins.manifest.git_blob||custody.inventory?.git_blob===I.pins.manifest.git_blob);
C("no unavailable whole/LOCAL/opaque body read",!I.bodies[out.proof.source_commit]&&!I.bodies[out.proof.source_tree]&&!I.bodies[runtime.original_packed_whole_blob]);
C("unchanged source-only boundary",sourceContract.compiler_invocations===0&&sourceContract.checker_invocations===0&&sourceContract.accepted_proof_replays===0&&sourceContract.current_native_result===null);
return{schema:"p196.e8.fifth-native03.independent-genuine-checks.v1",status:checks.every(x=>x.status==="PASS")?"PASS":"BLOCKED",candidate:handoff.candidate,checks,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status!=="PASS").length,counts:{function_bodies:fnCount,current_runtime_paths:runtime.entries.length,accepted_required:visited.size,ordinary_payload_roles:manifest.payloads.length,candidate_additions:actual.length,candidate_changed_nodes:nodes.length,author_detached_additions:da.length},actions:{compiler:0,checker:0,runtime:0,ref:0,original:0,opaque_body:0,LOCAL_remote_GET:0},scope:"Static independent controls, metadata, exact records, actual fresh canonical trees and complete ordinary custody only. No new theorem acceptance."};
})
