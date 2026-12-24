function savedSixGapModule() {
"use strict";
const hash=function sh(s){let x=[];for(const v of s){let c=v.codePointAt(0);if(c<128)x.push(c);else if(c<2048)x.push(192|c>>6,128|c&63);else if(c<65536)x.push(224|c>>12,128|c>>6&63,128|c&63);else x.push(240|c>>18,128|c>>12&63,128|c>>6&63,128|c&63);}let n=x.length,b=n*8;if(n>=2**29)throw Error("Input too long");x.push(128);while(x.length%64!==56)x.push(0);x.push(0,0,0,0,b>>>24,b>>>16&255,b>>>8&255,b&255);let p=[];for(let i=2;p.length<64;i++)if(p.every(v=>i%v))p.push(i);let h=p.slice(0,8).map(v=>Math.floor(Math.sqrt(v)*2**32)>>>0),k=p.map(v=>Math.floor(Math.cbrt(v)*2**32)>>>0),r=(v,j)=>(v>>>j)|(v<<(32-j));for(let o=0;o<x.length;o+=64){let w=[];for(let i=0;i<16;i++)w[i]=(x[o+4*i]<<24|x[o+4*i+1]<<16|x[o+4*i+2]<<8|x[o+4*i+3])>>>0;for(let i=16;i<64;i++){let a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(r(a,7)^r(a,18)^a>>>3)+w[i-7]+(r(b,17)^r(b,19)^b>>>10))>>>0;}let[a,b,c,d,e,f,g,j]=h;for(let i=0;i<64;i++){let u=(j+(r(e,6)^r(e,11)^r(e,25))+((e&f)^(~e&g))+k[i]+w[i])>>>0,v=((r(a,2)^r(a,13)^r(a,22))+((a&b)^(a&c)^(b&c)))>>>0;j=g;g=f;f=e;e=(d+u)>>>0;d=c;c=b;b=a;a=(u+v)>>>0;}[a,b,c,d,e,f,g,j].forEach((v,i)=>h[i]=(h[i]+v)>>>0);}return{sha256:h.map(v=>v.toString(16).padStart(8,"0")).join(""),bytes:n};};
const PIN=Object.freeze({
base:"97f6e3bb2d2fc9220b2a33da209361a57f7bb7f6e7ea9fe8c4789d202bc049df",
saved:"ec22c6808f3313ccb56cfc900146be9e65a7e54bb4be9c418dcacacf4a35cc42",
parent:"e4a28bbcf8c83769989838e5fbcce156ce4e89b0d3e8d7b410ba9af996dc124c",
genericModule:"P196.UniformSixRelaxationProbe.EvenLargeGapTurn",
genericSource:"d16b12cb69614fbf5a4b417818d5204817028fba5883ebaa88128c43f495a2f4",
collectorModule:"P196.UniformSixRelaxationProbe.SharedPredecessorSixWithGap",
collectorSource:"ea00fb3fdc35a647371be68124338c591de604f899a90432a8f425f25e410746",
compilerSHA:"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023",
checkerCommit:"e11f65c651edd58d68ba260015d2bfde5102cd7f",
checkerSHA:"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
});
const LIMIT=Object.freeze({parentNodes:2921,parentEdges:5474,savedCases:1805,milliseconds:20000,maxExpandedStates:602151610,jsonCharacters:8388608});
const COL=["w","z","x"],U=[2,4,8,16,14,10];
const nat=x=>Number.isSafeInteger(x)&&x>=0;
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const need=(b,m)=>{if(!b)throw new Error(m);};
const digest=s=>hash(s).sha256;
const jread=(s,sha,label)=>{need(typeof s==="string"&&s.length<=2097152,label+" bounded raw string");need(digest(s)===sha,label+" SHA256");return JSON.parse(s);};

// Read-only mapping preflight: no support, gap, alternative search, SCC or DFA.
function context(rawBase,rawSaved,rawParent){
const base=jread(rawBase,PIN.base,"base159"),saved=jread(rawSaved,PIN.saved,"saved642a"),parent=jread(rawParent,PIN.parent,"parent2391");
need(base.schema==="p196-saved-scc-history-input-v1"&&base.node_count===159&&base.edge_count===421,"base identity");
need(eq(base.clock,U),"fixed original clock");
need(saved.schema==="p196-saved-six-row-support-lift-v1"&&saved.lifted_five_row_states===2911,"saved labels");
need(saved.remaining_six_row_arrows===5453&&saved.support_checks.length===LIMIT.savedCases,"saved counts");
need(parent.schema==="p196-saved-high-inlet-twelve-hidden-product-v1","parent schema");
need(parent.product_nodes===LIMIT.parentNodes&&parent.remaining_product_transitions===LIMIT.parentEdges,"parent counts");
need(parent.input_sha256===PIN.base&&parent.label_source_sha256===PIN.saved,"parent lineage");
const g=parent.graph,rows=base.rows,five=saved.graph.five_row_nodes;
need(eq(g.node_fields,["parent_id","twelve_prefix_code"]),"current node schema");
need(eq(g.parent_node_fields,["parent_product_id","new_prefix_code"]),"parent node schema");
need(eq(g.ancestor_node_fields,["parent_five_row_id","prefix_code"]),"ancestor node schema");
need(g.nodes.length===2921&&g.adjacency.length===2921&&g.parent_node_payloads.length===2915&&g.ancestor_node_payloads.length===2913,"graph labels");
need(five.length===2911&&rows.length===159&&base.original_ids.length===159,"row labels");
need(g.every_parent_id_preserved===true&&g.all_parent_payloads_preserved===true&&g.all_inherited_contexts_and_masks_retained===true,"inherited flags");
const rowPorts=rows.map((r,i)=>{
need(nat(r.p)&&r.p<6&&COL.every(c=>nat(r[c])&&r[c]<=18)&&(r.b===0||r.b===1),"row bounds "+i);
const lz=Math.floor((r.w+r.b)/10),lx=Math.floor((r.z+lz)/10);
const hx=Math.floor((r.x+Math.floor(U[r.p]/10))/10),hz=Math.floor((r.z+hx)/10),hw=Math.floor((r.w+hz)/10);
need([lz,lx,hx,hz,hw].every(x=>x===0||x===1),"port bounds");
return{a:[r.w,r.z,r.x],l:[r.b,lz,lx],h:[hw,hz,hx]};
});
const originalAdj=base.adjacency.map(xs=>new Set(xs));
need(originalAdj.length===159&&base.adjacency.reduce((n,xs)=>n+xs.length,0)===421,"old adjacency");
const code4=p=>((p[0]*159+p[1])*159+p[2])*159+p[3];
for(const f of five){
need(Array.isArray(f.path)&&f.path.length===5&&f.path.every(v=>nat(v)&&v<159),"five path");
need(nat(f.old_source_history_id)&&nat(f.old_target_history_id),"old labels");
need(saved.graph.old_history_codes[f.old_source_history_id]===code4(f.path.slice(0,4))&&saved.graph.old_history_codes[f.old_target_history_id]===code4(f.path.slice(1)),"old history projection");
for(let i=0;i<4;i++)need(originalAdj[f.path[i]].has(f.path[i+1])&&rows[f.path[i+1]].p===(rows[f.path[i]].p+1)%6,"old edge/clock");
}
const ancestor=g.ancestor_node_payloads.map(q=>{
need(Array.isArray(q)&&q.length===2&&nat(q[0])&&q[0]<2911&&nat(q[1])&&q[1]<512,"ancestor payload");return q[0];});
const previous=g.parent_node_payloads.map(q=>{
need(Array.isArray(q)&&q.length===2&&nat(q[0])&&q[0]<2913&&nat(q[1])&&q[1]<512,"previous payload");return ancestor[q[0]];});
const ids=new Set(),fiveIds=g.nodes.map(q=>{
need(Array.isArray(q)&&q.length===2&&nat(q[0])&&q[0]<2915&&nat(q[1])&&q[1]<1728,"current payload");
const key=q.join(",");need(!ids.has(key),"duplicate payload");ids.add(key);return previous[q[0]];});
const paths=fiveIds.map(i=>five[i].path),caseByKey=new Map();
saved.support_checks.forEach((s,i)=>{
need(Array.isArray(s.parameters)&&s.parameters.length===16,"case shape");
need(s.parameters.every(nat)&&s.parameters.slice(0,6).every(v=>v<=18)&&s.parameters.slice(6).every(v=>v<=1),"case bounds");
const key=s.parameters.join(",");need(!caseByKey.has(key),"duplicate case");caseByKey.set(key,i);
need(s.witness===null||(Array.isArray(s.witness)&&s.witness.length===10&&s.witness.every((v,j)=>nat(v)&&v<(j%2?2:19))),"saved witness bounds only");
});
const used=new Set(),edges=[];let evenEdges=0;
for(let u=0;u<g.nodes.length;u++){
const xs=g.adjacency[u];need(Array.isArray(xs)&&new Set(xs).size===xs.length,"adjacency uniqueness");
for(const v of xs){
need(nat(v)&&v<g.nodes.length,"target range");
const a=paths[u],b=paths[v];for(let j=0;j<4;j++)need(a[j+1]===b[j],"six overlap");
need(saved.graph.adjacency[fiveIds[u]].includes(fiveIds[v]),"retained642a projection");
need(originalAdj[a[4]].has(b[4])&&rows[b[4]].p===(rows[a[4]].p+1)%6,"last edge/clock");
const dense=a.concat(b[4]),even=rows[a[0]].p%2===0,cs=[-1,-1,-1];
if(even){evenEdges++;for(let c=0;c<3;c++){
const p=dense.map(id=>rowPorts[id].a[c]).concat(dense.slice(0,5).map(id=>rowPorts[id].l[c]),dense.slice(0,5).map(id=>rowPorts[id].h[c]));
const ci=caseByKey.get(p.join(","));need(ci!==undefined,"missing exact saved case");
need(saved.support_checks[ci].witness!==null,"old rejected case in current edge");
cs[c]=ci;used.add(ci);
}}
edges.push({u,v,even,cases:cs,dense});
}}
need(edges.length===LIMIT.parentEdges,"complete parent edge count");
return{base,saved,parent,paths,fiveIds,edges,used:Array.from(used).sort((a,b)=>a-b),evenEdges};
}
function preflightSavedFifthBySameWitnessGap(rawBase,rawSaved,rawParent){
const c=context(rawBase,rawSaved,rawParent);
const mapping=c.edges.map(e=>[e.u,e.v,e.even?1:0,...e.cases,...e.dense]);
return{status:"PREFLIGHT_ONLY",bindings:{...PIN},parent_nodes:2921,parent_edges:5474,
even_edges:c.evenEdges,odd_edges:5474-c.evenEdges,saved_cases:1805,referenced_cases:c.used.length,
referenced_case_ids:c.used,edge_mapping_fields:["u","v","even","case_w","case_z","case_x","r0","r1","r2","r3","r4","r5"],
edge_mapping:mapping,edge_mapping_sha256:digest(JSON.stringify(mapping)),
node_payloads_sha256:digest(JSON.stringify(c.parent.graph.nodes)),
inherited_graph_payload_sha256:digest(JSON.stringify(c.parent.graph)),
new_support_evaluations:0,alternative_searches:0,gap_evaluations:0,query_invocations:0,
old_masks_recomputed:false,old_graph_regenerated:false,old_SCC_repeated:false};
}
const genericEnds=["scalar_gap_bounds","supported_gap_bounds","even_gap_zero_inlet_bounds","first228_even_gap_zero_inlet_bounds","fields_hidden_gap_guard","first228_hidden_gap_guard"].map(x=>"UniformSixRelaxationProbe.EvenLargeGapTurn."+x);
const collectorEnds=["supported_implies_old","fields_witness_facts","fields_supported","first228_supported"].map(x=>"UniformSixRelaxationProbe.SharedPredecessorSixWithGap."+x);
function auditLines(raw,names){
const found={};let m;
const withAx=/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g;
while((m=withAx.exec(raw))!==null){need(!Object.hasOwn(found,m[1]),"duplicate audit endpoint");found[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);}
const withoutAx=/'([^']+)'\s+does not depend on any axioms/g;
while((m=withoutAx.exec(raw))!==null){need(!Object.hasOwn(found,m[1]),"duplicate empty audit");found[m[1]]=[];}
need(eq(Object.keys(found).sort(),names.slice().sort()),"complete printed inventory");
for(const n of names)need(found[n].every(x=>["propext","Classical.choice","Quot.sound"].includes(x)),"forbidden axiom");
return found;
}
function acceptanceOne(b,module,sourceSHA,ends){
need(b&&typeof b==="object","actual acceptance bundle required");
for(const k of ["master_raw","target_raw","source_raw","audit_source_raw","build_log_raw","replay_log_raw","audit_log_raw"])need(typeof b[k]==="string"&&b[k].length<=2097152,"bounded actual evidence "+k);
need(/^[0-9a-f]{64}$/.test(b.expected_master_sha256)&&/^[0-9a-f]{64}$/.test(b.expected_target_sha256),"outer immutable receipt pins");
const m=jread(b.master_raw,b.expected_master_sha256,"actual master"),t=jread(b.target_raw,b.expected_target_sha256,"actual target");
need(["passed","failed"].includes(m.status)&&typeof m.completed_utc==="string","completed raw master");
need(t.status==="passed"&&t.stage==="complete"&&t.module===module&&typeof t.completed_utc==="string","individual actual PASS");
need(eq(m.targets[module],t),"raw target/master identity");
need(t.source_sha256===sourceSHA&&digest(b.source_raw)===sourceSHA,"actual exact source");
need(/^[0-9a-f]{64}$/.test(t.object_sha256),"actual object hash");
need(m.compiler_sha256===PIN.compilerSHA&&m.checker_sha256===PIN.checkerSHA&&m.checker_commit===PIN.checkerCommit,"exact official runtime");
need(m.single_complete_import_root===true&&m.LEAN_NUM_THREADS==="1","one complete import root");
need(t.source_unchanged===true&&t.object_unchanged===true&&t.object_unchanged_after_replay===true&&t.strict_object_and_replayed_object_identical===true,"same actual source/object flags");
need(eq(t.endpoints,ends),"exact audited endpoints/order");
for(const [k,raw] of [["build",b.build_log_raw],["replay",b.replay_log_raw],["endpoint_audit",b.audit_log_raw]]){
const a=t[k];need(a&&a.exit_code===0&&a.wall_timeout===false&&a.status==="passed","three actual zero exits");
need(digest(raw)===a.log_sha256,"actual action log "+k);
need(a.LEAN_NUM_THREADS==="1"&&a.LEAN_PATH===m.LEAN_PATH,"action import root");
need(a.cpu_limit_seconds===1200&&a.wall_limit_seconds===1210&&a.address_space_limit_bytes===8589934592,"unchanged proof resource policy");
}
need(t.build.command[0]===m.compiler&&t.build.command.includes("-j1")&&t.build.command.includes("-DwarningAsError=true"),"strict build flags");
const oi=t.build.command.indexOf("-o");need(oi>=0&&t.build.command[oi+1]===t.object&&t.build.command[t.build.command.length-1]===t.source,"strict object/source path");
need(eq(t.replay.command,[m.checker,module]),"official same-object module replay");
need(t.endpoint_audit.command[0]===m.compiler&&t.endpoint_audit.command.includes("-j1")&&t.endpoint_audit.command.includes("-DwarningAsError=true"),"strict imported audit");
need(digest(b.audit_source_raw)===t.audit_source_sha256,"actual audit source");
need(b.audit_source_raw.split("\n").some(x=>x.trim()==="import "+module),"audit imports actual target");
const prints=b.audit_source_raw.split("\n").filter(x=>x.trim().startsWith("#print axioms ")).map(x=>x.trim().slice(14));
need(eq(prints,ends),"audit exact prints");
const ba=auditLines(b.build_log_raw,ends),aa=auditLines(b.audit_log_raw,ends);
need(eq(Object.keys(t.build_axioms).sort(),ends.slice().sort())&&eq(Object.keys(t.axioms).sort(),ends.slice().sort())&&ends.every(n=>eq(ba[n],t.build_axioms[n])&&eq(aa[n],t.axioms[n])),"raw printed inventories");
return{master:m,target:t,binding:{module,source_sha256:sourceSHA,object_sha256:t.object_sha256,master_sha256:b.expected_master_sha256,target_sha256:b.expected_target_sha256,master_status:m.status,source_commit:m.source_commit,completed_utc:t.completed_utc}};
}
function acceptance(bundle){
need(bundle&&bundle.generic&&bundle.collector,"both actual acceptances required");
const g=acceptanceOne(bundle.generic,PIN.genericModule,PIN.genericSource,genericEnds);
const c=acceptanceOne(bundle.collector,PIN.collectorModule,PIN.collectorSource,collectorEnds);
const d=c.master.modules[PIN.genericModule];need(d&&d.source_sha256===g.target.source_sha256&&d.object_sha256===g.target.object_sha256,"collector imports same accepted generic pair");
return{generic:g.binding,collector:c.binding,interval_key_reserved_for_outer_launcher:true,
provenance:"Outer reviewed one-shot activation must pin these actual immutable receipt hashes; this module validates their exact contents."};
}
// Natural subtraction is truncated, exactly as in the Lean guard.
function gapGuard(v0,v1,v2,v3,k1){
const a=v0<9?v0:v0-9,b=Math.max(0,v1-a);
return !(1<=a&&6<=b&&b<=9&&10<=v1&&v1<=13&&k1===0)||
(v2+Math.max(0,2*b-10)<=v3&&v3<=v2+10);
}
function oddGuards(v1,v2,v3){
return !(10<=v1&&v1<=14&&v2===2*Math.max(0,v1-10))||2*Math.max(0,v1-10)+1<=v3;
}
function upperOddGuard(v1,v2,v3){
return !(4<=v1&&v1<=8&&v2===2*v1+2)||v3<=2*v1+1;
}
function witness(p,w){
if(!Array.isArray(w)||w.length!==10||!w.every((x,i)=>nat(x)&&x<(i%2?2:19)))return false;
for(let i=0;i<5;i++)if(p[6+i]!==Math.floor((w[2*i]+w[2*i+1])/10))return false;
for(const i of [0,2,4])if(p[i+1]!==((p[i]+p[6+i])%10)+((w[2*i]+p[11+i])%10))return false;
for(const i of [0,2]){const r=(w[2*i]+w[2*i+1])%10;if(!(r<=w[2*(i+1)]&&w[2*(i+1)]<=r+9))return false;}
for(const i of [1,3])if(w[2*(i+1)]!==((w[2*i]+w[2*i+1])%10)+((w[2*i]+p[11+i])%10))return false;
return oddGuards(w[2],w[4],w[6])&&upperOddGuard(w[2],w[4],w[6])&&gapGuard(w[0],w[2],w[4],w[6],w[3]);
}
class ResourceStop extends Error {}
function classify(ci,record,stats,deadline){
const p=record.parameters,start=stats.expanded_states;
stats.saved_witness_checks++;deadline();
if(witness(p,record.witness)){stats.saved_witness_passes++;return{saved_case_index:ci,parameters:p.slice(),status:"SUPPORTED",method:"SAVED_WITNESS",witness:record.witness.slice(),complete:true,expanded_states:0};}
stats.alternative_searches++;
const tick=()=>{stats.expanded_states++;if(stats.expanded_states>LIMIT.maxExpandedStates)throw new ResourceStop("expanded-state bound");if((stats.expanded_states&1023)===0)deadline();};
const emit=w=>{need(witness(p,w),"alternative witness self-check");deadline();stats.alternative_witness_passes++;return{saved_case_index:ci,parameters:p.slice(),status:"SUPPORTED",method:"ALTERNATIVE_WITNESS",witness:w,complete:true,expanded_states:stats.expanded_states-start};};
// All bounded assignments remain represented. The two odd equations uniquely
// determine v2 and v4 once their preceding pair is fixed; no alternative is lost.
for(let v0=0;v0<19;v0++)for(let k0=0;k0<2;k0++){
tick();if(Math.floor((v0+k0)/10)!==p[6]||p[1]!==((p[0]+p[6])%10)+((v0+p[11])%10))continue;
const r0=(v0+k0)%10;
for(let v1=0;v1<19;v1++)for(let k1=0;k1<2;k1++){
tick();if(Math.floor((v1+k1)/10)!==p[7]||v1<r0||v1>r0+9)continue;
const v2=(v1+k1)%10+(v1+p[12])%10;
if(v2>=19)continue;
for(let k2=0;k2<2;k2++){
tick();if(Math.floor((v2+k2)/10)!==p[8]||p[3]!==((p[2]+p[8])%10)+((v2+p[13])%10))continue;
const r2=(v2+k2)%10;
for(let v3=0;v3<19;v3++)for(let k3=0;k3<2;k3++){
tick();if(Math.floor((v3+k3)/10)!==p[9]||v3<r2||v3>r2+9)continue;
if(!oddGuards(v1,v2,v3)||!upperOddGuard(v1,v2,v3)||!gapGuard(v0,v1,v2,v3,k1))continue;
const v4=(v3+k3)%10+(v3+p[14])%10;
if(v4>=19)continue;
for(let k4=0;k4<2;k4++){
tick();if(Math.floor((v4+k4)/10)!==p[10]||p[5]!==((p[4]+p[10])%10)+((v4+p[15])%10))continue;
return emit([v0,k0,v1,k1,v2,k2,v3,k3,v4,k4]);
}
}
}
}
}
deadline();stats.exhaustive_false_cases++;
return{saved_case_index:ci,parameters:p.slice(),status:"UNSUPPORTED",method:"EXHAUSTIVE_FALSE",witness:null,complete:true,expanded_states:stats.expanded_states-start};
}
let invoked=false;
function filterSavedFifthBySameWitnessGap(rawBase,rawSaved,rawParent,acceptanceBundle){
need(!invoked,"one filter invocation per module instance");
const started=Date.now(),proofs=acceptance(acceptanceBundle),c=context(rawBase,rawSaved,rawParent);
invoked=true;
const bindings={base_sha256:PIN.base,saved_sha256:PIN.saved,parent_sha256:PIN.parent,
generic:proofs.generic,collector:proofs.collector,
inherited_graph_payload_sha256:digest(JSON.stringify(c.parent.graph)),
mathematical_scope:"Necessary SAME-witness finite predicate; no realization or hidden period.",
outer_activation_required:true};
const statistics={parent_nodes:2921,parent_edges:5474,even_edges:c.evenEdges,
referenced_cases:c.used.length,saved_witness_checks:0,saved_witness_passes:0,
alternative_searches:0,alternative_witness_passes:0,exhaustive_false_cases:0,
expanded_states:0,completed_cases:0,retained_edges:0,rejected_edges:0,
rejected_by_column:[0,0,0],old_query_repeated:false,SCC_calls:0,DFA_calls:0,
limits:{...LIMIT}};
const deadline=()=>{if(Date.now()-started>LIMIT.milliseconds)throw new ResourceStop("guard-component wall bound");};
try{
deadline();const cases=[],byIndex=new Map();
for(const ci of c.used){const r=classify(ci,c.saved.support_checks[ci],statistics,deadline);cases.push(r);byIndex.set(ci,r);statistics.completed_cases++;}
const adjacency=Array.from({length:2921},()=>[]),rejected=[];
for(const e of c.edges){
let mask=0;if(e.even)for(let j=0;j<3;j++){const q=byIndex.get(e.cases[j]);need(q&&q.complete,"unclassified live case");if(q.status==="UNSUPPORTED"){need(q.method==="EXHAUSTIVE_FALSE"&&q.witness===null,"only exhaustive false may cut");mask|=1<<j;}}
if(mask){rejected.push({u:e.u,v:e.v,column_mask:mask,case_ids:e.cases.slice()});for(let j=0;j<3;j++)if(mask&(1<<j))statistics.rejected_by_column[j]++;}
else adjacency[e.u].push(e.v);
}
statistics.retained_edges=adjacency.reduce((n,xs)=>n+xs.length,0);statistics.rejected_edges=rejected.length;
need(statistics.retained_edges+statistics.rejected_edges===5474,"exact edge partition");
const ref=c.parent.controls.uniform_reference_six_cycle_product_ids;
need(Array.isArray(ref)&&ref.length===6,"saved uniform control");
for(let i=0;i<6;i++)need(adjacency[ref[i]].includes(ref[(i+1)%6]),"uniform closing edge retained");
deadline();
const result={status:"COMPLETE",adjacency,rejected,cases,statistics,bindings,
inherited_graph:JSON.parse(JSON.stringify(c.parent.graph)),
inherited_metadata_scope:"Unchanged2391 node/history/old-DFA/discovery/rejection payloads are historical input data; the separate adjacency is the new edge relation.",
all2921_vertex_ids_preserved:true,all_inherited_masks_retained:true,
odd_start_edges_unchanged:true,uniform_reference_closing_edges_retained:true,
filter_is_necessary_only:true,lean_exhaustiveness_theorem_claimed:false,
physical_realization_claimed:false,P196_decided:false,
elapsed_ms:Date.now()-started};
const raw=JSON.stringify(result);
if(raw.length>LIMIT.jsonCharacters)throw new ResourceStop("guard output bound");
deadline();return result;
}catch(e){
if(!(e instanceof ResourceStop))throw e;
return{status:"INCOMPLETE",reason:e.message,statistics,bindings,
elapsed_ms:Date.now()-started,adoptable_filter:false,
note:"No adjacency, rejected-edge list or partial case decisions are released. No incomplete search is classified false."};
}
}
return Object.freeze({preflightSavedFifthBySameWitnessGap,filterSavedFifthBySameWitnessGap,pins:PIN,limits:LIMIT});
}
