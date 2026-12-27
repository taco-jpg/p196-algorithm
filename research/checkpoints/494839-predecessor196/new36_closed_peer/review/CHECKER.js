function reviewCodeOneThrough45(v,H,parseTree){
"use strict";
const checks=[], ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pin=H.pin, norm=s=>s.trim(), sorted=xs=>xs.slice().sort((a,b)=>a-b);
const rowKey=q=>JSON.stringify(q), unique=xs=>new Set(xs).size===xs.length;
const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
const A=v.api.value,I=v.sourceIndex.value,D=v.data.value,B=v.bindings.value,X=v.input.value,P=v.prior.value;
const sources=new Map(v.sources.map(a=>[a.pin.git_blob,a]));
const ns="W20ScalarT240.Terminal22Selected16CodeOneThirdThrough45";
const own=new Map(A.own.map(r=>[r.name,r]));
const called=name=>A.called.find(r=>r.name===name);
const decl=name=>{const r=own.get(name);if(!r)throw Error("Missing own record "+name);return r;};
for(const [key,a] of Object.entries(v.artifacts))ck("identity.artifact."+key,eq(pin(a.text),a.pin));
ck("inventory.counts",A.own.length===360&&A.called.length===52&&A.source_inventory.length===43&&I.sources.length===22);
ck("inventory.subject_bytes",I.sources.reduce((a,x)=>a+x.bytes,0)===234290);
for(const r of A.source_inventory){
 const a=sources.get(r.git_blob);
 ck("identity.source."+r.module,!!a&&eq(pin(a.text),{git_blob:r.git_blob,bytes:r.bytes,sha256:r.sha256}));
 ck("identity.source_inventory_path."+r.module,!!v.index.value.files.find(f=>f.path===r.path&&f.git_blob===r.git_blob&&f.bytes===r.bytes&&f.sha256===r.sha256));
}
const cache=new Map();
for(const r of [...A.own,...A.called]){
 const tag=r.role+"."+r.qualified_name,a=sources.get(r.source.git_blob),t=a?.text;
 ck("api.source."+tag,!!a&&eq(a.pin,r.source));
 ck("api.reconstruction."+tag,r.type+r.separator+r.body===r.full);
 ck("api.full_pin."+tag,eq(pin(r.full),r.full_pin));
 ck("api.type_pin."+tag,eq(pin(r.type),r.type_pin));
 ck("api.body_pin."+tag,eq(pin(r.body),r.body_pin));
 if(!cache.has(r.source.git_blob))cache.set(r.source.git_blob,H.utf8(t));
 const bytes=cache.get(r.source.git_blob),fullBytes=H.utf8(r.full);
 ck("api.byte_span."+tag,r.end_byte-r.start_byte===fullBytes.length&&fullBytes.every((b,j)=>bytes[r.start_byte+j]===b));
 ck("api.source_path."+tag,A.source_inventory.some(x=>x.path===r.source_file&&x.module===r.module&&x.git_blob===r.source.git_blob));
 ck("api.full_name."+tag,new RegExp("^(?:private )?(?:theorem|lemma|def|abbrev|inductive|structure) "+r.name+"(?:\\b| )").test(r.full));
 if(/^(?:private )?(?:theorem|lemma) /.test(r.full))ck("api.proof_boundary."+tag,r.separator.trim()===":="&&r.body.trimStart().startsWith("by"));
 if(r.name==="norm")ck("api.norm_outer_signature",r.type==="def norm : List Nat → Nat → List Nat × Nat"&&r.separator==="\n"&&r.body.startsWith("  | []"));
}
let printCount=0;
for(const r of I.sources){
 const a=sources.get(r.git_blob),t=a.text;
 const im=[...t.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
 const names=[...t.matchAll(/^(?:private )?(?:theorem|lemma|def|abbrev|inductive|structure) ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
 const prints=[...t.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
 ck("subject.imports."+r.module,eq(im,r.imports));
 ck("subject.direct_imports_available."+r.module,im.every(x=>A.source_inventory.some(y=>y.module===x)));
 ck("subject.namespace."+r.module,t.includes("namespace "+ns+"\n")&&r.namespace===ns);
 ck("subject.declarations."+r.module,eq(names,r.declarations)&&eq(names,A.own.filter(x=>x.module===r.module).map(x=>x.name)));
 ck("subject.prints."+r.module,eq(prints.map(x=>x.startsWith("W20")?x:ns+"."+x),r.prints));
 ck("subject.no_escape."+r.module,!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b|#eval|#run/.test(t));
 ck("subject.status."+r.module,r.source_status==="NOT_INVOKED");
 const ownRecords=A.own.filter(x=>x.module===r.module);
 ck("subject.complete_body_segments."+r.module,ownRecords.every(x=>t.includes(x.full)));
 printCount+=prints.length;
}
ck("subject.print_count",printCount===174);
ck("original.status",D.status==="COMPLETE");
ck("original.counts",D.nodes.length===1221&&D.edges.length===2256&&D.witnesses.length===288&&D.context_table.length===36&&D.root_summaries.length===36);
ck("original.source_data",eq(D.provenance.source_data,v.prior.pin));
ck("original.input_contexts",eq(D.context_table,X.context_table));
ck("original.prior_endpoint_join",eq(X.roots.map(r=>r.prefix),P.layers.find(l=>l.phase===36).rows));
ck("original.prior_Lean_endpoint_join",eq(JSON.parse(called("pAt36").body),P.layers.find(l=>l.phase===36).rows));
ck("original.no_native",D.qualification.native==="NOT_INVOKED");
const nodes=new Map(D.nodes.map(n=>[n.id,n])),edges=new Map(D.edges.map(e=>[e.id,e])),contexts=new Map(D.context_table.map(c=>[c.id,c]));
ck("graph.unique_nodes",nodes.size===1221);
ck("graph.unique_edges",edges.size===2256);
ck("graph.node_order",D.nodes.every((n,i)=>n.id===i));
ck("graph.edge_order",D.edges.every((e,i)=>e.id===i));
const outgoing=new Map(),incomingContexts=new Map();
const edgeProjection=[];
for(const e of D.edges){
 const n=nodes.get(e.source_id),dst=e.target_id===null?null:nodes.get(e.target_id);
 ck("graph.edge."+e.id+".source",!!n&&e.phase===n.phase&&e.phase>=36&&e.phase<=44);
 ck("graph.edge."+e.id+".bit",e.eta===0||e.eta===1);
 ck("graph.edge."+e.id+".same_source_context",eq(e.source_context_ids,n?.context_ids));
 ck("graph.edge."+e.id+".saved_acceptance",(e.target_id!==null)===(e.partial_edge.value&&e.target_guard.value));
 ck("graph.edge."+e.id+".saved_check_fields",eq(Object.keys(e.partial_edge.checks),["phase_lt240","source_nonempty","source_bound","target_bound","inward_bound","high_exit_equal","moving_head","destination_equal"]));
 ck("graph.edge."+e.id+".saved_partial_conjunction",e.partial_edge.value===Object.values(e.partial_edge.checks).every(Boolean));
 const es=outgoing.get(e.source_id)||[];es.push(e);outgoing.set(e.source_id,es);
 if(dst){
  ck("graph.edge."+e.id+".same_target",dst.phase===e.phase+1&&eq(dst.prefix,e.destination));
  ck("graph.edge."+e.id+".complete_context_transfer",eq(e.carried_context_ids,n.context_ids)&&e.carried_context_ids.every(c=>dst.context_ids.includes(c)));
  const cs=incomingContexts.get(dst.id)||new Set();e.carried_context_ids.forEach(c=>cs.add(c));incomingContexts.set(dst.id,cs);
 } else ck("graph.edge."+e.id+".no_rejected_context",e.carried_context_ids.length===0&&e.target_id===null);
 edgeProjection.push({id:e.id,source_id:e.source_id,eta:e.eta,target_id:e.target_id,source_context_ids:e.source_context_ids,carried_context_ids:e.carried_context_ids});
}
for(const n of D.nodes){
 const es=outgoing.get(n.id)||[];
 ck("graph.node."+n.id+".depth",n.phase>=36&&n.phase<=45&&n.prefix.length===13-Math.floor((n.phase-21)/4));
 ck("graph.node."+n.id+".context_ids",n.context_ids.length>0&&unique(n.context_ids)&&n.context_ids.every(c=>contexts.has(c)));
 ck("graph.node."+n.id+".both_bits",n.phase===45?es.length===0:es.length===2&&eq(sorted(es.map(e=>e.eta)),[0,1]));
 if(n.phase>36)ck("graph.node."+n.id+".exact_incoming_union",eq(sorted(n.context_ids),sorted([...(incomingContexts.get(n.id)||[])])));
}
for(let i=0;i<36;i++){
 const x=X.roots[i],c=D.context_table[i],n=nodes.get(i),r=D.root_summaries[i];
 ck("root."+i+".same_initial",x.id===i&&c.id===i&&c.root===i&&c.endpoint_index===i&&c.code===1&&c.phase===36&&
  eq(x.prefix,n.prefix)&&eq(n.prefix,c.prefix)&&eq(r.prefix,n.prefix)&&eq(n.context_ids,[i])&&eq(x.context_ids,[i]));
 ck("root."+i+".source_provenance",c.source_data===v.prior.pin.git_blob);
 const terminal=D.nodes.filter(n=>n.phase===45&&n.context_ids.includes(i)).map(n=>n.id);
 ck("root."+i+".terminal_projection",eq(r.terminal_ids,terminal));
 ck("root."+i+".saved_classification",r.status===(terminal.length?"SURVIVES_THROUGH45":"DEAD_BY45"));
 ck("root."+i+".last_phase",r.last_reachable_phase===Math.max(...D.nodes.filter(n=>n.context_ids.includes(i)).map(n=>n.phase)));
}
const deadRoots=D.root_summaries.filter(r=>r.status==="DEAD_BY45").map(r=>r.root),liveRoots=D.root_summaries.filter(r=>r.status==="SURVIVES_THROUGH45").map(r=>r.root);
ck("root.partition_counts",deadRoots.length===22&&liveRoots.length===14);
ck("root.binding_dead_ids",eq(B.dead_root_ids,deadRoots));
ck("root.binding_live_ids",eq(B.live_root_ids,liveRoots));
ck("root.initial_order",eq(B.initial36,D.root_summaries.map(r=>r.prefix)));
ck("root.live_order",eq(B.live36,D.root_summaries.filter(r=>liveRoots.includes(r.root)).map(r=>r.prefix)));
const witnessPairs=new Set(),witnessRows=[];
for(let i=0;i<D.witnesses.length;i++){
 const w=D.witnesses[i],c=contexts.get(w.context_id);
 ck("witness."+i+".exact_context",!!c&&w.root===c.root&&w.endpoint_index===c.endpoint_index&&w.code===c.code&&w.source_data===c.source_data&&liveRoots.includes(w.root));
 ck("witness."+i+".length",w.edge_ids.length===9);
 let current=w.root;
 for(let j=0;j<w.edge_ids.length;j++){
  const e=edges.get(w.edge_ids[j]);
  ck("witness."+i+".link."+j,!!e&&e.phase===36+j&&e.source_id===current&&e.target_id!==null&&e.carried_context_ids.includes(w.context_id));
  current=e?.target_id;
 }
 const n=nodes.get(current);
 ck("witness."+i+".terminal",current===w.terminal_id&&n?.phase===45&&eq(n.prefix,w.terminal_prefix));
 const key=w.context_id+":"+w.terminal_id;ck("witness."+i+".unique",!witnessPairs.has(key));witnessPairs.add(key);
 witnessRows.push({context_id:w.context_id,root:w.root,terminal_id:w.terminal_id,edge_ids:w.edge_ids});
}
const allTerminalPairs=D.nodes.filter(n=>n.phase===45).flatMap(n=>n.context_ids.map(c=>c+":"+n.id));
ck("witness.exact_terminal_context_cover",allTerminalPairs.length===288&&allTerminalPairs.every(k=>witnessPairs.has(k)));
ck("witness.bindings_exact",eq(B.original_witnesses,D.witnesses));
ck("binding.original_counts",eq(B.original_counts,D.counts));
const deadNode=n=>n.context_ids.some(c=>deadRoots.includes(contexts.get(c).root));
const inOrder=t=>t===null?[]:[...inOrder(t[0]),t[1],...inOrder(t[2])];
const layerProjection=[];
for(let s=36;s<=45;s++){
 const l=D.layers.find(x=>x.phase===s),b=B.layers.find(x=>x.phase===s),nsrc=D.nodes.filter(n=>n.phase===s);
 ck("layer."+s+".exact_ids",eq(l.node_ids,nsrc.map(n=>n.id))&&eq(b.full_node_ids,l.node_ids));
 const dead=nsrc.filter(deadNode),fullRows=nsrc.map(n=>n.prefix).slice().sort(cmp),deadRows=dead.map(n=>n.prefix).slice().sort(cmp);
 ck("layer."+s+".dead_ids",eq(b.dead_node_ids,dead.map(n=>n.id)));
 ck("layer."+s+".full_literals",eq(b.full_rows,fullRows)&&unique(fullRows.map(rowKey)));
 ck("layer."+s+".dead_literals",eq(b.dead_rows,deadRows)&&unique(deadRows.map(rowKey)));
 for(const family of ["full","dead"]){
  const rows=family==="full"?fullRows:deadRows;
  ck("finite."+family+s+".At_literal",eq(JSON.parse(decl(family+"At"+s).body),rows));
  ck("finite."+family+s+".tree_literal",eq(inOrder(parseTree(decl(family+"Tree"+s))),rows));
  ck("finite."+family+s+".forest_leaf",norm(decl(family+"Forest"+s).body)===".leaf "+family+"Tree"+s);
  ck("finite."+family+s+".members_type",norm(decl(family+"_members"+s).type)==="theorem "+family+"_members"+s+" : forestMembers "+family+"Forest"+s+"="+family+"At"+s);
  ck("finite."+family+s+".members_proof",norm(decl(family+"_members"+s).body)==="by\n  rfl");
 }
 for(const n of dead)for(const e of outgoing.get(n.id)||[])if(e.target_id!==null)ck("dead_closure.edge."+e.id,deadNode(nodes.get(e.target_id)));
 layerProjection.push({phase:s,full_nodes:nsrc.length,dead_nodes:dead.length,full_node_ids:l.node_ids,dead_node_ids:b.dead_node_ids});
}
ck("terminal.full93_dead0",B.layers.at(-1).full_rows.length===93&&B.layers.at(-1).dead_rows.length===0);
ck("finite.initial_literal",eq(JSON.parse(decl("initial36").body),B.initial36));
ck("finite.live_literal",eq(JSON.parse(decl("live36").body),B.live36));
const partitionProjection=[];
function rightAppend(names){let t=names.at(-1);for(let i=names.length-2;i>=0;i--)t="("+names[i]+" ++ "+t+")";return t;}
function appendProof(s,names,proofs,dst){let t=proofs.at(-1);for(let i=names.length-2;i>=0;i--)t="(PrefixTreeForest.append_sources "+s+" "+names[i]+" "+rightAppend(names.slice(i+1))+" "+dst+" (guard "+(s+1)+") "+proofs[i]+" "+t+")";return t;}
let partCount=0;
for(let s=36;s<45;s++)for(const family of ["full","dead"]){
 const layer=B.layers.find(x=>x.phase===s),rows=layer[family+"_rows"],parts=B.partitions.filter(p=>p.phase===s&&p.family===family),names=[],proofs=[];
 ck("partition."+family+s+".count",parts.length===Math.ceil(rows.length/16));
 for(let i=0;i<parts.length;i++){
  const p=parts[i],n=family+"Part"+s+"_"+String(i).padStart(3,"0"),th=family+"PartStep"+s+"_"+String(i).padStart(3,"0"),dst=family+"Forest"+(s+1);
  ck("partition."+th+".scope",p.index===i&&p.start===16*i&&p.maximum_rows===16&&p.definition===n&&p.theorem===th);
  ck("partition."+th+".literal",eq(p.rows,rows.slice(16*i,16*i+16))&&eq(JSON.parse(decl(n).body),p.rows));
  ck("partition."+th+".full_type",norm(decl(th).type)==="theorem "+th+" :\n    forestStepClaim "+s+" "+n+" "+dst+" (guard "+(s+1)+")");
  ck("partition."+th+".explicit_unfold",norm(decl(th).body)==="by\n  unfold forestStepClaim\n  decide +kernel");
  names.push(n);proofs.push(th);partCount++;
  partitionProjection.push({phase:s,family,index:i,source_rows:p.rows.length,source_definition:n,theorem:th,target:dst});
 }
 const th=family+"Step"+s,dst=family+"Forest"+(s+1);
 ck("assembly."+th+".type",norm(decl(th).type)==="theorem "+th+" :\n    forestStepClaim "+s+" "+family+"At"+s+" "+dst+" (guard "+(s+1)+")");
 const expected=!names.length?"by\n  unfold forestStepClaim\n  intro c\n  rfl":names.length===1?"by\n  exact "+proofs[0]:"by\n  change forestStepClaim "+s+" "+rightAppend(names)+" "+dst+" (guard "+(s+1)+")\n  exact "+appendProof(s,names,proofs,dst);
 ck("assembly."+th+".complete_right_associated_proof",norm(decl(th).body)===expected);
 ck("assembly."+th+".all_rows",eq(parts.flatMap(p=>p.rows),rows));
}
ck("partition.total",partCount===123&&B.partitions.length===123);
ck("finite.dead_empty_statement",norm(decl("dead_empty45").type)==="theorem dead_empty45 : deadAt45=[]");
ck("finite.dead_empty_body",norm(decl("dead_empty45").body)==="by rfl");
ck("finite.initial_full_cover_statement",norm(decl("initial_full_cover").type)==="theorem initial_full_cover :\n    initial36.all (fun q => decide (q∈fullAt36))=true");
ck("finite.initial_partition_statement",norm(decl("initial_partition").type)==="theorem initial_partition :\n    initial36.all (fun q => decide (q∈deadAt36 ∨ q∈live36))=true");
for(const n of ["initial_full_cover","initial_partition","initial36_count","dead36_count","live36_count","terminal45_count"])ck("finite."+n+".kernel_only",norm(decl(n).body)==="by\n  decide +kernel"||norm(decl(n).body)==="by decide +kernel");
const depths=[10,9,9,9,9,8,8,8,8,7],transports=[];
for(const [family,theorem] of [["full","caps_full_from36_to45"],["dead","caps_dead36_excluded"]]){
 const body=decl(theorem).body,matches=[...body.matchAll(/\(caps_forest_forward_mem width rows hc b hb (\d+) \(by decide\)\n        (\d+) \(by decide\) \(by omega\) (\w+) (\w+) \(guard (\d+)\)\n        (\w+) \(hg (\d+) \(by decide\) \(by decide\)\) (\w+)\)/g)];
 ck("actual."+theorem+".nine_calls",matches.length===9);
 for(let j=0;j<9;j++){
  const m=matches[j],s=36+j,prev=j===0?"hentry":"h"+s;
  ck("actual."+theorem+".call."+s,!!m&&+m[1]===s&&+m[2]===depths[j]&&m[3]===family+"At"+s&&m[4]===family+"Forest"+(s+1)&&+m[5]===s+1&&m[6]===prev&&+m[7]===s+1&&m[8]===family+"Step"+s);
  ck("actual."+theorem+".target."+s,body.includes("have h"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+depths[j+1]+"∈"+family+"At"+(s+1)+" := by\n    simpa only ["+family+"_members"+(s+1)+"] using"));
  transports.push({theorem,source_phase:s,source_depth:depths[j],target_phase:s+1,target_depth:depths[j+1],certificate:family+"Step"+s});
 }
 ck("actual."+theorem+".same_guards",body.includes("have hg := caps_guards37_to45 width rows hc b hb hw15 h27 h36"));
}
ck("actual.guard_source",norm(decl("guard").body)==="Terminal22Selected16ResidualThrough45.lateOneGuard");
ck("actual.guard_reuse",decl("caps_guards37_to45").body.includes("Terminal22Selected16ShorterProviders.caps_shorter_guards\n    width rows hc b hb hw15 h27 h36 s"));
ck("actual.guard_depth_equality",decl("caps_guards37_to45").body.includes("have hd : (15-(s-21)/4)-2=13-(s-21)/4 := by omega"));
ck("actual.guard_rewrite",decl("caps_guards37_to45").body.includes("rw [Terminal22Selected16ResidualThrough45.oneGuard_late_eq s hlo hhi] at hg"));
ck("actual.head27_same_row",decl("caps_head27_cover").body.includes("caps_head27_to36\n      width rows hc b hb (by omega) hhead"));
ck("actual.fifth36_derived",decl("caps_head27_cover").body.includes("caps_head27_fifth36\n    width rows hc b hb (by omega) hhead"));
ck("actual.initial_same_literal_order",eq(JSON.parse(decl("initial36").body),JSON.parse(called("pAt36").body)));
ck("actual.dead_disjunction_closed",decl("caps_head27_cover").body.includes("False.elim (caps_dead36_excluded width rows hc b hb hw15 h27 h36 hdead)"));
ck("actual.same_phase45_conjunction",decl("caps_head27_cover").body.includes("exact ⟨hlive,caps_full_from36_to45 width rows hc b hb hw15 h27 h36 hfull⟩"));
ck("actual.pending_same_code",decl("caps_pending_third_one_cover").body.includes("caps_pending_third_one_head27 width rows hc b hb hw15 hcode hmem"));
ck("actual.fresh_alternative_preserved",decl("caps_gate_filtered_code_one_cover").body.includes("caps_gate_filtered_code_one_head27 width rows hc b hb hw15 hcode hcover")&&decl("caps_gate_filtered_code_one_cover").body.includes("exact Or.inl hFresh"));
ck("actual.no_certificate_extra",["caps_head27_cover","caps_pending_third_one_cover","caps_gate_filtered_code_one_cover"].every(n=>!/Certificate|hstep|witness|provider/i.test(decl(n).type)));
const failures=checks.filter(x=>!x.pass);
return {schema:"p196-code1-new36-through45-independent-static-comparison-v1",status:failures.length?"INDEPENDENT_STATIC_FAILURES":"CLOSED_SOURCE_DATA_API_NATIVE_PENDING",
 counts:{checks:checks.length,pass:checks.length-failures.length,failures:failures.length,whole_sources:43,subject_sources:22,own_declarations:360,called_declarations:52,prints:printCount,partitions:partCount,actual_transports:transports.length,
 nodes:D.nodes.length,bit_obligations:D.edges.length,accepted_edges:D.edges.filter(e=>e.target_id!==null).length,witnesses:D.witnesses.length,dead_roots:deadRoots.length,retained_roots:liveRoots.length,terminal_rows:93},
 inputs:{api:v.api.pin,source_index:v.sourceIndex.pin,original_result:v.data.pin,bindings:v.bindings.pin,input:v.input.pin,prior_result:v.prior.pin},
 checks,failures,layer_projection:layerProjection,partition_projection:partitionProjection,actual_transports:transports,root_summaries:D.root_summaries,
 witness_links:witnessRows,saved_edge_links:edgeProjection,
 qualification:{source_only:true,native:"NOT_INVOKED",query_replay:false,finite_predicate_reexecution:false,subject_generator_execution:false,
 guard_values:"Compared recorded fields and links only; no arithmetic predicate or transition evaluated.",
 theorem_scope:"Conditional SAME caps/rows/base,width15; actual pending-third code1 entry or actual head27. Fresh alternative retained.",
 shorter4238:"CONSUMED_OUTCOME_UNOBSERVED_UNTOUCHED",full_transitive_native_closure:"NOT_CLAIMED"}};
}
