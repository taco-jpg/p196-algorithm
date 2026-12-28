(function(X,I,G){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),J=k=>JSON.parse(X[k]),canon=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),norm=es=>es.map(canon).sort((a,b)=>a.path.localeCompare(b.path)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const[role,pin]of Object.entries(I.inputs)){const p=G.textPin(X[role]);for(const k of["git_blob","sha256","bytes"])check("full input "+role+" "+k,p[k]===pin[k]);}
 const plan=J("canonicalPlan"),created=J("treeReceipt"),alias=J("aliasResolution"),commit=J("commitReceipt").readback,packet=J("packet"),nodes={};
 for(const r of created.records)if(r.readback)nodes[r.sha]={body:r.readback,route:"DIRECT_SHA"};
 for(const r of alias.observations)if(r.complete)nodes[r.expected]={body:r.complete,route:r.route};
 check("candidate exact",commit.sha===I.candidate);check("tree exact",commit.tree.sha===plan.tree&&commit.tree.sha===I.tree);
 check("sole fixed parent",commit.parents.length===1&&commit.parents[0].sha===plan.parent.commit&&plan.parent.commit===packet.fixed_parent.commit);
 check("complete actual nodes",Object.keys(nodes).length===plan.node_count&&plan.changed_nodes.length===plan.node_count);
 check("exact additive inventory",plan.writes.length===plan.writes.length&&packet.total_additions===plan.writes.length);
 check("no opaque aliases or grafts",plan.opaque_aliases===0&&plan.grafts.length===0);
 check("no duplicate creates",created.duplicate_creates===0&&created.records.length===plan.node_count&&new Set(created.records.map(r=>r.sha)).size===plan.node_count);
 const writes=[...packet.candidate_additions_excluding_packet,{path:packet.packet_path,mode:"100644",type:"blob",pin:I.inputs.packet}],expected=new Map(writes.map(w=>[w.path,w]));
 check("packet complete leaf inventory",expected.size===plan.writes.length);
 for(const n of plan.changed_nodes){
  const actual=nodes[n.after_sha];check("actual node exists "+n.path,!!actual);if(!actual)continue;
  check("untruncated actual node "+n.path,actual.body.truncated===false);
  check("canonical actual hash "+n.path,G.treeHash(actual.body.tree)===n.after_sha);
  check("response identity route "+n.path,actual.body.sha===n.after_sha||(n.path===""&&actual.route==="ROOT_COMMIT_ALIAS"&&actual.body.sha===commit.sha&&commit.tree.sha===n.after_sha));
  check("exact complete entries "+n.path,eq(norm(actual.body.tree),norm(n.entries)));
  if(n.before_sha){const old=plan.parent_nodes[n.before_sha];check("parent complete "+n.path,old&&!old.truncated&&G.treeHash(old.tree)===n.before_sha);const changedChild=new Set(plan.writes.filter(w=>w.path.startsWith(n.path?n.path+"/":"")).map(w=>w.path.slice(n.path?n.path.length+1:0).split("/")[0]));for(const e of old.tree){const after=actual.body.tree.find(q=>q.path===e.path);check("preserve inherited entry "+n.path+"/"+e.path,!!after&&(changedChild.has(e.path)||eq(canon(after),canon(e))));}}
 }
 function resolve(path){let node=nodes[plan.tree]?.body;const parts=path.split("/");for(let i=0;i<parts.length;i++){const e=node?.tree.find(e=>e.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")return null;node=nodes[e.sha]?.body||plan.parent_nodes[e.sha];}return null;}
 for(const w of plan.writes){const e=resolve(w.path),expectedLeaf=expected.get(w.path);check("physical leaf exists "+w.path,!!e);check("physical leaf exact "+w.path,!!e&&e.mode===w.mode&&e.type===w.type&&e.sha===w.sha);check("packet leaf exact "+w.path,!!expectedLeaf&&expectedLeaf.pin.git_blob===w.sha&&expectedLeaf.pin.bytes===w.bytes);if(e?.size!==undefined)check("actual metadata size "+w.path,e.size===w.bytes);}
 check("two runtime paths",packet.runtime_paths.length===2);
 for(const r of packet.runtime_paths){const e=resolve(r.path);check("runtime "+r.role+" actual leaf",e?.sha===r.pin.git_blob&&e.mode==="100644");}
 check("no unresolved metadata",alias.pending.length===0&&alias.complete_nodes===plan.node_count);
 check("no canonical recreation",alias.tree_recreations===0);
 check("no ref or proof action",packet.ref_mutations===0&&packet.compiler_checker_replay_calls===0&&packet.original_or_log_requests===0);
 return{schema:"p196.e8.fifth-intake04-large-collector.canonical-checks.v1",candidate:I.candidate,tree:I.tree,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,additions:plan.writes.length,complete_nodes:plan.node_count,runtime_paths:2,canonical_alias_qualification:alias.qualification,ref_mutations:0,tree_recreations:0};
})