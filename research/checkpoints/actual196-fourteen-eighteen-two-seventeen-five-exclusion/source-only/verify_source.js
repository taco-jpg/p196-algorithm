function prepare(input,H){
 const {source,audit,api,closure,certificate,graph,suppliers,known_accepted}=input;
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&(a.git_blob??a.blob)===(b.git_blob??b.blob);
 test("whole_source_pin",pin(H(source),api.source));
 test("whole_audit_pin",pin(H(audit),api.audit));
 const ep=api.endpoints[0];
 test("one_full_152_byte_six_input_type",api.endpoints.length===1&&(source.match(/^theorem /gm)||[]).length===1&&H(ep.raw_type).bytes===152&&pin(H(ep.raw_type),ep.raw_type_pin)&&source.includes(ep.declaration+" := by")&&eq(ep.arguments,["k","W","d","hW","can","word"]));
 test("whole_imported_type_example",audit.includes("example"+ep.raw_type+" := by\n  exact "+ep.local_name+" "+ep.arguments.join(" ")));
 test("public_axiom_audit",audit.includes("#print axioms "+ep.name));
 test("no_proof_escape_or_local_original_redefinition",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(source+"\n"+audit)&&!/^def (prefixPredecessors|Canonical|orbit|nextColumns)/m.test(source));
 test("uses_original_complete_inverse",source.includes("CheckedRows certificate prefixPredecessors")&&source.includes("actual_mem_prefixPredecessors q K 5 ad (by decide) room"));
 test("accepted_generic_certificate_reused",source.includes("checkedRows_closed certificate_rows hit member")&&source.includes("lookup_all certificate_shape selected"));
 test("same_actual_predecessor",source.includes("Direct196Overflow.ZeroGapASecondActual.previous_columns k W d clock can")&&source.includes("let q := columnSum e K")&&source.includes("(k-1) K e wide earlier selected"));
 test("full_map_to_exact_five_prefix",source.includes("have image := image_five q (columnSum d W) K W (by omega) join")&&source.includes("rw [image] at member"));
 test("source_width_five_boundary_repaired_by_symmetry",source.includes("have room : 5≤K := by omega")&&source.includes("by_cases boundary : K=5")&&source.includes("change q 0≠q 4 ∨ q 1≠q 3 at notSymmetric")&&source.includes("have first := ad.2.2.2.1 0 (by omega)")&&source.includes("have second := ad.2.2.2.1 1 (by omega)"));
 test("rank_induction_not_finite_clock_bound",source.includes("induction bound with")&&source.includes("intro r below k W d hW can hit")&&source.includes("exact ih s (by omega) (k-1) K e wide earlier selected")&&source.includes("apply actual_bounded_rank_impossible 7 6 (by decide) k W d hW can"));
 for(const s of suppliers)test("whole_original_supplier:"+s.key,pin(H(s.body),s.pin));
 for(const f of api.complete_imported_interfaces){const s=suppliers.find(x=>x.module===f.module);test("complete_imported_header:"+f.name,!!s&&pin(s.pin,f.source)&&s.body.includes(f.declaration+" :="));}
 const known=new Map(known_accepted.map(r=>[r.module,r]));
 test("106_accepted_pairs_literal",closure.providers.length===106&&closure.providers.every(r=>{const b=known.get(r.module);return !!b&&pin(r.source,b.source)&&pin(r.object,b.object)&&eq(r.imports,b.imports);}));
 const modules=new Map(closure.providers.map(r=>[r.module,r])),seen=new Set(),active=new Set(),faults=[];
 function visit(m){if(["Std","Init","Lean"].includes(m))return;if(active.has(m)){faults.push("cycle:"+m);return;}if(seen.has(m))return;const r=modules.get(m);if(!r){faults.push("missing:"+m);return;}active.add(m);r.imports.forEach(visit);active.delete(m);seen.add(m);}
 closure.direct_imports.forEach(visit);
 test("minimal_accepted_closure_no_pending",seen.size===106&&modules.size===106&&faults.length===0&&closure.pending_dependency_count===0,{reachable:seen.size,faults});
 const code=w=>w.reduce((a,d)=>19*a+d,1),rows=certificate.ranked,map=new Map(rows.map(r=>[r.word.join(","),r]));
 function lookup(t,w){if(!t)return null;const k=code(w);if(k<t.code)return lookup(t.left,w);if(t.code<k)return lookup(t.right,w);return eq(w,t.word)?t.rank:null;}
 function lit(t,depth=0){if(!t)return".empty";return"(.node "+t.code+" ["+t.word.join(",")+"] "+t.rank+"\n"+"  ".repeat(depth+1)+lit(t.left,depth+1)+"\n"+"  ".repeat(depth+1)+lit(t.right,depth+1)+")";}
 function proof(t){if(!t)return"True.intro";return"⟨"+proof(t.left)+", (by decide), "+proof(t.right)+"⟩";}
 test("entire_balanced_certificate_literal",source.includes("private def certificate : RankTree :=\n  "+lit(certificate.tree))&&lit(certificate.tree)===certificate.literal);
 test("all_51_original_checkRow_proofs",source.includes("  exact "+proof(certificate.tree))&&proof(certificate.tree)===certificate.checked_proof&&rows.length===51&&map.size===51);
 const visited=[],walk=t=>{if(!t)return;walk(t.left);visited.push(t);walk(t.right);};walk(certificate.tree);
 test("tree_contains_exact_unique_word_rank_rows",visited.length===51&&eq(visited.map(({word,rank,code})=>({word,rank,code})),rows)&&rows.every(r=>r.code===code(r.word)&&lookup(certificate.tree,r.word)===r.rank));
 function inverse(word){
  const no=(xs,l,h)=>{if(!xs.length)return[[]];const[v,...tail]=xs,out=[];for(let x=0;x<19;x++)for(let e=0;e<2;e++)if(Math.floor((x+e)/10)===h&&(x+l)%10+(x+e)%10===v)for(const q of no(tail,Math.floor((x+l)/10),e))out.push([x,...q]);return out;};
  const grow=(xs,prev,l,h)=>{if(!xs.length)return[0,1].some(e=>Math.floor((prev+e)/10)===h)?[[]]:[];const[v,...tail]=xs,out=[];for(let x=0;x<19;x++)for(let e=0;e<2;e++)if(Math.floor((prev+e)/10)===h&&(x+l)%10+(prev+e)%10===v)for(const q of grow(tail,x,Math.floor((x+l)/10),e))out.push([x,...q]);return out;};
  const nongrowing=no(word,0,0).filter(q=>q[0]>0),v=word[0];let growing=[];
  if(word.length&&v>0&&v<=10){const x=v<=9?v+9:9;growing=grow(word.slice(1),x,Math.floor(x/10),1).map(q=>[x,...q]);}
  return{nongrowing,growing,all:nongrowing.concat(growing)};
 }
 let ngEdges=0,gEdges=0,leaves=0;
 for(const node of graph){
  const got=inverse(node.target),r=map.get(node.target.join(","));
  test("complete_original_inverse_row:"+node.target.join(","),eq(got.nongrowing,node.nongrowing)&&eq(got.growing,node.growing)&&eq(got.all,node.all));
  test("strict_rank_all_predecessors:"+node.target.join(","),!!r&&got.all.every(q=>{const s=lookup(certificate.tree,q);return s!==null&&s<r.rank;}));
  ngEdges+=got.nongrowing.length;gEdges+=got.growing.length;if(!got.all.length)leaves++;
 }
 test("all_51_nonsymmetric_five_words",rows.every(r=>r.word.length===5&&r.word.every(x=>Number.isInteger(x)&&x>=0&&x<=18)&&(r.word[0]!==r.word[4]||r.word[1]!==r.word[3])));
 test("root_rank_six_original_target",lookup(certificate.tree,[14,18,2,17,5])===6&&certificate.root===6);
 test("complete_graph_totals",graph.length===51&&ngEdges===40&&gEdges===10&&leaves===19,{nodes:graph.length,ngEdges,gEdges,leaves});
 const reachable=new Set(),queue=[[14,18,2,17,5]],graphMap=new Map(graph.map(r=>[r.target.join(","),r]));
 while(queue.length){const q=queue.shift(),key=q.join(",");if(reachable.has(key))continue;reachable.add(key);const r=graphMap.get(key);if(!r){faults.push("graph_missing:"+key);continue;}r.all.forEach(x=>queue.push(x));}
 test("no_truncated_frontier_or_unused_nodes",reachable.size===51&&faults.length===0);
 test("no_native_claim",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0);
 const failed=checks.filter(r=>!r.pass);
 return{schema:"P196_ROOT95_A0_B1_C0_AUTHOR_PREPARATION_V1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,source:H(source),audit:H(audit),certificate_totals:{nodes:51,root_rank:6,ngEdges,gEdges,leaves},qualifications:["Author preparation only; no independent or native verification.","Original complete prefixPredecessors rows are checked in Lean; the untrusted tree generator is not a proof.","The proof adapter uses actual predecessor semantics and width5 symmetry to preserve own width>=6 at every rank descent.","The fifth14 branch remains open."],native_invocations:0,accepted_provider_builds:0,accepted_provider_replays:0,p196_resolved:false};
}
if(typeof module!=="undefined")module.exports={prepare};
