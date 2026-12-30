function prepare(input,H){
 const {source,audit,api,certificate,forest,suppliers,closure,known_accepted,original_bridge}=input;
 const checks=[],test=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
 test("entire_source_and_audit",pin(H(source),api.source)&&pin(H(audit),api.audit));
 const ep=api.endpoints[0];test("full149_type_six_original_inputs",H(ep.raw_type).bytes===149&&pin(H(ep.raw_type),ep.raw_type_pin)&&source.includes(ep.declaration+" := by")&&eq(ep.arguments,["k","W","d","hW","can","word"])&&audit.includes("example"+ep.raw_type+" := by\n  exact actual_dead_word_impossible k W d hW can word"));
 test("complete144_root_definition_and_audit",H(api.definition.text).bytes===144&&pin(H(api.definition.text),api.definition.pin)&&source.includes(api.definition.text)&&audit.includes("example : deadWords="+api.definition.text.split(":=\n  ")[1]+" := rfl"));
 test("all_seven_concrete_type_examples",forest.dead_roots.length===7&&forest.dead_roots.every(r=>audit.includes("(word : wordPrefix (columnSum d W) 5=["+r.word.join(",")+"]) : False := by"))&&(audit.match(/^example/gm)||[]).length===9);
 test("axiom_audit_and_no_escape",audit.includes("#print axioms "+ep.name)&&!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(source+"\n"+audit));
 test("literal2212_existing_actual_adapter",original_bridge===api.credited_literal_bridge.text&&H(original_bridge).bytes===2212&&pin(H(original_bridge),api.credited_literal_bridge.pin)&&source.includes(original_bridge));
 test("original_complete_inverse_checked",source.includes("CheckedRows certificate prefixPredecessors")&&source.includes("checkedRows_closed certificate_rows hit member"));
 test("all_initial_uses_accepted_checkInitial_sound",source.includes("∀ p ∈ deadWords, checkInitial certificate 3 p=true")&&source.includes("obtain ⟨r,hit,bound⟩ := checkInitial_sound")&&source.includes("exact actual_bounded_rank_impossible 4 r (by omega) k W d hW can hit"));
 for(const s of suppliers)test("whole_accepted_supplier:"+s.key,pin(H(s.body),s.pin));
 for(const f of api.complete_imported_interfaces){const s=suppliers.find(x=>x.module===f.module);test("full_imported_header:"+f.name,!!s&&pin(s.pin,f.source)&&s.body.includes(f.declaration+" :="));}
 const original=new Map(known_accepted.map(x=>[x.module,x]));
 test("106_accepted_pairs_preserved",closure.providers.length===106&&closure.providers.every(x=>{const b=original.get(x.module);return !!b&&pin(x.source,b.source)&&pin(x.object,b.object)&&eq(x.imports,b.imports);}));
 const map=new Map(closure.providers.map(r=>[r.module,r])),seen=new Set(),active=new Set(),faults=[];
 function visit(n){if(["Std","Init","Lean"].includes(n))return;if(active.has(n)){faults.push("cycle:"+n);return;}if(seen.has(n))return;const r=map.get(n);if(!r){faults.push("missing:"+n);return;}active.add(n);r.imports.forEach(visit);active.delete(n);seen.add(n);}closure.direct_imports.forEach(visit);
 test("106_reachable_zero_pending",seen.size===106&&!faults.length&&closure.pending_dependency_count===0,{reachable:seen.size,faults});
 const code=q=>q.reduce((a,d)=>19*a+d,1);
 function lookup(t,q){if(!t)return null;const c=code(q);return c<t.code?lookup(t.left,q):t.code<c?lookup(t.right,q):eq(q,t.word)?t.rank:null;}
 function literal(t,d=0){return t?"(.node "+t.code+" ["+t.word.join(",")+"] "+t.rank+"\n"+"  ".repeat(d+1)+literal(t.left,d+1)+"\n"+"  ".repeat(d+1)+literal(t.right,d+1)+")":".empty";}
 function proof(t){return t?"⟨"+proof(t.left)+", (by decide), "+proof(t.right)+"⟩":"True.intro";}
 const flat=[];function walk(t){if(!t)return;walk(t.left);flat.push({word:t.word,rank:t.rank,code:t.code});walk(t.right);}walk(certificate.tree);
 test("whole48_node_tree_and_row_proofs",eq(flat,certificate.ranked)&&flat.length===48&&source.includes("  "+literal(certificate.tree))&&source.includes("  exact "+proof(certificate.tree)));
 function inverse(word){
  let ng=[{word:[],lo:0,hi:0}];for(const v of word){const out=[];for(const s of ng)for(let a=0;a<19;a++)for(let h=0;h<2;h++)if(Math.floor((a+h)/10)===s.hi&&(a+s.lo)%10+(a+h)%10===v)out.push({word:s.word.concat(a),lo:Math.floor((a+s.lo)/10),hi:h});ng=out;}
  const nongrowing=ng.filter(s=>s.word[0]>0).map(s=>s.word);let growing=[];
  if(word[0]>0&&word[0]<=10){const head=word[0]<=9?word[0]+9:9;let states=[{word:[head],lo:Math.floor(head/10),hi:1}];for(const v of word.slice(1)){const out=[];for(const s of states)for(let a=0;a<19;a++)for(let h=0;h<2;h++){const prior=s.word.at(-1);if(Math.floor((prior+h)/10)===s.hi&&(a+s.lo)%10+(prior+h)%10===v)out.push({word:s.word.concat(a),lo:Math.floor((a+s.lo)/10),hi:h});}states=out;}growing=states.filter(s=>[0,1].some(h=>Math.floor((s.word.at(-1)+h)/10)===s.hi)).map(s=>s.word);}
  return{nongrowing,growing,all:nongrowing.concat(growing)};
 }
 let edges=0,leaves=0,growingEdges=0;
 for(const row of forest.graph){
  const computed=inverse(row.target),rank=lookup(certificate.tree,row.target);
  test("complete_full_inverse_and_rank:"+row.target.join(","),eq(computed.all,row.all)&&eq(computed.nongrowing,row.nongrowing)&&eq(computed.growing,row.growing)&&rank!==null&&computed.all.every(q=>{const r=lookup(certificate.tree,q);return r!==null&&r<rank;}));
  edges+=computed.all.length;growingEdges+=computed.growing.length;if(!computed.all.length)leaves++;
 }
 test("all48_source_shapes",flat.every(r=>r.code===code(r.word)&&r.word.length===5&&r.word.every(v=>Number.isInteger(v)&&0<=v&&v<=18)&&(r.word[0]!==r.word[4]||r.word[1]!==r.word[3])));
 test("all_seven_root_lookups_at_most3",forest.dead_roots.every(r=>lookup(certificate.tree,r.word)===r.rank&&r.rank<=3));
 test("open_frontiers_not_excluded",[[10,8,16,9,9],[12,6,4,18,18]].every(q=>lookup(certificate.tree,q)===null));
 const reached=new Set(),queue=forest.dead_roots.map(r=>r.word),graphMap=new Map(forest.graph.map(r=>[r.target.join(","),r]));
 while(queue.length){const q=queue.shift(),key=q.join(",");if(reached.has(key))continue;reached.add(key);const r=graphMap.get(key);if(!r){faults.push("frontier:"+key);continue;}r.all.forEach(x=>queue.push(x));}
 test("complete48_nodes41_edges21_leaves",forest.graph.length===48&&reached.size===48&&edges===41&&leaves===21&&!faults.length,{nodes:forest.graph.length,edges,leaves,growingEdges});
 const current=inverse([3,9,10,13,18]),retained=current.all.filter(q=>!forest.dead_roots.some(r=>eq(r.word,q)));
 test("exact_two_remaining_F_sources",eq(retained,[[1,9,15,6,9],[12,6,4,18,18]]),retained);
 test("native_pending",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0);
 const failed=checks.filter(x=>!x.pass);
 return{schema:"P196_ROOT95_A0_C1_AUTHOR_PREPARATION_V1",status:"SOURCE_ONLY_UNCOMPILED",passed:checks.length-failed.length,failed:failed.length,checks,source:H(source),audit:H(audit),retained_F_sources:retained,certificate:{nodes:48,edges,leaves,growingEdges,roots:forest.dead_roots},qualifications:["Author preparation only; no independent or native verification.","The2212-byte actual adapter is literal prior work and receives no new proof credit.","The two remaining frontier words are not excluded or asserted to occur."],native_invocations:0,accepted_provider_replays:0,p196_resolved:false};
}
if(typeof module!=="undefined")module.exports={prepare};
