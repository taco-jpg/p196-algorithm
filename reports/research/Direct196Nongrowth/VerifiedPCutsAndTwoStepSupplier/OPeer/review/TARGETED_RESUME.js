const checks=[],ledger=input.manualLedger,observations=[];
const J=JSON.stringify,K=J,C=s=>s.replace(/\s+/g,"");
let ordinal=0;
function check(id,ok,details){ordinal++;if(ordinal<=input.retainedPrefix.length){const r=input.retainedPrefix[ordinal-1];if(r.id!==id||r.status!=="PASS")throw Error("retained prefix order "+id);checks.push(r);return;}checks.push({id,status:ok?"PASS":"FAIL",...(details===undefined?{}:{details})});if(!ok)throw Error(id);}
function equal(id,a,b){check(id,J(a)===J(b),J(a)===J(b)?undefined:{actual:a,expected:b});}
function defraw(s,n){const m=new RegExp("^def\\s+"+n+"\\b[^]*?:=","m").exec(s);if(!m)throw Error("missing def "+n);const tail=s.slice(m.index+m[0].length),next=/^\s*(?:private\s+)?(?:theorem|def|namespace|end)\s|^#print\b/m.exec(tail);return tail.slice(0,next?next.index:undefined).trim();}
function parse(raw,isTree=false){
 const re=isTree?/RankTree\.node|RankTree\.empty|\d+|[\[\](),]/g:/\d+|[\[\](),]/g;let a=[],end=0,m,pos=0;
 while((m=re.exec(raw))){if(raw.slice(end,m.index).trim())throw Error("unexpected literal");a.push(m[0]);end=re.lastIndex;}if(raw.slice(end).trim())throw Error("literal suffix");
 function need(x){if(a[pos++]!==x)throw Error("expected "+x);}
 function val(){const t=a[pos++];if(/^\d+$/.test(t||""))return Number(t);if(t==="["||t==="("){const out=[],close=t==="["?"]":")";if(a[pos]!==close){while(true){out.push(val());if(a[pos]!==",")break;pos++;}}need(close);if(t==="("&&out.length!==2)throw Error("pair arity");return out;}throw Error("bad literal "+t);}
 function tree(){if(a[pos]==="RankTree.empty"){pos++;return null;}need("(");need("RankTree.node");const pivot=val(),word=val(),rank=val(),left=tree(),right=tree();need(")");return{pivot,word,rank,left,right};}
 const out=isTree?tree():val();if(pos!==a.length)throw Error("trailing literal");return out;
}
const D=(s,n)=>parse(defraw(s,n)),T=s=>parse(defraw(s,"rankTree"),true),code=w=>w.reduce((a,d)=>19*a+d,1);
function walk(t,a=[]){if(t){walk(t.left,a);a.push(t);walk(t.right,a);}return a;}
function lookup(t,w){const k=code(w);while(t){if(k<t.pivot)t=t.left;else if(k>t.pivot)t=t.right;else return J(t.word)===J(w)?t.rank:null;}return null;}
try{
 for(const[n,raw]of Object.entries(input.bodies)){const p=H.textPin(raw),e=input.pins[n];equal("pin."+n,p,{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});}
 for(const[n,raw]of Object.entries(input.rawData)){const p=H.textPin(raw),e=input.dataPins[n];equal("pin.data."+n,p,{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});}
 const s=input.bodies.source,a=input.bodies.audit,sel=JSON.parse(input.rawData.selection),cl=JSON.parse(input.rawData.closure),saved=JSON.parse(input.rawData.savedData);
 equal("source.imports",s.match(/^import .+$/gm),["import P196.Agent104P620Witness.FastInverse","import P196.Direct196Nongrowth.Actual196VariableWidthRank","import P196.Direct196Nongrowth.FirstJSixColumnImmediateNCuts"]);
 check("no_untrusted_proof_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 const targets=D(s,"sevenNTargets"),rows=D(s,"savedRows"),pairs=D(s,"survivingNOPairs"),roots=D(s,"excludedO"),tree=T(s),nodes=walk(tree),oldTree=T(input.bodies.old_N25),old=walk(oldTree);
 equal("counts",[targets.length,rows.length,pairs.length,roots.length,nodes.length,old.length],[7,7,23,5,91,25]);
 equal("targets.literal",targets,sel.sevenNTargets);equal("pairs.literal",pairs,sel.survivingNOPairs);equal("roots.literal",roots,sel.excludedO.map(x=>x.word));
 equal("targets.projection",targets,rows.map(r=>r[0]));
 equal("selection.summary",[sel.selected_closure_nodes,sel.selected_closure_edges,sel.old_rows,sel.new_rows,sel.auxiliary_nodes,sel.maximumProofTreeRank,sel.maxExcludedRootRank,sel.public_time_bound],[77,76,25,66,14,5,4,55]);
 equal("closure.summary",[cl.node_count,cl.edge_count],[77,76]);
 const oldKeys=new Set(old.map(n=>K(n.word))),clMap=new Map(cl.nodes.map(n=>[K(n.word),n])),selMap=new Map(sel.nodes.map(n=>[K(n.word),n])),rankMap=new Map(saved.ranked.map(n=>[K(n.word),n])),rowMap=new Map(saved.rows.map(n=>[K(n.target),n]));
 equal("tree.unique",new Set(nodes.map(n=>K(n.word))).size,91);
 equal("tree.union",new Set([...clMap.keys(),...oldKeys]).size,91);
 equal("old.selected_overlap",old.filter(n=>clMap.has(K(n.word))).length,11);
 equal("tree.auxiliary",nodes.filter(n=>!clMap.has(K(n.word))).length,14);
 let edgeCount=0,clEdges=0,nOld=0,nNew=0;
 nodes.forEach((n,i)=>{
  const k=K(n.word),q=selMap.get(k),r=rankMap.get(k),savedRow=rowMap.get(k);check("node.present."+i,!!q&&!!r&&!!savedRow);
  check("node.width."+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&0<=d&&d<=18));
  equal("node.pivot."+i,n.pivot,code(n.word));check("node.order."+i,i===0||nodes[i-1].pivot<n.pivot);
  equal("node.lookup."+i,lookup(tree,n.word),n.rank);equal("node.ranks."+i,[n.rank,q.rank,r.rank],[n.rank,n.rank,n.rank]);
  equal("node.old_flag."+i,q.reused_from_N25,oldKeys.has(k));equal("node.closure_flag."+i,q.selected_O_closure,clMap.has(k));
  equal("row.saved_edges."+i,q.predecessors,savedRow.predecessors);edgeCount+=q.predecessors.length;
  if(clMap.has(k)){equal("closure.node."+i,[clMap.get(k).rank,clMap.get(k).predecessors],[n.rank,q.predecessors]);clEdges+=q.predecessors.length;}
  const decl=U.decl(s,"row_"+i),head="private theorem row_"+i+" : checkRow rankTree SevenColumn.fastPrefixPredecessors "+k+" "+n.rank+" = true := by ";
  if(oldKeys.has(k)){
   nOld++;equal("old.lookup."+i,lookup(oldTree,n.word),n.rank);
   equal("row.copy."+i,C(decl),C(head+"exact copied_rank_row Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree rankTree "+k+" "+n.rank+" Direct196Nongrowth.FirstJSixColumnImmediateNCuts.checked_rows (by decide +kernel) old_lookup_preserved"));
  }else{
   nNew++;equal("row.new."+i,C(decl),C(head+"decide +kernel"));
   q.predecessors.forEach((p,j)=>{const rr=lookup(tree,p);check("new.edge.lower."+i+"."+j,rr!==null&&rr<n.rank,{word:n.word,rank:n.rank,predecessor:p,predecessor_rank:rr});});
  }
 });
 equal("rows.partition",[nOld,nNew],[25,66]);equal("edges.count",[edgeCount,clEdges],[94,76]);
 old.forEach((n,i)=>equal("old.preserved."+i,lookup(tree,n.word),n.rank));
 const ord=new Map(nodes.map((n,i)=>[K(n.word),i]));
 const formula=t=>t?"("+formula(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+K(t.word)+" "+t.rank+" = true ∧ "+formula(t.right)+")":"True";
 const proof=t=>t?"⟨"+proof(t.left)+", row_"+ord.get(K(t.word))+", "+proof(t.right)+"⟩":"True.intro";
 equal("aggregation.full_shape",C(U.decl(s,"fast_checked_rows")),C("private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by change "+formula(tree)+" exact "+proof(tree)));
 equal("old.lookup_all_contract",C(U.decl(s,"old_lookup_preserved")),C("private theorem old_lookup_preserved : Direct196Nongrowth.FirstJSixColumnImmediateNCuts.rankTree.All (fun p r => lookup rankTree p = some r) := by decide +kernel"));
 roots.forEach((w,i)=>equal("excluded.rank."+i,lookup(tree,w),4));
 equal("tree.max_rank",Math.max(...nodes.map(n=>n.rank)),5);
 let total=0;const kept=[],removed=[];
 rows.forEach(([p,qs],i)=>{const r=rowMap.get(K(p));check("coverage.target."+i,!!r);equal("coverage.saved_complete."+i,qs,r.predecessors);equal("coverage.phases."+i,[...r.nonOverflow,...r.overflow],r.predecessors);for(const q of qs){total++;(roots.some(w=>J(w)===J(q))?removed:kept).push([p,q]);}});
 equal("coverage.pairs",total,29);equal("survivors.filter",pairs,kept);equal("survivors.removed",removed.length,6);
 equal("survivors.phases",[pairs.filter(p=>p[1][0]===4).length,pairs.filter(p=>p[1][0]===17).length],[5,18]);
 equal("survivors.unique",new Set(pairs.map(K)).size,23);

 const expectedCopy="private theorem copied_rank_row (oldTree newTree : RankTree) (p : Word) (r : Nat) (hRows : CheckedRows oldTree SevenColumn.prefixPredecessors) (hLookup : lookup oldTree p = some r) (hPreserve : oldTree.All (fun q s => lookup newTree q = some s)) : checkRow newTree SevenColumn.fastPrefixPredecessors p r = true := by unfold checkRow apply List.all_eq_true.mpr intro q hq have hqOld : q ∈ SevenColumn.prefixPredecessors p := (SevenColumn.fastPrefixPredecessors_mem_iff).mp hq obtain ⟨s, hs, hlt⟩ := checkedRows_closed hRows hLookup hqOld have hsNew : lookup newTree q = some s := lookup_all hPreserve hs unfold checkBelow rw [hsNew] exact decide_eq_true hlt";
 equal("copy.exact_typed_transport",C(U.decl(s,"copied_rank_row")),C(expectedCopy));
 equal("copy.full_arity",U.signature(s,"copied_rank_row").names.length,7);
 equal("public.checked_rows_transport",C(U.decl(s,"checked_rows")),C("theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by exact checkedRows_of_complete_enumeration (tree := rankTree) (pred := SevenColumn.prefixPredecessors) (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"));
 equal("public.checked_initials",C(U.decl(s,"checked_initials")),C("theorem checked_initials : excludedO.all (checkInitial rankTree 4) = true := by decide +kernel"));
 const pubNames=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
 equal("public.names",pubNames,["checked_rows","checked_initials","numeric196_after55_no_excluded_O","numeric196_N_predecessor_supported"]);
 equal("public.full_arities",pubNames.map(n=>U.signature(s,n).names.length),[0,0,5,8]);
 equal("private.support_arities",["predecessor_covered","surviving_predecessor"].map(n=>U.signature(s,n).names.length),[4,5]);
 const timeProof=C(U.decl(s,"numeric196_after55_no_excluded_O"));
 check("time.exact_supplier_args",timeProof.includes(C("Actual196VariableWidthRank.numeric196_time_le_rank rankTree 6 (by omega) (by omega) checked_rows t (by omega) d L hd r hr")));
 check("time.initial_projection",timeProof.includes(C("(List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 6) hroot"))&&timeProof.includes(C("obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc")));
 equal("time.full12_provider",U.signature(input.bodies.rank_adapter,"numeric196_time_le_rank").names.length,12);
 check("time.provider_conclusion",C(U.signature(input.bodies.rank_adapter,"numeric196_time_le_rank").header).endsWith("t-50≤r"));
 check("time.Nat_margin",55>=50&&55-50>4&&1<=6&&6<=24,{certificate:"t=55+u entails t-50=5+u>4>=r; this is symbolic Nat arithmetic, not an enumeration."});
 const cov=C(U.decl(s,"checked_coverage"));
 check("coverage.full_fast_membership",cov.includes(C("savedRows.all (fun row => (SevenColumn.fastPrefixPredecessors row.1).all (fun q => decide (q ∈ row.2))) = true := by decide +kernel")));
 const pred=C(U.decl(s,"predecessor_covered"));
 check("coverage.map_alignment",pred.includes(C("change p ∈ savedRows.map Prod.fst at hp"))&&pred.includes(C("obtain ⟨row, hRow, rfl⟩ := List.mem_map.mp hp")));
 check("coverage.original_to_fast",pred.includes(C("(SevenColumn.fastPrefixPredecessors_mem_iff).mpr hq")));
 check("coverage.correlated_witness",pred.includes(C("exact ⟨row.2, hRow, hMember⟩")));
 const surv=C(U.decl(s,"surviving_predecessor"));
 check("survivor.full_call",surv.includes(C("predecessor_covered p q hp hq")));
 check("survivor.same_pair",surv.includes(C("(List.all_eq_true.mp checked_survivors) (p, qs) hRow"))&&surv.includes(C("exact hEither.resolve_left hcut")));
 check("public.same_prefix_pair",C(U.decl(s,"numeric196_N_predecessor_supported")).includes(C("exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after55_no_excluded_O t ht d L hd)")));
 const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
 equal("audit.examples",starts.length,4);
 for(let i=0;i<starts.length;i++){
  const finish=i+1<starts.length?starts[i+1]:a.indexOf("#print axioms",starts[i]);
  const ab=a.slice(starts[i],finish).trim(),assign=ab.indexOf(":="),n=pubNames[i],sig=U.signature(s,n);
  check("audit.assignment."+i,assign>=0);
  equal("audit.type."+i,C(ab.slice(0,assign)),C(sig.header.replace(new RegExp("^theorem\\s+"+n+"\\b"),"example")));
  equal("audit.full_application."+i,C(ab.slice(assign+2)),C(n+(sig.names.length?" "+sig.names.join(" "):"")));
 }
 const prints=r=>[...r.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 equal("source.axiom_queries",prints(s),pubNames);
 equal("audit.axiom_queries",prints(a),pubNames.map(n=>"Direct196Nongrowth.FirstJSixColumnImmediateOCuts."+n));
 equal("audit.total_arguments",pubNames.reduce((n,k)=>n+U.signature(s,k).names.length,0),13);
 equal("provider.fast_iff",C(U.signature(input.bodies.fast_inverse,"fastPrefixPredecessors_mem_iff").header),C("theorem fastPrefixPredecessors_mem_iff {p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"));
 equal("provider.old_checked_rows",C(U.signature(input.bodies.old_N25,"checked_rows").header),C("theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors"));
 const cert=input.bodies.prefix_certificate;
 check("provider.complete_word_lookup",cert.includes("else if w = p then some r else none"));
 check("provider.word_code",C(cert).includes(C("def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1")));
 check("provider.complete_row",C(cert).includes(C("def checkRow (tree : RankTree) (pred : Word → List Word) (p : Word) (r : Nat) : Bool := (pred p).all (checkBelow tree r)")));
 for(const n of ["lookup_all","checkedRows_closed","checkedRows_of_complete_enumeration","checkInitial_sound"])check("provider.exact_declaration."+n,U.decl(cert,n).length>0);
 observations.push(
 "Exact selected source, audit, provider bodies and saved data pins are preserved.",
 "The proof tree is exactly77 selected O nodes union25 N25 nodes, with11 shared and14 auxiliary nodes.",
 "All91 pivots, ranks, complete-word lookups and proof leaves match the saved tree; no rank propagation was run.",
 "Exactly25 old rows are transported symbolically through the full7 copy helper; no old inverse certificate is replayed.",
 "Exactly66 new rows use the complete accepted fast inverse with ordinary kernel reduction; their saved edges strictly descend.",
 "The nested All proposition and all91 tuple leaves preserve the exact tree shape.",
 "The copied-row proof uses iff.mp, old checkedRows_closed, lookup_all preservation and the unchanged strict inequality.",
 "The global CheckedRows transport uses iff.mpr with explicit tree/pred/fast parameters.",
 "All five excluded roots retain rank4; the auxiliary rank5 node does not change the age55 bound.",
 "The full12 time adapter receives the SAME t,d,L,hd and six-column prefix; no added width or carry premise.",
 "Seven saved N rows contain29 correlated pairs; removal of six occurrences of five excluded roots leaves23.",
 "Both phases survive: five outer4/nonOverflow pairs and eighteen outer17/overflow pairs.",
 "Coverage uses membership equivalence; it does not assume ordered equality of fast and original inverses.",
 "Public0/0/5/8 types,13 audit arguments and all four source/imported axiom queries agree.",
 "Surviving pairs are necessary alternatives only, not actual-orbit realizability or complete branch closure.",
 "Root native receipts are separate evidence. This independent review invokes no Lean, native checker, inverse generator or author comparison."
 );
 return {schema:"p196-agent387-O91-independent-review-v1",status:"PASS",checks:checks.length,findings:observations.length,records:checks,observations,caller_ledger:ledger,counts:{nodes:91,selected_nodes:77,auxiliary_nodes:14,old_symbolic_rows:25,new_kernel_rows:66,proof_edges:94,selected_edges:76,targets:7,excluded_roots:5,survivors:23,nonOverflow_survivors:5,overflow_survivors:18},
 accounting:{native_executions:0,inverse_executions:0,rank_propagations:0,author_checker_replays:0,old_certificate_replays:0,source_changes:0,audit_changes:0},selected:input.pins.source,audit:input.pins.audit,claim:input.claim,qualifications:input.qualifications};
}catch(e){return{schema:"p196-agent387-O91-independent-review-v1",status:"FAIL",checks:checks.length,passed:checks.filter(c=>c.status==="PASS").length,records:checks,error:{name:e.name,message:e.message},native_executions:0,source_changes:0};}
