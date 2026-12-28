function reviewD17Certificate(input,U) {
 const observations=[],metrics={}; let tree,proof,rows,flat;
 const need=(v,m)=>{if(!v)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=s=>s.replace(/\s+/g,"");
 const body=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(body(r));
 const S=body("source"),A=body("audit"),F=J("first_complete"),D=J("selected_computation_input"),R=J("selected_result"),I=J("author_index");
 function obs(id,f){try{observations.push({id,status:"PASS",details:f()});}catch(e){observations.push({id,status:"FAIL",error:String(e.message||e)});}}
 function between(s,a,b){const i=s.indexOf(a),j=s.indexOf(b,i+a.length);need(i>=0&&j>=0,"Missing source delimiter");return s.slice(i+a.length,j).trim();}
 function lex(s,re){let p=0;const t=[];while(p<s.length){if(/\s/.test(s[p])){p++;continue;}re.lastIndex=p;const m=re.exec(s);need(m&&m.index===p,"Literal syntax at "+p);t.push(m[0]);p=re.lastIndex;}return t;}
 function parseTree(s){
  const t=lex(s,/RankTree\.node|RankTree\.empty|\d+|[()[\],]/y);let p=0;
  const take=x=>{need(t[p]===x,"Tree token "+p+" expected "+x);p++;},num=()=>{const x=t[p++];need(/^\d+$/.test(x||""),"Natural literal");return Number(x);};
  function word(){take("[");const w=[];if(t[p]!=="]"){w.push(num());while(t[p]===","){p++;w.push(num());}}take("]");return w;}
  function node(){if(t[p]==="RankTree.empty"){p++;return null;}take("(");take("RankTree.node");const pivot=num(),w=word(),rank=num(),left=node(),right=node();take(")");return{pivot,word:w,rank,left,right};}
  const v=node();need(p===t.length,"Tree trailing tokens");return v;
 }
 function parseProof(s){
  const t=lex(s,/True\.intro|row_\d{3}|⟨|⟩|,/y);let p=0;const take=x=>{need(t[p]===x,"Proof token "+p+" expected "+x);p++;};
  function node(){if(t[p]==="True.intro"){p++;return null;}take("⟨");const left=node();take(",");const row=t[p++];need(/^row_\d{3}$/.test(row||""),"Row proof reference");take(",");const right=node();take("⟩");return{left,row,right};}
  const v=node();need(p===t.length,"Proof trailing tokens");return v;
 }

 obs("whole-input-final-author-custody",()=>{
  need(input.body_count===Object.keys(input.pool).length,"Pool count");
  for(const [sha,e] of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(r.computed_git_blob===sha,"Pool key");}
  need(input.roles.source==="938c7fdef8181a50407ecb397b667c7221b02460"&&input.roles.audit==="b4f85ef7d4d5b3555ef78161784434fda8b2584c","Selected pair");
  need(I.files.length===15&&I.total_paths_including_index===16,"Final author paths");
  for(const f of I.files){const e=input.pool[f.record.computed_git_blob];need(e,"Missing author file "+f.path);U.assertIdentity(e.record,f.record,f.path);}
  need(F.source.body===S&&F.audit.body===A,"FirstComplete selected bodies");
  for(const [sha,e] of Object.entries(J("author_source_input").bodies)){need(input.pool[sha].body===e.body,"Direct API body");U.assertIdentity(input.pool[sha].record,e.record,sha);}
  return{whole_bodies:input.body_count,author_paths:16,direct_source_API_bodies:5};
 });
 obs("literal-tree-complete-proof-assembly",()=>{
  tree=parseTree(between(S,"def rankTree : RankTree :=","\ndef cutRoots"));
  proof=parseProof(between(S,"theorem checked_rows : CheckedRows rankTree SevenColumn.prefixPredecessors := by\n  exact ","\ntheorem checked_widths"));
  rows=new Map();const re=/private theorem (row_\d{3}) :\s*checkRow rankTree SevenColumn\.prefixPredecessors (\[[\d,\s]+\]) (\d+) = true := by\n([\s\S]*?)(?=\nprivate theorem row_|\ntheorem checked_rows)/g;
  let m;while((m=re.exec(S))){need(!rows.has(m[1]),"Duplicate row");rows.set(m[1],{word:JSON.parse(m[2]),rank:Number(m[3]),proof:m[4].trim()});}
  need(rows.size===196,"Row declaration count");flat=[];const used=new Set();
  function join(t,p){if(t===null){need(p===null,"Empty proof");return;}need(p!==null,"Missing node proof");const r=rows.get(p.row);need(r&&eq(r.word,t.word)&&r.rank===t.rank,"Node/row "+p.row);need(!used.has(p.row),"Repeated row");used.add(p.row);flat.push(t);join(t.left,p.left);join(t.right,p.right);}
  join(tree,proof);need(used.size===196&&flat.length===196,"Whole topology");need(new Set(flat.map(n=>JSON.stringify(n.word))).size===196,"Distinct words");
  metrics.literal_nodes=196;return{nodes:196,row_references:196,wordCode_evaluation:0,tree_regeneration:0};
 });
 obs("all-complete-relation-row-proof-forms",()=>{
  need(rows,"Row parser unavailable");let empty=0,decide=0;
  for(const [name,r] of rows){if(r.rank===0){const w=JSON.stringify(r.word),want="have hrow : SevenColumn.prefixPredecessors "+w+" = [] := D17First256Predecessors.rows_correct "+w+" [] (by decide) change (SevenColumn.prefixPredecessors "+w+").all (checkBelow rankTree 0) = true rw [hrow] rfl";need(c(r.proof)===c(want),"Empty proof "+name);empty++;}else{need(c(r.proof)==="decide","Full row proof "+name);decide++;}}
  need(empty===54&&decide===142,"Proof partition");return{empty_reuse:54,new_complete_relation_decide:142,decide_execution:0};
 });
 obs("saved-data-literal-projection-new-only-membership",()=>{
  need(flat,"Tree unavailable");const nm=new Map(F.nodes.map(n=>[JSON.stringify(n.word),n])),sm=new Map(D.rows.map(n=>[JSON.stringify(n.word),n]));
  need(F.nodes.length===196&&nm.size===196,"First node count");
  for(const n of flat){const q=nm.get(JSON.stringify(n.word));need(q&&q.rank===n.rank,"Tree/First join");}
  for(const n of F.nodes){const q=sm.get(JSON.stringify(n.word));need(q&&eq(q.predecessors,n.predecessors),"Selected saved complete row");}
  need(D.new_zero_seeds.length===54&&R.derived.length===142,"Partition");const union=new Map();
  for(const n of D.new_zero_seeds){need(n.rank===0,"Seed rank literal");union.set(JSON.stringify(n.word),n.rank);}
  for(const n of R.derived){const w=JSON.stringify(n.word),q=nm.get(w);need(!union.has(w),"Derived duplicate");union.set(w,n.rank);need(q&&q.rank===n.rank&&eq(q.predecessors,n.predecessors),"Derived saved node");need(eq(n.predecessors,n.dependencies.map(d=>d.word)),"Dependency word order");for(const d of n.dependencies){const v=nm.get(JSON.stringify(d.word));need(v&&v.rank===d.rank,"New-only dependency membership");}}
  need(union.size===196&&[...union].every(([w,r])=>nm.has(w)&&nm.get(w).rank===r),"Exact node union");
  const roots=JSON.parse(between(S,"def cutRoots : List Word :=","\nprivate theorem row_000").replace(/,\s*\]/g,"]"));
  need(eq(roots,R.derived.map(d=>d.word)),"Cut-root literal result order");
  return{selected_nodes:196,roots:142,saved_rows:D.rows.length,rank_recalculation:0,predecessor_evaluation:0};
 });

 obs("exact-held-empty-row-supplier",()=>{
  const tb=between(body("row_table"),"def rows : List (List Nat × List (List Nat)) :=","\ndef rowCorrect");
  const es=[...tb.matchAll(/\(\s*(\[[\d,\s]+\])\s*,\s*\[\s*\]\s*\)/g)].map(m=>JSON.stringify(JSON.parse(m[1]))),set=new Set(es);
  need(es.length===54&&set.size===54,"Empty table count");for(const n of D.new_zero_seeds)need(set.has(JSON.stringify(n.word)),"Empty member");
  need(c(body("row_table")).includes(c("theorem rows_correct (target : List Nat) (parents : List (List Nat)) (h : (target,parents) ∈ rows) : prefixPredecessors target = parents")),"Supplier interface");
  return{held_empty_rows:54,full_relation_reuse:54,table_replay:0};
 });
 obs("full-public-types-audit-and-returned-negation",()=>{
  const endpoints=[["checked_rows","CheckedRows rankTree SevenColumn.prefixPredecessors"],["checked_widths","rankTree.All (fun w _r => w.length = 5 ∧ EarlierFiveAncestryCuts.shortWidthConflict w = true)"],["checked_initials","cutRoots.all (checkInitial rankTree 4) = true"],["cut_root_count","cutRoots.length = 142"]];
  for(const [name,type] of endpoints){need(c(S).includes(c("theorem "+name+" : "+type+" := by")),"Public "+name);need(c(A).includes(c("example : "+type+" := "+name)),"Audit "+name);}
  const h="(n t : Nat) (hn : 0 < n) (ht : 5 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ cutRoots)";
  need(c(S).includes(c("theorem numeric_after_five_no_new_dependent_prefix "+h+" := by intro hbad")),"Full named8");
  need(c(A).includes(c("example "+h+" := numeric_after_five_no_new_dependent_prefix n t hn ht d L hd hL")),"Imported full8");
  for(const name of [...endpoints.map(x=>x[0]),"numeric_after_five_no_new_dependent_prefix"])need(S.includes("#print axioms "+name)&&A.includes("#print axioms "+name),"Queries "+name);
  need(eq(F.public_interfaces.map(x=>x.full_arguments),[0,0,0,0,8]),"Named arities");
  return{named_arities:[0,0,0,0,8],fully_applied_with_returned_membership:9,queries:5};
 });
 obs("literal-inherited-APIs-and-twelve-operand-age-call",()=>{
  const api=body("rank_api");
  for(const s of [
   "def RankTree.All (P : Word → Nat → Prop) : RankTree → Prop | .empty => True | .node _ p r left right => left.All P ∧ P p r ∧ right.All P",
   "def checkRow (tree : RankTree) (pred : Word → List Word) (p : Word) (r : Nat) : Bool := (pred p).all (checkBelow tree r)",
   "def CheckedRows (tree : RankTree) (pred : Word → List Word) : Prop := tree.All (fun p r => checkRow tree pred p r = true)",
   "else if w = p then some r else none",
   "theorem checkInitial_sound {tree : RankTree} {p : Word} {bound : Nat} (h : checkInitial tree bound p = true) : ∃ r, lookup tree p = some r ∧ r ≤ bound"
  ])need(c(api).includes(c(s)),"Inherited API");
  const hdr="theorem numeric_time_le_rank (tree : RankTree) (hrows : CheckedRows tree SevenColumn.prefixPredecessors) (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)) (n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r";
  need(c(body("age_transport")).includes(c(hdr)),"Age header");
  const call="have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad obtain ⟨r, hr, hr4⟩ := checkInitial_sound hc have htime := EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr omega";
  need(c(S).includes(c(call)),"Exact twelve-operand call");
  return{age_provider_operands:12,minimum_age:5,root_rank_bound:4,inherited_proof_replay:0};
 });
 obs("source-scope-unexecuted-kernel-obligations",()=>{
  need(eq(S.match(/^import .+$/gm),["import P196.Direct196Nongrowth.EarlierFiveAncestryCuts","import P196.Direct196Nongrowth.D17First256Predecessors"]),"Imports");
  const lean=S.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  need(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(lean),"Proof substitute");
  need((S.match(/^theorem /gm)||[]).length===5&&(S.match(/^private theorem row_/gm)||[]).length===196,"Declarations");
  need(F.native_calls===0&&F.ordinary_decide_calls===0&&I.native===0&&I.source_comparisons===0,"Author execution qualifications");
  return{public_endpoints:5,private_rows:196,ordinary_decide_execution:0,native:0};
 });

 obs("two-create-stages-exact-text-inverse",()=>{
  const inv=J("creation_inverse");need(inv.pairs===2&&inv.positions===2&&inv.stages.length===2&&Object.keys(inv.bodies).length===3,"Inverse dimensions");
  need(inv.source_corrections===0,"Unchanged selected pair");
  for(const [sha,e] of Object.entries(inv.bodies)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(r.computed_git_blob===sha,"Inverse identity");}
  for(const s of inv.stages){
   const b=inv.bodies[s.before.computed_git_blob].body,a=inv.bodies[s.after.computed_git_blob].body,p=s.span;
   need(b===""&&p.start===0&&p.deleted==="","Create-from-empty");
   need(b.slice(0,p.start)+p.inserted+b.slice(p.start+p.deleted.length)===a,"Forward text");
   need(a.slice(0,p.start)+p.deleted+a.slice(p.start+p.inserted.length)===b,"Reverse text");
   need(a===(s.pair==="source"?S:A),"Selected after body");
  }
  return{pairs:2,stages:2,positions:2,whole_bodies:3,selected_corrections:0};
 });
 obs("original-failure-unexecuted-preparation-selected-history",()=>{
  const old=J("failed_input"),fail=J("prior_failure"),fix=J("unexecuted_repair");
  need(old.rows.length===4851&&old.rows.filter(r=>!Array.isArray(r.predecessors)).length===4585,"Initial mixed rows");
  need(fail.phase==="REVERSE_ROW_INDEX_CONSTRUCTION"&&fail.rank_derivations===0&&fail.inverse_calls===0,"Pre-propagation failure");
  need(fix.rows.length===266&&fix.guard_only_targets.length===4585,"Unexecuted filtered preparation");
  need(D.rows.length===4362&&D.rows.every(r=>Array.isArray(r.predecessors))&&D.guard_only_targets.length===489,"Final complete rows/guards");
  need(D.previous_failed_input.computed_git_blob===input.roles.failed_input&&D.failure.computed_git_blob===input.roles.prior_failure,"Input/failure joins");
  need(D.unexecuted_intermediate_preparation.computed_git_blob===input.roles.unexecuted_repair,"Unexecuted preparation join");
  need(R.selected_input.computed_git_blob===input.roles.selected_computation_input&&R.prior_failure.computed_git_blob===input.roles.prior_failure,"Result joins");
  need(R.operations.inverse===0&&R.operations.old_rank_recalculation===0&&R.operations.cycle_search===0,"Preserved operation counts");
  need(D.whole_saved_result.computed_git_blob==="acdf41c521d35a9915bd6fd1cbf74cb6f2fee4ff","External origin");
  return{first_complete_rows:266,first_compact_guards:4585,unexecuted_filtered_rows:266,selected_complete_rows:4362,selected_foreign_guards:489,replayed_computations:0};
 });
 obs("principal-root-status-and-limited-actual-conclusion",()=>{
  const roots=[[7,1,4,9,17],[7,1,4,9,9],[7,1,4,9,14]],set=new Set(F.nodes.map(n=>JSON.stringify(n.word)));
  need(eq(R.root_status.map(x=>x.word),roots)&&R.root_status.every(x=>x.rank===null&&x.status==="UNRESOLVED"),"Three unresolved roots");
  need(roots.every(w=>!set.has(JSON.stringify(w))),"Principal roots absent from selected tree");
  need(I.qualification.includes("remain OPEN"),"Final open-root qualification");
  return{principal_roots:roots,status:"ALL_THREE_OPEN",P196_verdict:"NONE"};
 });
 return{schema:"p196-bounded-independent-source-observation-result-v1",status:observations.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY":"FAIL_SOURCE_OBSERVATION",
 grouped_observations:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status==="FAIL"),
 observations,metrics,operations:{source_generation:0,rank_recalculation:0,inverse_evaluation:0,wordCode_evaluation:0,old_checker:0,Lean:0,native:0}};
}
