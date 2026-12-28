function compareJ16Source436(I,U) {
 const obs=[],norm=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const req=(p,m)=>{if(!p)throw Error(m);};
 const body=r=>{req(!!I.roles[r]&&!!I.pool[I.roles[r]],"missing role "+r);return I.pool[I.roles[r]].body;};
 const data=r=>JSON.parse(body(r));
 const group=(id,topic,f)=>{try{obs.push({id,topic,pass:true,detail:f()});}catch(e){obs.push({id,topic,pass:false,error:String(e)});}};
 function declaration(s,name) {
  const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);req(!!m,"missing declaration "+name);
  const tail=s.slice(m.index),end=tail.slice(1).search(/\n(?:private )?(?:theorem|def) |\n\/--|\n#print |\nend /);
  return(end<0?tail:tail.slice(0,end+1)).trim();
 }
 function readTree(s) {
  const d=declaration(s,"rankTree"),text=d.slice(d.indexOf(":=")+2).trim();
  const tokens=text.match(/RankTree\.node|RankTree\.empty|\d+|[()[\],]/g)||[];req(norm(text)===tokens.join(""),"unexpected literal tree syntax");
  let p=0;const take=x=>{req(tokens[p]===x,"tree token "+p+" expected "+x);p++;};
  const nat=()=>{req(/^\d+$/.test(tokens[p]||""),"natural tree literal");return Number(tokens[p++]);};
  function tree(){if(tokens[p]==="RankTree.empty"){p++;return null;}take("(");take("RankTree.node");const key=nat();take("[");const word=[nat()];while(tokens[p]===","){take(",");word.push(nat());}take("]");const rank=nat(),left=tree(),right=tree();take(")");return{key,word,rank,left,right};}
  const t=tree();req(p===tokens.length,"tree tail");return t;
 }
 function flatten(t,a=[]){if(t){flatten(t.left,a);a.push({key:t.key,word:t.word,rank:t.rank});flatten(t.right,a);}return a;}
 const S=body("source"),A=body("audit"),P=data("projection"),C=data("construction");
 const roots=[
 {word:[3,17,16,12,10],rank:1},{word:[16,8,6,0,2],rank:2},{word:[16,8,6,0,11],rank:4},
 {word:[16,8,15,0,2],rank:1},{word:[16,8,15,0,11],rank:4},{word:[16,8,15,9,11],rank:4},
 {word:[16,17,6,0,2],rank:0},{word:[16,17,6,0,11],rank:0},{word:[3,17,16,12,13],rank:1},
 {word:[16,8,6,0,7],rank:4},{word:[16,8,6,0,16],rank:4},{word:[16,8,15,0,7],rank:4},
 {word:[16,8,15,0,16],rank:4},{word:[16,8,15,9,16],rank:4},{word:[16,17,6,0,7],rank:0},{word:[16,17,6,0,16],rank:0}
 ];
 let tree,nodes;
 group("01","Whole input identities and exact selected module boundary",()=>{
  for(const[id,w]of Object.entries(I.pool)){
   const r=U.rawIdentity(U.utf8Encode(w.body,33554432));
   req(r.computed_git_blob===id&&r.computed_git_blob===w.record.computed_git_blob&&r.sha256===w.record.sha256&&r.bytes===w.record.bytes,"identity fields "+id);
  }
  req(I.roles.source==="66297128d478d14e4332fa841448d4ee71394183"&&I.roles.audit==="b62fd79be7d8d2c0bc6c7ee3c96788d8c9367fc0","selected pair");
  req(eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Agent104P620Witness.FastInverse"]),"imports");
  req((S.match(/^private theorem /gm)||[]).length===58&&(S.match(/^theorem /gm)||[]).length===6&&(S.match(/^def /gm)||[]).length===2,"declaration coverage");
  req(!/\b(?:sorry|admit|native_decide)\b/.test(S),"unapproved source term");
  return{whole_bodies:Object.keys(I.pool).length,private:58,public:6,data:2,imported_old_trees:0};
 });
 group("02","Compact57-node saved-data binding and diagnostic union separation",()=>{
  tree=readTree(S);nodes=flatten(tree);const map=new Map(nodes.map(n=>[JSON.stringify(n.word),n]));
  req(nodes.length===57&&map.size===57,"compact unique57");
  req(P.nodes.length===57&&P.nodes.every(n=>map.get(JSON.stringify(n.word))?.rank===n.rank),"saved word/rank literal match");
  req(eq(nodes.map(({word,rank})=>({word,rank})),C.tree_nodes_in_wordCode_order),"construction ordering");
  req(nodes.every(n=>n.word.length===5&&n.key===n.word.reduce((a,d)=>19*a+d,1)),"literal wordCode encoding");
  req(nodes.every((n,i)=>i===0||nodes[i-1].key<n.key),"tree pivot order");
  req(P.nodes.reduce((n,x)=>n+x.row.predecessors.length,0)===46&&P.missing.length===0,"saved edge count");
  req(eq(P.roots,roots)&&eq(C.literal_roots,roots),"exact16 root data");
  const counts={earlier_five:101,D17_comparison_source:196,H_proof_pattern_source:212},overlap={};
  for(const[role,count]of Object.entries(counts)){
   const old=flatten(readTree(body(role)));req(old.length===count,"held diagnostic tree count "+role);
   overlap[role]=old.filter(n=>map.has(JSON.stringify(n.word))).map(n=>n.word);req(overlap[role].length===0,"literal node overlap "+role);
  }
  req(P.counts.union_nodes===269&&P.counts.donor_nodes===212&&P.counts.closure_nodes===57,"unused union diagnostic");
  return{selected_nodes:57,saved_edges:46,root_count:16,diagnostic_union:269,selected_union:false,overlap,inverse_evaluation:0,rank_assignment:0};
 });
 group("03","57 row statements and complete row/width assembly",()=>{
  req(!!tree&&!!nodes,"tree intake not closed");
  const names=new Map(nodes.map((n,i)=>[JSON.stringify(n.word),"new_fast_row_"+String(i).padStart(3,"0")]));
  for(const n of nodes){
   const name=names.get(JSON.stringify(n.word));
   req(norm(declaration(S,name))===norm(`private theorem ${name} : checkRow rankTree SevenColumn.fastPrefixPredecessors ${JSON.stringify(n.word)} ${n.rank} = true := by decide +kernel`),"row statement "+name);
  }
  function assembly(t,width){return t?`⟨${assembly(t.left,width)}, ${width?"(by decide +kernel)":names.get(JSON.stringify(t.word))}, ${assembly(t.right,width)}⟩`:"True.intro";}
  for(const[name,width]of[["checked_fast_rows",false],["checked_widths",true]]){
   const d=declaration(S,name);req(norm(d.slice(d.indexOf(":= by")+5))===norm("exact "+assembly(tree,width)),"proof-tree assembly "+name);
  }
  req(norm(declaration(S,"checked_widths").split(":=")[0])===norm("theorem checked_widths : rankTree.All (fun w _r => w.length = 5 ∧ P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict w = true)"),"full width predicate");
  return{new_complete_fast_rows:57,new_width_obligations:57,old_row_uses:0,kernel_or_predicate_evaluation:0};
 });
 group("04","Literal relation bridge and exact existing dependent APIs",()=>{
  req(declaration(S,"checked_rows")===declaration(body("H_proof_pattern_source"),"checked_rows"),"literal bridge donor");
  const pc=body("prefix_certificate"),fast=body("fast_inverse"),age=body("earlier_five");
  req(norm(declaration(pc,"checkedRows_of_complete_enumeration")).includes(norm("(checked : CheckedRows tree fast) (complete : ∀ p q, q ∈ pred p → q ∈ fast p) : CheckedRows tree pred")),"complete-enumeration interface");
  req(norm(declaration(fast,"fastPrefixPredecessors_mem_iff")).includes(norm("s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p")),"membership iff");
  req(norm(declaration(S,"checked_rows")).includes(norm("(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h")),"correct inclusion direction");
  const header=declaration(age,"numeric_time_le_rank").split(":=")[0];
  const expected=`theorem numeric_time_le_rank (tree : RankTree)
    (hrows : CheckedRows tree SevenColumn.prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))
    (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L →
    lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r`;
  req(norm(header)===norm(expected),"full12 age provider");
  req(norm(declaration(pc,"checkInitial_sound")).includes(norm("∃ r, lookup tree p = some r ∧ r ≤ bound")),"initial rank extraction");
  return{literal_adapter:1,complete_direction:"original to fast via .mpr",age_provider_arguments:12,old_proof_execution:0};
 });
 group("05","All16 root lookups and the exact full8 age5 consequence",()=>{
  req(norm(declaration(S,"finiteJRoots"))===norm("def finiteJRoots : List Word := "+JSON.stringify(roots.map(r=>r.word))),"root family");
  const lookups=roots.map(r=>`lookup rankTree ${JSON.stringify(r.word)} = some ${r.rank}`).join(" ∧ ");
  req(norm(declaration(S,"lookup_sixteen_roots"))===norm(`theorem lookup_sixteen_roots : ${lookups} := by decide +kernel`),"sixteen exact lookups");
  req(norm(declaration(S,"checked_initials"))===norm("theorem checked_initials : finiteJRoots.all (checkInitial rankTree 4) = true := by decide +kernel"),"initial bound4");
  const endpoint=declaration(S,"numeric_after_five_no_sixteen_j_roots");
  const header="theorem numeric_after_five_no_sixteen_j_roots (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L) : ¬ (wordPrefix (columnSum d L) 5 ∈ finiteJRoots)";
  req(norm(endpoint.split(":=")[0])===norm(header),"full8 caller/result");
  const proof=`by intro hbad
    have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 5) hbad
    obtain ⟨r,hr,hr4⟩ := checkInitial_sound hc
    have htime := P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank
      rankTree checked_rows checked_widths n hn t d L r hd hL hr
    exact rank_age_conflict t r ht hr4 htime`;
  req(norm(endpoint.slice(endpoint.indexOf(":=")+2))===norm(proof),"complete numeric proof and ordered operands");
  req(norm(declaration(S,"rank_age_conflict"))===norm("private theorem rank_age_conflict (t r : Nat) (ht : 5 ≤ t) (hr : r ≤ 4) (htr : t ≤ r) : False := by omega"),"two-Nat scalar");
  return{roots:16,ranks:roots.map(r=>r.rank),caller_arity:8,age_call_arity:12,min_age:5,min_width:5};
 });
 group("06","Six complete imported audits and source/audit axiom coverage",()=>{
  const names=["checked_fast_rows","checked_rows","checked_widths","checked_initials","lookup_sixteen_roots","numeric_after_five_no_sixteen_j_roots"];
  const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index);req(starts.length===6,"six examples");
  for(let i=0;i<6;i++){
   const end=i<5?starts[i+1]:A.indexOf("\n#print axioms",starts[i]),ex=A.slice(starts[i],end).trim();
   const cut=ex.indexOf(":=");req(cut>0&&end>starts[i],"audit declaration boundary");
   const st=declaration(S,names[i]),scut=st.indexOf(":=");
   req(norm(ex.slice(7,cut))===norm(st.slice(st.indexOf(names[i])+names[i].length,scut)),"full audited type "+names[i]);
   const expected=i<5?names[i]:"by exact "+names[i]+" n t hn ht d L hd hL";
   req(norm(ex.slice(cut+2))===norm(expected),"audit application "+names[i]);
  }
  for(const text of[S,A])req(eq([...text.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names),"six axiom queries");
  req(A.startsWith("import P196.Direct196Nongrowth.JSixteenFiniteRankCertificate\n")&&A.includes("open P196.Direct196Nongrowth.JSixteenFiniteRankCertificate"),"audit namespace");
  return{examples:6,arities:[0,0,0,0,0,8],source_queries:6,audit_queries:6};
 });
 group("07","Whole reversible text-creation inverse",()=>{
  const x=data("inverse");req(eq(x.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"text inverse counts");
  for(const[id,w]of Object.entries(x.bodies)){
   const r=U.rawIdentity(U.utf8Encode(w.body,33554432));req(r.computed_git_blob===id&&r.sha256===w.record.sha256&&r.bytes===w.record.bytes,"inverse whole body "+id);
  }
  for(const st of x.stages){
   const b=x.bodies[st.before.computed_git_blob].body,a=x.bodies[st.after.computed_git_blob].body,q=st.span;
   req(q.start===0&&q.deleted===""&&b==="","creation span shape");
   req(b.slice(0,q.start)+q.inserted+b.slice(q.start+q.deleted.length)===a,"forward text direction");
   req(a.slice(q.start,q.start+q.inserted.length)===q.inserted&&a.slice(0,q.start)+q.deleted+a.slice(q.start+q.inserted.length)===b,"reverse text direction");
  }
  req(x.bodies[I.roles.source].body===S&&x.bodies[I.roles.audit].body===A,"inverse selected endpoints");
  return{pairs:2,stages:2,positions:2,bodies:3,prefix_inverse_execution:0};
 });
 group("08","Original author8/8 and both UNKNOWN preparation histories preserved",()=>{
  const author=data("author_checks"),review=data("author_review"),recovery=data("recovery_result"),history=data("history");
  req(author.total===8&&author.passed===8&&author.failed===0&&review.result.source_comparison_invocations===1,"author first8 result");
  req(review.actual_history.first_literal_preparation.status==="UNKNOWN_AFTER_RUNTIME_RESET","original interrupted status");
  req(recovery.status==="RECOVERY_COMPLETED_FIRST_ATTEMPT_UNKNOWN"&&recovery.first_attempt==="UNKNOWN","labeled bounded recovery");
  req(history.source_changes_after_first===0&&review.result.selected_source_changes_after_first===0&&review.result.selected_audit_changes_after_first===0,"selected pair history");
  req(review.actual_history.pre_invocation_checker_fix.selected_Lean_changed===false,"pre-invocation observer correction qualification");
  req(I.preparation.some(x=>x.outcome==="RUNTIME_REPLACED_UNKNOWN_READ_PREFIX"),"reviewer intake reset retained");
  const m=data("independent_manual");req(m.topics.length===14&&m.verdict==="NO_MATERIAL_SOURCE_API_DEFECT_IDENTIFIED; SOURCE_ONLY_UNCOMPILED","manual completion");
  return{author_first:{total:8,passed:8,failed:0},author_preparation_first:"UNKNOWN",reviewer_intake_prefix:"UNKNOWN",author_replay:0,manual_topics:14};
 });
 const failed=obs.filter(o=>!o.pass).length;
 return{schema:"p196.J-sixteen.independent436.observations.v1",status:failed?"FAIL_SOURCE_OBSERVATION":"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",summary:{total:obs.length,passed:obs.length-failed,failed},observations:obs,
 selected:{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record},
 operations:{new_bounded_literal_comparison:1,author_replay:0,ancestor_replay:0,row_predicate_evaluation:0,inverse_evaluation:0,rank_propagation:0,kernel:0,lean:0,native:0},
 qualification:"Source/data/API and reversible text comparison only. All57 row proof obligations remain unexecuted; no rank or predecessor algorithm or accepted row is replayed."};
}
