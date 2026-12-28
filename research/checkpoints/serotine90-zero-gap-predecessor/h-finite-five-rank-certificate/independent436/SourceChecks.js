function compareHFinite436(I,U) {
 const obs=[]; const norm=s=>s.replace(/\s+/g,"");
 const requireFact=(p,msg)=>{if(!p)throw Error(msg);};
 const body=role=>{const id=I.roles[role];requireFact(!!id&&!!I.pool[id],"missing role "+role);return I.pool[id].body;};
 const json=role=>JSON.parse(body(role)); const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const group=(id,topic,fn)=>{try{const detail=fn();obs.push({id,topic,pass:true,detail});}catch(e){obs.push({id,topic,pass:false,error:String(e)});}};
 function decl(s,name) {
  const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=re.exec(s);
  requireFact(!!m,"declaration absent "+name);
  const tail=s.slice(m.index),stop=tail.slice(1).search(/\n(?:private )?(?:theorem|def) |\n\/--|\nend /);
  return (stop<0?tail:tail.slice(0,stop+1)).trim();
 }
 function treeOf(s) {
  const text=decl(s,"rankTree").split(":=").slice(1).join(":=").trim();
  const token=text.match(/RankTree\.node|RankTree\.empty|\d+|[()[\],]/g)||[];
  requireFact(norm(text)===token.join(""),"unexpected tree syntax");
  let at=0;
  function take(t){requireFact(token[at]===t,"tree token "+at+" expected "+t);at++;}
  function number(){requireFact(/^\d+$/.test(token[at]||""),"tree natural");return Number(token[at++]);}
  function read(){
   if(token[at]==="RankTree.empty"){at++;return null;}
   take("(");take("RankTree.node");const key=number();take("[");const word=[number()];
   while(token[at]===","){take(",");word.push(number());}take("]");const rank=number();
   const left=read(),right=read();take(")");return {key,word,rank,left,right};
  }
  const tree=read();requireFact(at===token.length,"trailing tree tokens");return tree;
 }
 function inorder(t,out=[]){if(t){inorder(t.left,out);out.push({key:t.key,word:t.word,rank:t.rank});inorder(t.right,out);}return out;}
 const S=body("source"),A=body("audit"),M=json("map"),H=json("closure"),F=json("f16_projection");
 const roots=[{word:[3,4,1,2,4],rank:7},{word:[15,11,0,4,5],rank:3},{word:[15,11,0,4,14],rank:3},{word:[15,11,0,13,5],rank:3},{word:[15,11,0,13,14],rank:3}];
 let tree,nodes,oldNodes,oldMap,newNames;
 group("01","Exact selected and complete direct-body identities",()=>{
  let count=0;for(const [id,w] of Object.entries(I.pool)){const r=U.rawIdentity(U.utf8Encode(w.body,33554432));requireFact(r.computed_git_blob===id&&eq(r,w.record),"body identity "+id);count++;}
  requireFact(I.roles.source==="c6fadc975588d7b1a4fba81c8d906d77eaec7e5b"&&I.roles.audit==="8e3e6ae78a5cc1954bd86b24282974f085cacf05","selected pins");
  requireFact(eq([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.FSixteenHighTailRankCertificate"]),"exact import");
  requireFact((S.match(/^private theorem /gm)||[]).length===82&&(S.match(/^theorem /gm)||[]).length===6&&(S.match(/^def /gm)||[]).length===2,"declaration coverage");
  requireFact(!/\b(?:sorry|admit|native_decide)\b/.test(S),"unapproved source proof token");
  return {whole_bodies:count,private:82,public:6,data:2};
 });
 group("02","Literal212-node union, fixed115-node projection and inherited134 data",()=>{
  tree=treeOf(S);nodes=inorder(tree);oldNodes=inorder(treeOf(body("f16_source")));
  const key=w=>JSON.stringify(w),old=new Map(oldNodes.map(n=>[key(n.word),n]));oldMap=old;
  const all=new Map(nodes.map(n=>[key(n.word),n]));
  requireFact(nodes.length===212&&all.size===212&&oldNodes.length===134&&old.size===134,"tree counts or duplicate word");
  requireFact(eq(nodes,M.sorted_nodes.map(({word,rank,key})=>({key,word,rank}))),"source nodes versus map");
  requireFact(nodes.every(n=>n.key===n.word.reduce((a,d)=>19*a+d,1)),"literal base19 encoding");
  requireFact(nodes.every((n,i)=>i===0||nodes[i-1].key<n.key),"source pivot ordering");
  requireFact(F.nodes.length===134&&F.nodes.every(n=>old.get(key(n.word))?.rank===n.rank),"old source versus saved F16 ranks");
  requireFact(oldNodes.every(n=>eq(all.get(key(n.word)),n)),"old node key/word/rank changed");
  requireFact(H.nodes.length===115&&H.nodes.every(n=>all.get(key(n.word))?.rank===n.rank),"H saved node/rank changed");
  requireFact(H.nodes.filter(n=>old.has(key(n.word))).length===37&&nodes.filter(n=>!old.has(key(n.word))).length===78,"37/78 split");
  requireFact(H.nodes.reduce((n,x)=>n+x.row.predecessors.length,0)===116&&H.missing.length===0,"saved edge count or missing record");
  const union=new Set([...F.nodes,...H.nodes].map(n=>key(n.word)));
  requireFact(union.size===212&&nodes.every(n=>union.has(key(n.word))),"union membership");
  requireFact(M.sorted_nodes.every(n=>n.inherited===old.has(key(n.word))),"inherited flags");
  requireFact(eq(H.roots,roots)&&eq(M.root_family,roots),"root rank data");
  return {closure:115,saved_edges:116,old:134,overlap:37,new:78,union:212,predecessor_evaluations:0,rank_assignments:0};
 });
 group("03","Literal inheritance templates and exact required APIs",()=>{
  for(const n of ["inherited_lookups","inherited_row","inherited_width","checked_rows"])requireFact(decl(S,n)===decl(body("inheritance_donor"),n),"template "+n);
  const api=body("prefix_certificate");
  requireFact(norm(decl(api,"checkedRows_closed")).includes(norm("(checked : CheckedRows tree pred) {p q : Word} {r : Nat} (hp : lookup tree p = some r) (hq : q ∈ pred p) : ∃ s, lookup tree q = some s ∧ s < r")),"checkedRows_closed interface");
  requireFact(norm(decl(api,"lookup_all")).includes(norm("(h : tree.All P) {w : Word} {r : Nat} (hr : lookup tree w = some r) : P w r")),"lookup_all interface");
  requireFact(norm(decl(S,"inherited_row")).includes(norm("checkedRows_closed FSixteenHighTailRankCertificate.checked_fast_rows hp hq")),"old row provider");
  requireFact(norm(decl(S,"inherited_width")).includes(norm("lookup_all FSixteenHighTailRankCertificate.checked_widths hp")),"old width provider");
  return {literal_templates:4,old_row_or_width_evaluation:0};
 });
 group("04","78 new leaves and exact212-position row/width proof assemblies",()=>{
  requireFact(!!tree&&!!oldMap,"tree group incomplete");
  const fresh=nodes.filter(n=>!oldMap.has(JSON.stringify(n.word)));
  newNames=new Map(fresh.map((n,i)=>[JSON.stringify(n.word),"new_fast_row_"+String(i).padStart(3,"0")]));
  const expected=fresh.map((n,i)=>({name:"new_fast_row_"+String(i).padStart(3,"0"),word:n.word,rank:n.rank}));
  requireFact(eq(M.new_leaf_names,expected),"new leaf map");
  requireFact((S.match(/^private theorem new_fast_row_\d{3} /gm)||[]).length===78,"new leaf count");
  for(const n of fresh){
   const name=newNames.get(JSON.stringify(n.word));
   const target=`private theorem ${name} :\n checkRow rankTree SevenColumn.fastPrefixPredecessors ${JSON.stringify(n.word)} ${n.rank} = true := by\n decide +kernel`;
   requireFact(norm(decl(S,name))===norm(target),"new leaf body "+name);
  }
  function proof(t,width){
   if(!t)return"True.intro";
   const word=JSON.stringify(t.word),old=oldMap.has(word);
   const mid=old?`(inherited_${width?"width":"row"} ${word} ${t.rank} (by decide +kernel))`:(width?"(by decide +kernel)":newNames.get(word));
   return `⟨${proof(t.left,width)}, ${mid}, ${proof(t.right,width)}⟩`;
  }
  for(const [name,width] of [["checked_fast_rows",false],["checked_widths",true]]){
   const d=decl(S,name),rhs=d.slice(d.indexOf(":= by")+5).trim();
   requireFact(norm(rhs)===norm("exact "+proof(tree,width)),"All-tree assembly "+name);
  }
  return {new_rows:78,inherited_rows:134,new_width_obligations:78,inherited_widths:134,row_predicate_evaluations:0};
 });
 group("05","Complete-enumeration direction and exact age provider",()=>{
  const api=body("prefix_certificate"),fast=body("fast_inverse"),age=body("age_provider");
  requireFact(norm(decl(api,"checkedRows_of_complete_enumeration")).includes(norm("(checked : CheckedRows tree fast) (complete : ∀ p q, q ∈ pred p → q ∈ fast p) : CheckedRows tree pred")),"completeness contract");
  requireFact(norm(decl(fast,"fastPrefixPredecessors_mem_iff")).includes(norm("s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p")),"iff contract");
  requireFact(norm(decl(S,"checked_rows")).includes(norm("(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h")),"membership direction");
  const ageHeader=decl(age,"numeric_time_le_rank").split(":= by")[0];
  const expected=`theorem numeric_time_le_rank (tree : RankTree)
    (hrows : CheckedRows tree SevenColumn.prefixPredecessors)
    (hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true))
    (n : Nat) (hn : 0 < n) (t : Nat) :
    ∀ (d : Nat → Nat) (L r : Nat),
      Canonical (orbit n t) d L → 5 ≤ L →
      lookup tree (wordPrefix (columnSum d L) 5) = some r →
      t ≤ r `;
  requireFact(norm(ageHeader)===norm(expected),"full12 age provider");
  return {complete_direction:"original membership to fast membership via .mpr",provider_arity:12,provider_replay:0};
 });
 group("06","Five roots, full8 theorem, ordered application and t8 boundary",()=>{
  const rootWords=roots.map(r=>r.word);
  requireFact(norm(decl(S,"finiteHRoots"))===norm("def finiteHRoots : List Word := "+JSON.stringify(rootWords)),"five roots definition");
  const lookups=roots.map(r=>`lookup rankTree ${JSON.stringify(r.word)} = some ${r.rank}`).join(" ∧ ");
  requireFact(norm(decl(S,"lookup_five_roots"))===norm(`theorem lookup_five_roots : ${lookups} := by decide +kernel`),"five root lookup theorem");
  requireFact(norm(decl(S,"checked_initials"))===norm("theorem checked_initials : finiteHRoots.all (checkInitial rankTree 7) = true := by decide +kernel"),"root bound7");
  const numberDecl=decl(S,"numeric_after_eight_no_five_h_roots"),header=numberDecl.slice(numberDecl.indexOf("numeric_after_eight_no_five_h_roots")+"numeric_after_eight_no_five_h_roots".length,numberDecl.indexOf(":=")).trim();
  requireFact(norm(header)===norm(M.numeric_header+" : "+M.numeric_result),"full8 header");
  requireFact(eq(M.numeric_arguments,["n","t","hn","ht","d","L","hd","hL"])&&eq(M.public_arities,[0,0,0,0,0,8]),"ordered8 and public arities");
  requireFact(eq(M.numeric_age_call.arguments,["rankTree","checked_rows","checked_widths","n","hn","t","d","L","r","hd","hL","hr"]),"ordered age arguments");
  requireFact(norm(numberDecl).includes(norm("P196.Direct196Nongrowth.EarlierFiveAncestryCuts.numeric_time_le_rank rankTree checked_rows checked_widths n hn t d L r hd hL hr")),"actual age call");
  requireFact(norm(numberDecl).endsWith(norm("exact rank_age_conflict t r ht hr7 htime")),"final age contradiction");
  requireFact(norm(decl(S,"rank_age_conflict"))===norm("private theorem rank_age_conflict (t r : Nat) (ht : 8 ≤ t) (hr : r ≤ 7) (htr : t ≤ r) : False := by omega"),"two Nat scalar statement");
  return {root_ranks:roots.map(r=>r.rank),caller_arguments:8,age_provider_arguments:12,min_age:8,min_width:5};
 });
 group("07","All six imported public audits and axiom query names",()=>{
  const names=["checked_fast_rows","checked_rows","checked_widths","checked_initials","lookup_five_roots","numeric_after_eight_no_five_h_roots"];
  const starts=[...A.matchAll(/^example\b/gm)].map(m=>m.index);
  requireFact(starts.length===6,"six audit examples");
  for(let i=0;i<names.length;i++){
   const stop=i+1<starts.length?starts[i+1]:A.indexOf("\n#print axioms",starts[i]);
   requireFact(stop>starts[i],"audit boundary");
   const ex=A.slice(starts[i],stop).trim(),p=ex.indexOf(":=");
   requireFact(p>0,"audit assignment");
   const h=ex.slice("example".length,p).trim();
   const d=decl(S,names[i]),q=d.indexOf(":=");
   const sourceH=d.slice(d.indexOf(names[i])+names[i].length,q).trim();
   requireFact(norm(h)===norm(sourceH),"audit full type "+names[i]);
   requireFact(norm(ex.slice(p+2))===norm(names[i]+(i===5?" n t hn ht d L hd hL":"")),"audit arguments "+names[i]);
  }
  requireFact(eq([...A.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),names.map(n=>"P196.Direct196Nongrowth.HFiveFiniteRankCertificate."+n)),"all six axiom queries");
  return {examples:6,arities:[0,0,0,0,0,8],axiom_queries:6};
 });
 group("08","Two reversible text-creation pairs and unchanged author history",()=>{
  const inv=json("inverse");requireFact(eq(inv.counts,{pairs:2,stages:2,positions:2,whole_bodies:3}),"inverse counts");
  for(const [id,w] of Object.entries(inv.pool))requireFact(U.rawIdentity(U.utf8Encode(w.body,33554432)).computed_git_blob===id,"inverse whole body");
  function edit(text,ops){for(const o of ops){requireFact(text.slice(o.position,o.position+o.delete_text.length)===o.delete_text,"inverse text deletion");text=text.slice(0,o.position)+o.insert_text+text.slice(o.position+o.delete_text.length);}return text;}
  for(const pair of inv.pairs){
   requireFact(pair.initial==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"&&pair.stages.length===1,"creation pair boundary");
   for(const st of pair.stages){requireFact(edit(inv.pool[st.before].body,st.forward)===inv.pool[st.after].body,"forward creation");requireFact(edit(inv.pool[st.after].body,st.reverse)===inv.pool[st.before].body,"reverse creation");}
  }
  requireFact(inv.pool[I.roles.source].body===S&&inv.pool[I.roles.audit].body===A,"inverse selected bytes");
  const h=json("history"),ac=json("author_checks");
  requireFact(eq(ac.summary,{total:7,passed:7,failed:0}),"original author first7 result");
  requireFact(h.whole_blob_fetch.outcome==="FETCH_REJECTED_NO_LOCAL_BODY"&&h.whole_blob_fetch.replayed===false,"failed whole fetch history");
  requireFact(h.replacement_transport.projection.computed_git_blob===I.roles.closure&&h.selected_changes_after_first.length===0,"replacement/history selected");
  requireFact(h.preparation.length===2&&h.preparation.every(x=>x.outcome==="ABORTED_BEFORE_DISPATCH"),"author preparation history");
  return {inverse_pairs:2,stages:2,positions:2,bodies:3,author_first:{total:7,passed:7,failed:0},author_replay:0};
 });
 group("09","Exact F16 native receipt and independent source-only boundary",()=>{
  const nr=json("f16_native_result"),nb=json("f16_native_binding");
  requireFact(nr.status==="THREEPASS_EXACT_SELECTED_TARGET"&&nb.status===nr.status,"parent native reported status");
  requireFact(nr.selected.source.git_blob===I.roles.f16_source&&nr.selected.audit.git_blob===I.roles.f16_audit,"parent exact selected native");
  requireFact(nb.selected_source.git_blob===I.roles.f16_source&&nb.unchanged_audit.git_blob===I.roles.f16_audit,"parent binding pins");
  requireFact(nr.stages.length===3&&nr.stages.every(s=>s.status==="PASS"&&s.exit_code===0&&!s.timed_out),"three parent stages");
  requireFact(nr.stages.slice(1).every(s=>s.same_object_unchanged===true),"parent same object");
  requireFact(nr.outputs.olean.git_blob==="256530dc6355cbbd73d9390ff9f959923facd0bd"&&nr.selected_and_dependency_unchanged===true,"parent object binding");
  requireFact(nb.native_admission_owner===365&&nb.registry_mutations===0,"admission ownership");
  requireFact(I.operations.lean===0&&I.operations.native===0&&I.operations.inverse_evaluation===0&&I.operations.rank_propagation===0&&I.operations.ancestor_replay===0,"review scope");
  const manual=json("independent_manual");
  requireFact(manual.topics.length===16&&manual.helper_assessments.length===4&&manual.verdict==="NO_MATERIAL_SOURCE_OR_API_DEFECT_IDENTIFIED; NEW_H_KERNEL_AND_NATIVE_VERIFICATION_PENDING","manual scope");
  return {parent_native:"exact F16 THREEPASS reported",new_H_native:"not invoked",parent_gate_replay:0,manual_topics:16};
 });
 const failed=obs.filter(o=>!o.pass).length;
 return {schema:"p196.h-five-independent436-source-observations.v1",status:failed?"FAIL_SOURCE_OBSERVATION":"PASS_SOURCE_DATA_API_ONLY_UNCOMPILED",summary:{total:obs.length,passed:obs.length-failed,failed},observations:obs,selected:{source:I.pool[I.roles.source].record,audit:I.pool[I.roles.audit].record},operations:{new_bounded_literal_comparison:1,author_replay:0,ancestor_replay:0,inverse_evaluation:0,rank_propagation:0,row_predicate_evaluation:0,kernel_leaf_evaluation:0,lean:0,native:0},qualification:"This comparison reads fixed source/data/API/receipt text only. It does not execute any predecessor function, rank proof, kernel leaf, old checker or native process."};
}
