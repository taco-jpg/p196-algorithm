const checks=[],observations=[];
const J=JSON.stringify,K=J,C=s=>s.replace(/\s+/g,"");
function check(id,ok,details){checks.push({id,status:ok?"PASS":"FAIL",...(details===undefined?{}:{details})});if(!ok)throw Error(id);}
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
 for(const [n,raw] of Object.entries(input.bodies)){const p=H.textPin(raw),e=input.pins[n];equal("pin."+n,p,{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});}
 for(const [n,raw] of Object.entries(input.rawData)){const p=H.textPin(raw),e=input.dataPins[n];equal("pin.data."+n,p,{bytes:e.bytes,sha256:e.sha256,git_blob:e.git_blob});}
 const s=input.bodies.source,a=input.bodies.audit,sel=JSON.parse(input.rawData.selection),saved=JSON.parse(input.rawData.savedData);
 equal("source.imports",s.match(/^import .+$/gm),["import P196.Agent104P620Witness.FastInverse","import P196.Direct196Nongrowth.Actual196VariableWidthRank"]);
 equal("audit.import",a.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FirstJSixColumnImmediatePCuts"]);
 check("source.no_untrusted_escape",!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"")));
 check("source.explicit_options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false"));
 const targets=D(s,"twentyThreeOTargets"),rows=D(s,"savedRows"),pairs=D(s,"survivingOPPairs"),roots=D(s,"excludedP"),tree=T(s),nodes=walk(tree);
 equal("counts.literal",[targets.length,rows.length,pairs.length,roots.length,nodes.length],[23,23,47,12,27]);
 equal("targets.selection",targets,sel.twentyThreeOTargets);equal("rows.selection",rows,sel.savedRows);equal("pairs.selection",pairs,sel.survivingOPPairs);equal("roots.selection",roots,sel.excludedP);
 equal("targets.definition_alignment",targets,rows.map(r=>r[0]));
 const oldOPairs=D(input.bodies.donor_O,"survivingNOPairs");
 equal("targets.parent_projection",targets,oldOPairs.map(p=>p[1]));
 equal("targets.unique",new Set(targets.map(K)).size,23);
 equal("targets.inherited_phases",[targets.filter(p=>p[0]===4).length,targets.filter(p=>p[0]===17).length],[5,18]);
 equal("data.origin_counts",[saved.rows.length,saved.ranked.length],[778,334]);
 equal("selection.origin_pin",sel.source,{git_blob:input.dataPins.savedData.git_blob,bytes:input.dataPins.savedData.bytes,sha256:input.dataPins.savedData.sha256});
 equal("selection.summary",sel.counts,{mathematical_nodes:27,mathematical_edges:18,proof_nodes:27,proof_edges:18,old_rows:0,new_rows:27,auxiliary_old_nodes:0,excluded_roots:12,root_rank_max:3,proof_rank_max:3,O_targets:23,original_OP_pairs:61,surviving_OP_pairs:47,unique_surviving_P:43});
 equal("selection.no_old_copy",sel.chosen_old_trees,[]);
 const rowMap=new Map(saved.rows.map(n=>[K(n.target),n])),rankMap=new Map(saved.ranked.map(n=>[K(n.word),n])),selMap=new Map(sel.nodes.map(n=>[K(n.word),n])),clMap=new Map(sel.selected_closure_nodes.map(n=>[K(n.word),n]));
 equal("tree.unique",new Set(nodes.map(n=>K(n.word))).size,27);
 equal("tree.selection_keys",nodes.map(n=>K(n.word)).sort(),[...selMap.keys()].sort());
 equal("tree.closure_keys",nodes.map(n=>K(n.word)).sort(),[...clMap.keys()].sort());
 let edges=0;
 nodes.forEach((n,i)=>{
  const k=K(n.word),sn=selMap.get(k),cn=clMap.get(k),rn=rankMap.get(k),sr=rowMap.get(k);
  check("node.saved_presence."+i,!!sn&&!!cn&&!!rn&&!!sr);
  check("node.width_digits."+i,n.word.length===6&&n.word.every(d=>Number.isInteger(d)&&d>=0&&d<=18));
  equal("node.pivot."+i,n.pivot,code(n.word));check("node.pivot_order."+i,i===0||nodes[i-1].pivot<n.pivot);
  equal("node.lookup."+i,lookup(tree,n.word),n.rank);
  equal("node.saved_rank."+i,[sn.rank,cn.rank,rn.rank],[n.rank,n.rank,n.rank]);
  equal("node.saved_edges."+i,[sn.predecessors,cn.predecessors,rn.predecessors],[sr.predecessors,sr.predecessors,sr.predecessors]);
  equal("node.new_only."+i,[sn.in_selected_P_closure,sn.reuse],[true,null]);
  equal("node.phase_partition."+i,[...sr.nonOverflow,...sr.overflow],sr.predecessors);
  equal("row.exact_new_contract."+i,C(U.decl(s,"row_"+i)),C("private theorem row_"+i+" : checkRow rankTree SevenColumn.fastPrefixPredecessors "+k+" "+n.rank+" = true := by decide +kernel"));
  edges+=sr.predecessors.length;
  sr.predecessors.forEach((p,j)=>{
   const pr=lookup(tree,p);
   check("edge.closed_lower."+i+"."+j,pr!==null&&pr<n.rank,{word:n.word,rank:n.rank,predecessor:p,predecessor_rank:pr});
  });
 });
 equal("edges.exact",[edges,sel.selected_closure_edges],[18,18]);
 equal("tree.maximum_rank",Math.max(...nodes.map(n=>n.rank)),3);
 equal("source.row_declarations",[...s.matchAll(/^private theorem row_(\d+)\b/gm)].map(m=>Number(m[1])),Array.from({length:27},(_,i)=>i));
 const index=new Map(nodes.map((n,i)=>[K(n.word),i]));
 const formula=t=>t?"("+formula(t.left)+" ∧ checkRow rankTree SevenColumn.fastPrefixPredecessors "+K(t.word)+" "+t.rank+" = true ∧ "+formula(t.right)+")":"True";
 const proof=t=>t?"⟨"+proof(t.left)+", row_"+index.get(K(t.word))+", "+proof(t.right)+"⟩":"True.intro";
 equal("aggregation.full_All_shape",C(U.decl(s,"fast_checked_rows")),C("private theorem fast_checked_rows : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by change "+formula(tree)+" exact "+proof(tree)));
 const oldCounts={old_M62:62,old_N25:25,donor_O:91,old_rank78:78,old_K38:38},overlapResults=[];
 for(const [name,count] of Object.entries(oldCounts)){
  const os=walk(T(input.bodies[name])),keys=new Set(os.map(n=>K(n.word))),overlap=nodes.filter(n=>keys.has(K(n.word))).map(n=>n.word);
  equal("overlap.old_count."+name,os.length,count);
  equal("overlap.none."+name,overlap,[]);
  overlapResults.push({name,pin:input.pins[name].git_blob,nodes:os.length,overlap:[]});
 }
 roots.forEach((p,i)=>{
  const sr=sel.root_ranks[i],r=lookup(tree,p);
  equal("root.saved_word."+i,sr.word,p);equal("root.saved_rank."+i,r,sr.rank);
  check("root.rank_bound."+i,r!==null&&r<=3);
 });
 equal("roots.unique",new Set(roots.map(K)).size,12);
 equal("roots.maximum",Math.max(...roots.map(p=>lookup(tree,p))),3);
 const rootSet=new Set(roots.map(K)),kept=[],removed=[],pairPhases=[];
 let total=0;
 rows.forEach(([p,qs],i)=>{
  const sr=rowMap.get(K(p));check("coverage.saved_target."+i,!!sr);
  equal("coverage.exact_row."+i,qs,sr.predecessors);
  equal("coverage.phase_partition."+i,[...sr.nonOverflow,...sr.overflow],qs);
  equal("coverage.distinct_members."+i,new Set(qs.map(K)).size,qs.length);
  qs.forEach((q,j)=>{
   const inNG=sr.nonOverflow.some(x=>K(x)===K(q)),inG=sr.overflow.some(x=>K(x)===K(q));
   check("coverage.one_saved_phase."+i+"."+j,inNG!==inG);
   const pair=[p,q];total++;
   if(rootSet.has(K(q)))removed.push(pair);
   else {kept.push(pair);pairPhases.push({O:p,P:q,saved_P_phase:inNG?"nongrowing":"growing",inherited_O_outer:p[0]});}
  });
 });
 equal("coverage.raw_pair_count",total,61);
 equal("coverage.excluded_occurrences",removed.length,14);
 equal("coverage.all_excluded_roots_used",new Set(removed.map(p=>K(p[1]))).size,12);
 equal("survivors.complete_correlated_filter",pairs,kept);
 equal("survivors.distinct_pairs",new Set(pairs.map(K)).size,47);
 equal("survivors.unique_P",new Set(pairs.map(p=>K(p[1]))).size,43);
 equal("survivors.inherited_O_phases",[pairs.filter(p=>p[0][0]===4).length,pairs.filter(p=>p[0][0]===17).length],[19,28]);
 equal("survivors.saved_P_phases",[pairPhases.filter(p=>p.saved_P_phase==="nongrowing").length,pairPhases.filter(p=>p.saved_P_phase==="growing").length],[28,19]);
 pairs.forEach(([p,q],i)=>{
  check("pair.target."+i,targets.some(x=>K(x)===K(p)));
  check("pair.saved_member."+i,rowMap.get(K(p)).predecessors.some(x=>K(x)===K(q)));
  check("pair.not_excluded."+i,!rootSet.has(K(q)));
 });

 const renameO=t=>t.replaceAll("sevenNTargets","twentyThreeOTargets").replaceAll("survivingNOPairs","survivingOPPairs").replaceAll("excludedO","excludedP");
 for(const n of ["checked_rows","checked_coverage","predecessor_covered","checked_survivors","surviving_predecessor"])
  equal("literal_O_helper_reuse."+n,C(U.decl(s,n)),C(renameO(U.decl(input.bodies.donor_O,n))));
 equal("public.checked_initials",C(U.decl(s,"checked_initials")),C("theorem checked_initials : excludedP.all (checkInitial rankTree 3) = true := by decide +kernel"));
 const publicNames=[...s.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
 equal("public.names",publicNames,["checked_rows","checked_initials","numeric196_after54_no_excluded_P","numeric196_O_predecessor_supported"]);
 equal("public.arities",publicNames.map(n=>U.signature(s,n).names.length),[0,0,5,8]);
 const expectedTime="theorem numeric196_after54_no_excluded_P (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) : wordPrefix (columnSum d L) 6 ∉ excludedP := by intro hroot have hc := (List.all_eq_true.mp checked_initials) (wordPrefix (columnSum d L) 6) hroot obtain ⟨r, hr, hr3⟩ := checkInitial_sound hc have htime := Actual196VariableWidthRank.numeric196_time_le_rank rankTree 6 (by omega) (by omega) checked_rows t (by omega) d L hd r hr omega";
 equal("public.exact_time_proof",C(U.decl(s,"numeric196_after54_no_excluded_P")),C(expectedTime));
 const expectedSupport="theorem numeric196_O_predecessor_supported (t : Nat) (ht : 54 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (p : Word) (hp : p ∈ twentyThreeOTargets) (hpred : wordPrefix (columnSum d L) 6 ∈ SevenColumn.prefixPredecessors p) : (p, wordPrefix (columnSum d L) 6) ∈ survivingOPPairs := by exact surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after54_no_excluded_P t ht d L hd)";
 equal("public.exact_same_prefix_support",C(U.decl(s,"numeric196_O_predecessor_supported")),C(expectedSupport));
 equal("public.time_binders",U.signature(s,"numeric196_after54_no_excluded_P").names,["t","ht","d","L","hd"]);
 equal("public.support_binders",U.signature(s,"numeric196_O_predecessor_supported").names,["t","ht","d","L","hd","p","hp","hpred"]);
 equal("private.arities",["predecessor_covered","surviving_predecessor"].map(n=>U.signature(s,n).names.length),[4,5]);
 const rp=U.signature(input.bodies.rank_adapter,"numeric196_time_le_rank");
 equal("provider.rank_exact_header",C(rp.header),C("theorem numeric196_time_le_rank (tree : RankTree) (k : Nat) (hk1 : 1 ≤ k) (hk24 : k ≤ 24) (hRows : CheckedRows tree SevenColumn.prefixPredecessors) (t : Nat) (ht : 50 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit 196 t) d L) (r : Nat) (hRank : lookup tree (wordPrefix (columnSum d L) k) = some r) : t - 50 ≤ r"));
 equal("provider.rank_full12",rp.names,["tree","k","hk1","hk24","hRows","t","ht","d","L","hd","r","hRank"]);
 equal("provider.fast_iff",C(U.signature(input.bodies.fast_inverse,"fastPrefixPredecessors_mem_iff").header),C("theorem fastPrefixPredecessors_mem_iff {p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"));
 equal("provider.pins",[input.pins.rank_adapter.git_blob,input.pins.prefix_certificate.git_blob,input.pins.fast_inverse.git_blob,input.pins.donor_O.git_blob],["9699be0fc2061bd78f8d418dd65a4ccd070cac6c","ad2f0d745b82ac796e7008894254f753ee396817","a5e80f654296ce09aae0d129ece2f3448e74c8b4","206a09fe974e1aacb61783c0268dfa8a1e1fdf17"]);
 const cert=input.bodies.prefix_certificate;
 check("provider.wordCode",C(cert).includes(C("def wordCode (w : Word) : Nat := w.foldl (fun a d => 19 * a + d) 1")));
 check("provider.whole_word_lookup",cert.includes("else if w = p then some r else none"));
 check("provider.complete_checkRow",C(cert).includes(C("def checkRow (tree : RankTree) (pred : Word → List Word) (p : Word) (r : Nat) : Bool := (pred p).all (checkBelow tree r)")));
 check("provider.strict_checkBelow",C(cert).includes(C("| some s => decide (s < r)")));
 check("provider.initial_bound",C(cert).includes(C("| some r => decide (r ≤ bound)")));
 for(const n of ["checkedRows_of_complete_enumeration","checkInitial_sound"])
  check("provider.declaration."+n,U.decl(cert,n).length>0);
 check("time.symbolic_Nat_bound",54>=50&&54-50===4&&4>3&&1<=6&&6<=24,{certificate:"Write t=54+u with u>=0. Nat subtraction gives t-50=4+u>=4; the SAME lookup rank r<=3 contradicts the imported t-50<=r. No rank recomputation or time enumeration."});
 const calls=[
  {name:"checkedRows_of_complete_enumeration",where:"checked_rows",args:["fast_checked_rows","fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h"],snippet:"checkedRows_of_complete_enumeration (tree := rankTree) (pred := SevenColumn.prefixPredecessors) (fast := SevenColumn.fastPrefixPredecessors) fast_checked_rows (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)"},
  {name:"checkInitial_sound",where:"numeric196_after54_no_excluded_P",args:["hc"],snippet:"checkInitial_sound hc"},
  {name:"Actual196VariableWidthRank.numeric196_time_le_rank",where:"numeric196_after54_no_excluded_P",args:["rankTree","6","by omega","by omega","checked_rows","t","by omega","d","L","hd","r","hr"],snippet:"Actual196VariableWidthRank.numeric196_time_le_rank rankTree 6 (by omega) (by omega) checked_rows t (by omega) d L hd r hr"},
  {name:"predecessor_covered",where:"surviving_predecessor",args:["p","q","hp","hq"],snippet:"predecessor_covered p q hp hq"},
  {name:"surviving_predecessor",where:"numeric196_O_predecessor_supported",args:["p","wordPrefix (columnSum d L) 6","hp","hpred","numeric196_after54_no_excluded_P t ht d L hd"],snippet:"surviving_predecessor p (wordPrefix (columnSum d L) 6) hp hpred (numeric196_after54_no_excluded_P t ht d L hd)"},
  {name:"numeric196_after54_no_excluded_P",where:"numeric196_O_predecessor_supported",args:["t","ht","d","L","hd"],snippet:"numeric196_after54_no_excluded_P t ht d L hd"}
 ];
 calls.forEach((c,i)=>{
  check("call.literal."+i,C(U.decl(s,c.where)).includes(C(c.snippet)));
  equal("call.ledger_arguments."+i,c.args,input.manualLedger.primary_calls[i].arguments);
  equal("call.ledger_name."+i,c.name,input.manualLedger.primary_calls[i].name);
 });
 equal("call.primary_explicit_total",calls.reduce((n,c)=>n+c.args.length,0),29);
 equal("call.transport_named_arguments",Object.keys(input.manualLedger.primary_calls[0].named_arguments),["tree","pred","fast"]);
 const starts=[...a.matchAll(/^example\b/gm)].map(m=>m.index);
 equal("audit.examples",starts.length,4);
 for(let i=0;i<starts.length;i++){
  const end=i+1<starts.length?starts[i+1]:a.indexOf("#print axioms",starts[i]);
  const ab=a.slice(starts[i],end).trim(),assign=ab.indexOf(":="),n=publicNames[i],sig=U.signature(s,n);
  check("audit.assignment."+i,assign>=0);
  equal("audit.exact_type."+i,C(ab.slice(0,assign)),C(sig.header.replace(new RegExp("^theorem\\s+"+n+"\\b"),"example")));
  equal("audit.full_application."+i,C(ab.slice(assign+2)),C(n+(sig.names.length?" "+sig.names.join(" "):"")));
 }
 const prints=x=>[...x.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]);
 equal("source.queries",prints(s),publicNames);
 equal("audit.queries",prints(a),publicNames.map(n=>"Direct196Nongrowth.FirstJSixColumnImmediatePCuts."+n));
 equal("audit.explicit_argument_total",publicNames.reduce((n,k)=>n+U.signature(s,k).names.length,0),13);
 observations.push(
 "Exact selected source, audit, providers, saved data and selected closure pins match the frozen input.",
 "The source has exactly27 selected P nodes and18 saved edges; every row is new and there are no auxiliary old rows.",
 "All pivots, complete-word lookups, ranks and row headers agree with the saved 778-row/334-ranked-node origin.",
 "Every saved edge of the selected closure reaches a strictly lower selected rank; no inverse computation or rank propagation was executed.",
 "The full nested CheckedRows proposition and all27 tuple leaves agree with the exact RankTree shape.",
 "There is zero node overlap with the exact held M62, N25 and O91 bodies; supplemental Low78 and K38 bodies are also disjoint.",
 "All12 excluded roots retain their saved ranks0/1/2/3; neither a global maximum from another tree nor an auxiliary rank changes the age54 claim.",
 "The age proof sends the SAME t,d,L,hd and prefix6 through all12 imported arguments and uses t-50>=4>3.",
 "The23 O targets are exactly the prior23 surviving N/O second components, preserving the five outer4 and eighteen outer17 phases.",
 "All61 original O/P occurrences agree with saved complete predecessor rows, including the saved nongrowing/growing partitions.",
 "Removing exactly14 occurrences of12 excluded roots preserves47 ordered correlated pairs and43 unique P words.",
 "Surviving correlations retain19 pairs from outer4 O targets and28 from outer17 O targets; P itself retains28 nongrowing and19 growing pairs.",
 "Coverage and CheckedRows transport use original-to-fast iff.mpr; no ordered-list equality or new inverse classifier is assumed.",
 "The unchanged donor membership helpers preserve p,q and their paired witness; public support adds no width, carry, growth or guard premise.",
 "Public0/0/5/8 types,29 primary source operands,three named transport arguments,13 audit operands andfour imported axiom queries agree.",
 "Survivors are necessary alternatives only. The independent worker performs no native run and keeps Root's native result as separate external evidence."
 );
 return {schema:"p196-agent387-P27-independent-review-v1",status:"PASS",checks:checks.length,findings:observations.length,records:checks,observations,caller_ledger:input.manualLedger,counts:{nodes:27,edges:18,old_rows:0,new_rows:27,auxiliary_nodes:0,roots:12,maximum_root_rank:3,time_bound:54,targets:23,original_pairs:61,removed_occurrences:14,surviving_pairs:47,unique_P:43,O_outer4_pairs:19,O_outer17_pairs:28,P_nongrowing_pairs:28,P_growing_pairs:19},overlaps:overlapResults,correlations:pairPhases,accounting:{independent_comparisons:1,native_executions:0,inverse_executions:0,rank_propagations:0,author_checker_replays:0,old_certificate_replays:0,source_changes:0,audit_changes:0},selected:input.pins.source,audit:input.pins.audit,claim:input.claim,qualifications:input.qualifications};
}catch(e){return {schema:"p196-agent387-P27-independent-review-v1",status:"FAIL",checks:checks.length,passed:checks.filter(c=>c.status==="PASS").length,records:checks,error:{name:e.name,message:e.message},native_executions:0,source_changes:0,audit_changes:0};}
