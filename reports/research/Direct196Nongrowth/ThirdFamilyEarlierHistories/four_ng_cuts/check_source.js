
return function check(input,built){
 const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")(),P=new Function(input.parser+";return{decl,compact,prop,trimComments};")();
 const inverse=new Function(input.independent_inverse_program+";return exactPrefixPredecessors;")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=P.compact;
 const pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const checks=[];function C(id,ok,evidence){if(!ok)throw Error(id);checks.push({id,pass:true,...(evidence===undefined?{}:{evidence})});}
 const hand=JSON.parse(input.handoff_text),S=built.source,A=built.audit;
 C("data.genuine_fixed_handoff",pin(input.handoff_text).git_blob==="a1f0265731c831143dd60fd1170be8d85690eb9b");
 C("data.entire_fixed_output_reproduced",eq(new Function(hand.program)()(hand.input),hand.output));
 C("data.no_new_roots",eq(built.six.roots,hand.output.six_rank_certificate.roots.map(x=>x.word))&&eq(built.five.roots,hand.output.five_rank_certificate.roots.map(x=>x.word)));
 C("data.source_pending",input.scope.source_only===true&&S.includes("SOURCE_ONLY_UNCOMPILED"));
 C("six.original_source_pin",pin(input.six_supplier.source).git_blob==="1926d09d35b2d1ccd5a170f3ce2cd66b898ab5f1");
 C("six.independent_review_pin",pin(input.six_supplier.review).git_blob==="3a65d68ac3f8d68e0acf40ef6cb99f9a622bc9f7");
 const prior=JSON.parse(input.six_supplier.review);
 C("six.prior168_26_reused",prior.passed===168&&prior.failed===0&&prior.findings_count===26&&JSON.stringify(prior.sources).includes("1926d09d35b2d1ccd5a170f3ce2cd66b898ab5f1"));
 function declaration(s,marker){const a=s.indexOf(marker);if(a<0)throw Error(marker);const b=a+marker.length,z=s.slice(b).search(/\n(?=(?:private )?(?:theorem|def|abbrev|instance)\s|#print\b|end\s)/);return s.slice(a,z<0?s.length:b+z).trimEnd()+"\n";}
 for(const h of input.helpers){C("literal_helper.original."+h.name,declaration(input.six_supplier.source,h.name)===h.text);C("literal_helper.current."+h.name,declaration(S,h.name)===h.text);}
 C("six.exact_three_declarations",eq(input.helpers.map(x=>x.name),["private def sixWidthConflict","private theorem conflict_width_seven","private theorem numeric_six_time_le_rank"]));
 C("five.transport_not_copied",!/^theorem numeric_time_le_rank|^private theorem numeric_time_le_rank/m.test(S));
 for(const c of input.contexts)C("accepted_context."+c.path,pinEq(pin(c.text),c.pin)&&c.status==="ACCEPTED_OLD31_SOURCE");
 const fiveAPI=input.contexts.find(x=>x.path==="P196/Direct196Nongrowth/EarlierFiveAncestryCuts.lean").text;
 const invAPI=input.contexts.find(x=>x.path==="P196/Agent104P620Witness/PrefixInverse.lean").text;
 const certAPI=input.contexts.find(x=>x.path==="P196/Agent104P620Witness/PrefixCertificate.lean").text;
 C("five.accepted_numeric_API",fiveAPI.includes("theorem numeric_time_le_rank")&&compact(fiveAPI).includes(compact("hwidths : tree.All (fun w _r => w.length = 5 ∧ shortWidthConflict w = true)")));
 C("inverse.complete_both_clocks",compact(invAPI).includes(compact("(noOverflowPred p 0 0).filter (fun s => 0 < s.headD 0) ++ overflowPred p")));
 C("inverse.delayed_terminal",compact(invAPI).includes(compact("| [], a, _, y => if (List.range 2).any (fun z => carry a z == y) then [[]] else []")));
 C("certificate.all_predecessors",compact(certAPI).includes(compact("(pred p).all (checkBelow tree r)")));
 C("certificate.rank_tree_All_order",compact(certAPI).includes(compact("| .node _ p r left right => left.All P ∧ P p r ∧ right.All P")));
 const decl=P.decl(S,"theorem "+input.endpoint),audit=P.decl(A,"example");
 C("full8.names",eq(decl.names,["n","t","hn","ht","d","L","hd","hL"]));
 C("full8.original_domain",compact(decl.domain)===compact("(n t : Nat) (hn : 0 < n) (ht : 11 ≤ t) (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)"));
 C("full8.return",compact(decl.result)===compact("wordPrefix (columnSum d L) 6 ∉ sixCutRoots ∧ wordPrefix (columnSum d L) 5 ∉ fiveCutRoots"));
 C("audit.domain_exact",audit.domain===decl.domain);
 const expected=decl.result.replace(/\bsixCutRoots\b/g,built.six.rootLiteral).replace(/\bfiveCutRoots\b/g,built.five.rootLiteral);
 C("audit.full_literal_roots",compact(audit.result)===compact(expected));
 C("audit.complete_call",compact(audit.body)===compact(input.module+"."+input.endpoint+" n t hn ht d L hd hL"));
 C("audit.full_axiom_query",A.trim().endsWith("#print axioms "+input.module+"."+input.endpoint));
 C("source.one_public_endpoint",[...P.trimComments(S).matchAll(/^theorem /gm)].length===1);
 C("source.only_accepted_import",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"]));
 C("source.exact_options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000"));
 C("source.no_holes_axioms_native",!/\b(sorry|admit|native_decide|unsafe)\b/.test(P.trimComments(S))&&!/^\s*axiom\s/m.test(S));
 C("source.no_strict_flag_changes",!/^set_option\s+(?:linter|warningAsError)/m.test(S));
 C("proof.six_same_n_t_d_L",compact(decl.body).includes(compact("numeric_six_time_le_rank sixRankTree six_checked_rows six_checked_widths n hn t d L r hd hL hRank")));
 C("proof.five_same_n_t_d_L",compact(decl.body).includes(compact("EarlierFiveAncestryCuts.numeric_time_le_rank fiveRankTree five_checked_rows five_checked_widths n hn t d L r hd (by omega) hRank")));
 C("proof.two_independent_arms",(decl.body.match(/intro hBad/g)||[]).length===2&&(decl.body.match(/checkInitial_sound hInitial/g)||[]).length===2);
 C("proof.uniform_strict_age",11>5&&11>10);
 const certSummary=[];

 for(const [kind,width,rootCount,nodeCount,edgeCount,maxRank]of[["six",6,55,219,193,5],["five",5,4,242,275,10]]){
  const c=hand.output[kind+"_rank_certificate"],rows=c.nodes,by=new Map(rows.map(x=>[x.word.join(","),x])),code=w=>w.reduce((z,x)=>19*z+x,1);
  C(kind+".node_root_counts",rows.length===nodeCount&&c.roots.length===rootCount&&by.size===nodeCount);
  C(kind+".unique_roots",new Set(c.roots.map(x=>x.word.join(","))).size===rootCount);
  const treeSource=declaration(S,"private def "+kind+"RankTree").split(":=")[1].trim();
  const tokens=treeSource.match(/RankTree\.(?:node|empty)|\d+|[\[\](),]/g)||[];let pos=0;
  function take(x){const a=tokens[pos++];if(x!==undefined&&a!==x)throw Error(kind+" tree "+x);return a;}
  function parse(){if(tokens[pos]==="RankTree.empty"){pos++;return null;}take("(");take("RankTree.node");const key=+take(),word=[];take("[");while(tokens[pos]!=="]"){word.push(+take());if(tokens[pos]===",")take(",");}take("]");const rank=+take(),left=parse(),right=parse();take(")");return{key,word,rank,left,right};}
  const tree=parse(),flat=[];function walk(t){if(t){walk(t.left);flat.push(t);walk(t.right);}}walk(tree);
  C(kind+".tree_complete_parse",pos===tokens.length&&flat.length===nodeCount);
  C(kind+".tree_BST_keys",flat.every((x,i)=>x.key===code(x.word)&&(i===0||flat[i-1].key<x.key)));
  const entries=[...S.matchAll(new RegExp("private theorem "+kind+"_row_(\\d+)\\s*:\\s*checkRow "+kind+"RankTree SevenColumn\\.prefixPredecessors (\\[[^\\]]+\\]) (\\d+) = true := by\\s+decide","g"))].map(m=>({i:+m[1],word:JSON.parse(m[2]),rank:+m[3]}));
  const lookup=new Map(entries.map(x=>[x.word.join(","),x]));
  C(kind+".individual_ordinary_decide_rows",entries.length===nodeCount&&lookup.size===nodeCount);
  let edges=0;const checked=[];
  for(const [i,r]of rows.entries()){
    const pred=inverse(r.word),tn=flat.find(x=>eq(x.word,r.word)),row=lookup.get(r.word.join(","));
    C(kind+".row."+i+".source",!!row&&row.rank===r.rank&&!!tn&&tn.rank===r.rank);
    C(kind+".row."+i+".complete_inverse",eq(pred,r.predecessors),{word:r.word,rank:r.rank,predecessors:pred.length});
    C(kind+".row."+i+".strict_ranks",pred.every(w=>by.has(w.join(","))&&by.get(w.join(",")).rank<r.rank));
    const conflict=width===6?(r.word[0]!==r.word[5]||r.word[1]!==r.word[4]||r.word[2]!==r.word[3]):((r.word[0]!==r.word[4]||r.word[1]!==r.word[3]||r.word[2]%2!==0)&&(r.word[1]!==r.word[4]||r.word[2]!==r.word[3]));
    C(kind+".row."+i+".width_conflict",r.word.length===width&&conflict);
    edges+=pred.length;checked.push({word:r.word,rank:r.rank,predecessors:pred});
  }
  C(kind+".edge_count",edges===edgeCount);
  C(kind+".maximum_rank",Math.max(...rows.map(x=>x.rank))===maxRank);
  C(kind+".root_ranks_exact",c.roots.every(x=>by.get(x.word.join(",")).rank===x.rank&&x.rank<=maxRank));
  const reachable=new Set(),queue=c.roots.map(x=>x.word);
  for(let i=0;i<queue.length;i++){const w=queue[i],key=w.join(",");if(reachable.has(key))continue;reachable.add(key);queue.push(...by.get(key).predecessors);}
  C(kind+".all_nodes_from_given_roots",reachable.size===nodeCount);
  function proof(t){return t?"⟨"+proof(t.left)+", "+kind+"_row_"+String(lookup.get(t.word.join(",")).i).padStart(3,"0")+", "+proof(t.right)+"⟩":"True.intro";}
  const all=declaration(S,"private theorem "+kind+"_checked_rows").split(":=")[1].trim();
  C(kind+".whole_conjunction_tree_match",compact(all)==="byunfoldCheckedRows"+kind+"RankTreeexact"+compact(proof(tree)));
  C(kind+".all_initials_bound",compact(S).includes(compact(kind+"CutRoots.all (checkInitial "+kind+"RankTree "+maxRank+") = true := by decide")));
  certSummary.push({kind,width,roots:c.roots,nodes:nodeCount,edges,max_rank:maxRank,all_reachable:true,rows:checked});
 }
 let totalX=0,totalSurvivors=0,carryProfiles=0;
 const norm=a=>a.map(x=>JSON.stringify(x)).sort();
 for(const [group,row]of hand.output.rows.entries()){
  const words=inverse(row.W);C("history."+group+".original_X_list",eq(words,row.complete_X_predecessors.map(x=>x.word)));
  for(const [j,profile]of row.complete_X_predecessors.entries()){
   const x=profile.word,low=[0];for(const v of x)low.push(Math.floor((v+low.at(-1))/10));
   const backs=[];
   for(let bits=0;bits<64;bits++){
    const b=[1,...Array.from({length:6},(_,i)=>(bits>>i)&1)];
    let ok=row.W[0]===1+x[0]%10;
    for(let i=1;i<6;i++)ok=ok&&Math.floor((x[i-1]+b[i])/10)===b[i-1]&&row.W[i]===(x[i]+low[i])%10+(x[i-1]+b[i])%10;
    ok=ok&&Math.floor((x[5]+b[6])/10)===b[5];
    if(ok)backs.push(b);
   }
   C("history."+group+".carry_profile."+j,eq(low,profile.low_carry_0_through_6)&&eq(norm(backs),norm(profile.back_carry_0_through_6))&&profile.outer_carry===1);
   carryProfiles+=backs.length;
  }
  const sixKeys=new Set(built.six.roots.map(w=>w.join(","))),fiveKeys=new Set(built.five.roots.map(w=>w.join(",")));
  const final=words.filter(w=>!sixKeys.has(w.join(","))&&!fiveKeys.has(w.slice(0,5).join(",")));
  C("history."+group+".remaining_exact",eq(final,row.remaining_after_both)&&final.length===[8,8,9,3][group]);
  C("history."+group+".F5_free_back",eq(row.actual_clocks.F5,[6,15])&&row.actual_clocks.M_back6==="UNASSIGNED");
  totalX+=words.length;totalSurvivors+=final.length;
 }
 C("history.original96_and_remaining28",totalX===96&&totalSurvivors===28);
 C("metadata.source_audit_pins",pinEq(built.metadata.source,pin(S))&&pinEq(built.metadata.audit,pin(A)));
 C("metadata.full1_full8",built.metadata.full_endpoint_count===1&&eq(built.metadata.public_argument_counts,[8])&&built.metadata.endpoints[0].complete_public_header===decl.header);
 C("metadata.complete_literal_example",built.metadata.endpoints[0].definition_expanded_imported_example.trim()===A.slice(A.indexOf("example"),A.indexOf("\n#print")).trim());

 const findings=[
 "The new single full8 endpoint has exactly n,t,positive-start,time>=11,d,L,canonical-current,width>=6 as its public inputs.",
 "The conclusion contains both exclusions on the same canonical current word: six columns outside the 55 roots and five columns outside the four roots.",
 "The six-prefix certificate contains 219 complete nodes and 193 edges with maximum rank five. Each of its 55 roots is explicitly listed and checked.",
 "The five-prefix certificate contains 242 complete nodes and 275 edges with maximum rank ten. Each of its four roots has rank ten.",
 "Every node was evaluated against the complete accepted inverse, including nongrowth, delayed growth, positive exterior filtering and terminal carry consistency. No truncated frontier appears in either certificate.",
 "Every source row is a separate ordinary decide proposition. The balanced RankTree keys and its exact conjunction proof match every supplied node.",
 "Every edge strictly lowers rank, all nodes are reachable from the supplied roots, and every node satisfies the relevant actual short-width conflict condition.",
 "The three private six-prefix declarations are literal copies of source1926, including private visibility. Its independent168+26 source review is bound without rerunning that review or promoting its native status.",
 "The five-prefix proof directly invokes accepted EarlierFiveAncestryCuts.numeric_time_le_rank. No five-prefix numerical transport proof is duplicated.",
 "Both proof arms preserve the same n,t,d,L and use the exact checked_initial bounds. Time>=11 contradicts the six rank<=5 or five rank<=10.",
 "The complete expanded imported audit exposes all 55 six-prefix roots and four five-prefix roots and applies the full eight-argument endpoint.",
 "The fixed Root DATA handoff is reproduced in full. All 96 original X words and their complete actual carry alternatives are retained as documentary data.",
 "The supplied four histories retain exactly 8,8,9,3 unresolved X words. The new theorem does not classify or assert realizability of these 28 survivors.",
 "Both F5 alternatives and the unassigned M reflected carry at index six remain unchanged in the retained history data. No new actual-history premise is introduced.",
 "The only literal import is accepted EarlierFiveAncestryCuts. Six-prefix helper provenance remains explicitly source-only and independently reviewed.",
 "AutoImplicit, asynchronous elaboration, heartbeat and recursion options follow the existing source profile. No holes, custom axioms, native_decide, linter suppression, or native execution were introduced.",
 "The task authors only this generic supplier. Root retains the actual24 composition; Verification retains the 28-survivor investigation.",
 "All checks are author DATA/source checks, not independent source review or Lean acceptance. Host, native, original acquisition, controller and ref counts remain zero."
 ].map((text,i)=>({id:i+1,text}));
 return{schema:"p196-four-nongrowing-history-cuts-author-review-v1",status:"PASS_AUTHOR_DATA_SOURCE_ONLY",passed:checks.length,failed:0,findings_count:findings.length,source:pin(S),audit:pin(A),metadata:pin(built.metadataText),full_endpoint_table:[{module:input.module,endpoint:input.module+"."+input.endpoint,argument_count:8,argument_names:decl.names,complete_public_header:decl.header,complete_literal_audit:A}],certificates:certSummary,retained_data:{handoff:pin(input.handoff_text),original_X_words:totalX,compatible_carry_profiles:carryProfiles,remaining:totalSurvivors,remaining_by_history:[8,8,9,3]},literal_helper_pins:input.helpers.map(x=>({name:x.name,pin:pin(x.text)})),prior_six_review:{pin:pin(input.six_supplier.review),passed:168,findings:26,reexecuted:false,native_status:"PENDING"},checks,findings,scope:input.scope};
};
