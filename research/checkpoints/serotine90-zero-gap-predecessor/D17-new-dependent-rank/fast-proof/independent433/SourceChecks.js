
function reviewD17FastProof(input,U){
 const out=[],need=(p,m)=>{if(!p)throw Error(m);},compact=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const body=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(body(r));
 const selected=body("source"),old=body("prior_source"),audit=body("audit");
 function declaration(s,name){
  const m=new RegExp("(?:^|\\n)(?:private )?(?:theorem|def) "+name+"\\b").exec(s);
  need(m,"Missing declaration "+name);
  const start=m.index+(s[m.index]==="\n"?1:0),tail=s.slice(start);
  const end=/\n(?:private )?(?:theorem |def |#print |end )/.exec(tail);
  const full=tail.slice(0,end?end.index:tail.length).trim(),cut=full.indexOf(":=");
  need(cut>=0,"Declaration delimiter "+name);
  return{full,header:full.slice(0,cut).trim(),proof:full.slice(cut+2).trim()};
 }
 const observe=(id,f)=>{try{out.push({id,status:"PASS",details:f()});}catch(e){out.push({id,status:"FAIL",error:String(e.message||e)});}};
 observe("complete-new-packet-and-exact-prior-closure",()=>{
  need(Object.keys(input.pool).length===input.whole_bodies,"Complete body count");
  for(const [sha,e] of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(sha===r.computed_git_blob,"Whole pool key");}
  const ai=J("author_index");
  for(const f of ai.files){const e=input.pool[f.record.computed_git_blob];need(e,"Missing author file "+f.path);U.assertIdentity(e.record,f.record,f.path);}
  need(input.roles.prior_peer_index==="50bc7511692225f0bed62a9b3a2c755b64787294"&&input.roles.prior_peer_review==="5c83fcf69dcc95f04d7cecc77a3ddfb54fc762af","Exact original closed peer");
  const first=J("first_complete");
  need(first.source_body===selected&&first.audit_body===audit,"Whole first complete pair");
  need(input.roles.source===first.selected.source.computed_git_blob&&input.roles.audit===first.selected.audit.computed_git_blob,"Fixed selected pair");
  return{whole_bodies:input.whole_bodies,author_files:ai.files.length,prior11_topic18_peer_replayed:false};
 });
 observe("four-proof-edits-and-complete-text-inverse",()=>{
  const inv=J("proof_edit_inverse");
  need(eq(inv.counts,{pairs:1,stages:4,positions:4,whole_bodies:2}),"Exact inverse counts");
  need(inv.before_body===old&&inv.after_body===selected,"Whole predecessor and successor");
  let s=old;
  for(const e of inv.stages){need(s.slice(e.offset,e.offset+e.deleted.length)===e.deleted,"Recorded deleted span "+e.label);s=s.slice(0,e.offset)+e.inserted+s.slice(e.offset+e.deleted.length);}
  need(s===selected,"Exact complete forward text");
  for(const e of [...inv.stages].reverse()){need(s.slice(e.offset,e.offset+e.inserted.length)===e.inserted,"Recorded inserted span "+e.label);s=s.slice(0,e.offset)+e.deleted+s.slice(e.offset+e.inserted.length);}
  need(s===old,"Exact complete reverse text");
  need(eq(inv.stages.map(e=>e.label),["FastInverse import","Proof documentation","196 private fast checks","Full relation transport"]),"Only the intended edit regions");
  return{pairs:1,stages:4,positions:4,whole_bodies:2,text_inverse_only:true,predecessor_inverse_evaluation:0};
 });
 observe("unchanged-tree-roots-public-types-bodies-and-audit",()=>{
  for(const n of ["rankTree","cutRoots"])need(declaration(selected,n).full===declaration(old,n).full,"Literal definition "+n);
  const names=["checked_rows","checked_widths","checked_initials","cut_root_count","numeric_after_five_no_new_dependent_prefix"];
  need(eq(Array.from(selected.matchAll(/^theorem (\w+)/gm),m=>m[1]),names),"Unchanged public endpoint list");
  for(const n of names){const a=declaration(selected,n),b=declaration(old,n);need(a.header===b.header,"Exact public type "+n);if(n!=="checked_rows")need(a.full===b.full,"Exact remaining public body "+n);}
  need(input.roles.audit==="b4f85ef7d4d5b3555ef78161784434fda8b2584c","Unchanged whole imported audit");
  need(eq(selected.match(/^import .+$/gm),["import P196.Direct196Nongrowth.EarlierFiveAncestryCuts","import P196.Agent104P620Witness.FastInverse"]),"Exact selected import replacement");
  need(!selected.includes("D17First256Predecessors"),"Removed direct table dependency");
  return{full_arities:[0,0,0,0,8],unchanged_definitions:2,unchanged_public_types:5,unchanged_other_public_bodies:4,unchanged_audit:true};
 });
 observe("private-fast-checks-and-full-relation-transport",()=>{
  const names=Array.from(selected.matchAll(/^private theorem (row_\d{3})\b/gm),m=>m[1]);
  need(names.length===196,"All196 selected row proofs");
  for(let i=0;i<names.length;i++){
   const n="row_"+String(i).padStart(3,"0");need(names[i]===n,"Exact row order");
   const a=declaration(selected,n),b=declaration(old,n);
   need(a.header.replace("SevenColumn.fastPrefixPredecessors","SevenColumn.prefixPredecessors")===b.header,"Unchanged word/rank obligation "+n);
   need(compact(a.proof)==="bydecide","Ordinary unexecuted decision proof "+n);
  }
  const oldRows=declaration(old,"checked_rows").proof,newRows=declaration(selected,"checked_rows").proof;
  const tuple=oldRows.split("\n").map(s=>s.trim()).find(s=>s.startsWith("exact ⟨"));
  need(tuple,"Original complete conjunction tuple");
  const expected="by have hFast : CheckedRows rankTree SevenColumn.fastPrefixPredecessors := by "+tuple+" exact checkedRows_of_complete_enumeration hFast (fun p q h => (SevenColumn.fastPrefixPredecessors_mem_iff).mpr h)";
  need(compact(newRows)===compact(expected),"Only hFast plus exact complete-enumeration transport");
  const fastHeader=declaration(body("fast_inverse"),"fastPrefixPredecessors_mem_iff").header;
  need(compact(fastHeader)===compact("theorem fastPrefixPredecessors_mem_iff {p s : List Nat} : s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"),"Exact unconditional fast/full membership equivalence");
  const api=declaration(body("prefix_certificate"),"checkedRows_of_complete_enumeration").header;
  need(compact(api)===compact("theorem checkedRows_of_complete_enumeration {tree : RankTree} {pred fast : Word → List Word} (checked : CheckedRows tree fast) (complete : ∀ p q, q ∈ pred p → q ∈ fast p) : CheckedRows tree pred"),"Exact full-to-fast transport obligation");
  return{private_rows:196,private_decisions_executed:0,tuple_preserved:true,membership_direction:"full -> fast via .mpr",additional_API_premises:0};
 });
 observe("manual-scope-history-and-source-only-boundary",()=>{
  const ar=J("author_review"),ai=J("author_index"),manual=J("manual");
  need(ar.author_comparison_invocations===0&&ai.author_comparison_invocations===0,"Author manual-only status");
  need(ar.native_calls===0&&ar.inverse_evaluation===0&&ar.rank_recomputation===0,"Author execution boundary");
  need(ai.retained_nodes===196&&ai.retained_cut_roots===142&&ai.retained_maximum_rank===4,"Reported unchanged certificate scope");
  need(manual.topics.length===8&&manual.operations.new_comparison_invocations===0,"Frozen substantive manual review before this invocation");
  need(input.roles.original_failure_receipt==="8530c0800e9267dca6f5972ccdc5999b025ffeab","Preserved original failure receipt");
  need(input.prior_closed_complete_input.computed_git_blob==="402a6728c0c35ab6139bc34b85b1548bcc986b00","Complete prior history custody");
  need(selected.includes("The three original D roots remain unresolved."),"No principal-root closure claim");
  return{manual_topics:8,old11_observation_and18_topic_review_reused:true,source_changes_after_first:0,native_admission_not_claimed:true,principal_D_roots:"OPEN"};
 });
 const passed=out.filter(x=>x.status==="PASS").length;
 return{schema:"P196_D17_FAST_PROOF_INDEPENDENT433_RESULT_V1",status:passed===out.length?"PASS_SOURCE_API_DELTA_OBSERVATIONS_ONLY":"FAIL_RETAINED",summary:{total:out.length,passed,failed:out.length-passed},observations:out,invocation:1,operations:{lean:0,native:0,private_decide:0,inverse_algorithm:0,rank:0,generator:0,numerical_model:0,old_checker_replay:0},qualification:"Proof-only source/API delta review. No row evaluation, rank computation, compiler success, runtime bound, or principal-root closure is inferred."};
}
