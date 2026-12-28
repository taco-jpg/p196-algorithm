function reviewSymbolicW(input,U){
 const observations=[],need=(v,m)=>{if(!v)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),c=s=>s.replace(/\s+/g,"");
 const body=r=>input.pool[input.roles[r]].body,J=r=>JSON.parse(body(r));
 const L=body("local_source"),A=body("actual_source"),map=J("map"),index=J("author_index");
 const obs=(id,f)=>{try{observations.push({id,status:"PASS",details:f()});}catch(e){observations.push({id,status:"FAIL",error:String(e.message||e)});}};
 function decl(s,name){const re=new RegExp("(?:^|\\n)(?:private )?theorem "+name+"\\b"),m=re.exec(s);need(m,"Missing "+name);const start=m.index+(s[m.index]==="\n"?1:0),tail=s.slice(start),next=/\n(?:private theorem|theorem|#print|end )/.exec(tail);const full=tail.slice(0,next?next.index:tail.length).trim(),i=full.indexOf(":=");need(i>=0,"Declaration delimiter "+name);return{full,header:full.slice(0,i).trim(),proof:full.slice(i+2).trim()};}
 obs("complete-custody-selected-pairs-final-author-packet",()=>{
  need(input.whole_bodies===Object.keys(input.pool).length,"Whole body count");
  for(const [sha,e] of Object.entries(input.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(r.computed_git_blob===sha,"Pool key");}
  for(const [role,record] of Object.entries(input.selected))need(input.roles[role]===record.computed_git_blob,"Selected "+role);
  need(index.paths.length===17&&index.total_publication_paths===18,"Author path coverage");
  for(const p of index.paths){const e=input.pool[p.record.computed_git_blob];need(e,"Missing author path "+p.path);U.assertIdentity(e.record,p.record,p.path);}
  return{complete_bodies:input.whole_bodies,selected_files:4,author_paths:18};
 });
 obs("complete-public-headers-audits-and-applications",()=>{
  need(eq(map.endpoints.map(e=>e.arity),[8,9,9]),"Full arities");
  for(const e of map.endpoints){
   const local=e.module.endsWith("TenPrefixLocalObstructions"),s=local?L:A,audit=body(local?"local_audit":"actual_audit");
   const h=decl(s,e.name).header.replace(new RegExp("^theorem "+e.name+"\\s*"),"");
   need(c(h)===c(e.header),"Literal public header "+e.name);
   need(c(audit).includes(c("example "+e.header+" := "+e.name+" "+e.args.join(" "))),"Full imported application "+e.name);
   need(audit.includes("#print axioms "+e.module+"."+e.name),"Complete audit query "+e.name);
  }
  return{full_arities:[8,9,9],complete_imported_results:3};
 });
 obs("literal-donor-copies-and-complete-private-manual-coverage",()=>{
  let count=0;
  for(const [s,list] of [[L,map.local_literal_copies],[A,map.actual_literal_copies]])for(const item of list){
   need(decl(s,item.name).full===item.body,"Selected copied declaration "+item.name);
   need(input.pool[item.donor]&&input.pool[item.donor].body.includes(item.body),"Whole donor "+item.name);count++;
  }
  need(count===24,"Copied declaration count");
  const assessed=J("peer_manual").helper_assessments;
  for(const [s,module] of [[L,"local"],[A,"actual"]])for(const m of s.matchAll(/^private theorem (\w+)/gm))need(assessed.some(x=>x.module===module&&x.name===m[1]),"Manual helper coverage "+m[1]);
  need(assessed.length===40,"Forty private declarations");
  return{literal_copies:24,private_assessments:40,ancestor_proof_replay:0};
 });
 obs("universal-scalar-bound-and-cancellation-inlets",()=>{
  const required=[
   [L,"grow_ten_outer",["(hx : x ≤ 18)","10 + 10 * c = x + 1"]],
   [L,"ng_fourteen_next",["(hb : b ≤ 1)","(hc : c = x / 10)","(hr : 1 = (x + b) / 10)"]],
   [L,"grow_five_after_sixteen",["(hc : c = (x + 1) / 10)","5 + 10 * (c + 1) = x + 16 + 1 + b"]],
   [L,"low_one_back_zero_cannot_emit_zero",["(hc : c = (x + 1) / 10)","0 + 10 * (c + 0) = 2 * x + 1 + b"]],
   [A,"one_outer",["(hx : 0 < x)","(hc : c ≤ 1)"]],
   [A,"seven_after_ten",["(hb : b ≤ 1)","(hz : z ≤ 1)","(hr : b = (x + z) / 10)"]],
   [A,"eleven_after_seven",["(hb : b ≤ 1)","(hz : z ≤ 1)","11 + 10 * (c + h) = x + (6 + 9 * h) + h + b"]],
   [A,"zero_residual",["(hc : c = x / 10)","(hr : b = (x + z) / 10)","k + 10 * (c + 0) = x + k + 0 + b"]],
   [A,"one_residual",["(hx : x ≤ 18)","(hz : z ≤ 1)","(hc : c = (x + 1) / 10)"]],
   [A,"nine_tail",["(hx : x ≤ 18)","0 + 10 * (c + 1) = x + 9 + 1 + 1"]]
  ];
  for(const [s,name,parts] of required){const h=decl(s,name).header;for(const part of parts)need(c(h).includes(c(part)),"Scalar inlet "+name);}
  need(c(A).includes(c("(hq.2.2.1 3 h3N) (back_bit q N 4 hq) (low_step_one q 3 hLow3) (back_step q N 3 hq h3N) he3")),"one_residual actual bounds");
  need(c(A).includes(c("(q 4) (carry q 5) (hq.2.2.1 4 h4N) he4")),"nine_tail actual coefficient bound");
  return{new_scalar_helpers:12,max_new_Nat_values:5,manual_counterexample_or_gap:"NONE_FOUND",scalar_execution:0};
 });

 obs("local-boundaries-and-same-canonical-ancestry",()=>{
  const local4=decl(L,"no_output_ten_fifteen_fourteen_zero"),local5=decl(L,"no_output_ten_six_five_zero_zero"),actual=decl(A,"numeric_one_seven_eleven_five_zero_three_parents");
  need(c(local4.header).includes(c("(hN : 4 ≤ N)"))&&!local4.header.includes("(h4 :"),"First local endpoint leaves fifth coefficient unrestricted");
  need(c(local5.header).includes(c("(hN : 5 ≤ N)")),"Second local endpoint boundary N5");
  for(const s of [local4.proof,local5.proof])need(s.includes("ten_growing_outer_ports")&&s.includes("low_one_back_zero_cannot_emit_zero"),"Both mode cases and terminal low/back contradiction");
  const snippets=[
   "canonical_exists (orbit n (t - 1)) (orbit_positive n hn (t - 1))",
   "canonical_exists (orbit n (t - 2)) (orbit_positive n hn (t - 2))",
   "canonical_next_map n (t - 1) b d K L hb hdNext",
   "canonical_next_map n (t - 2) c b M K hc hbNext",
   "previous_width_lower (columnSum b K) K L 8 hL9 hWidthB",
   "previous_width_lower (columnSum c M) M K 7 hK8 hWidthC",
   "hMapC i (Nat.lt_of_lt_of_le hi hK5)",
   "exact ⟨b,K,hb,hK8,hGrow,hWidth,hMapB,hRemaining⟩"
  ];
  for(const s of snippets)need(c(actual.proof).includes(c(s)),"SAME ancestry and width operand: "+s);
  const clocks=decl(A,"actual_clocks").header;
  need(c(clocks).includes(c("4 ≤ t - 1 ∧ t - 1 + 1 = t ∧ t - 2 + 1 = t - 1")),"Boundary age5 clocks");
  const mapProof=decl(A,"canonical_next_map").proof;
  need(c(mapProof).includes(c("DecimalPrefixObstruction.canonical_columns_agree (step (orbit n s)) f d (nextWidth q K) L hf hdStep")),"Exact canonical uniqueness provider call");
  need(c(mapProof).includes(c("(hrep i (by rw [hw]; exact hi)).symm.trans (hcols i (by rw [hw]; exact hi))")),"Representation orientation and SAME bounded map");
  const removed=[
   "TenPrefixLocalObstructions.no_output_ten_six_five_zero_zero (columnSum c M) M hcA hM5 h0 h1 h2 h3 h4",
   "FourColumnForcedGrowthAndClosing.numeric_no_prefix_ten_fifteen_five_zero n (t - 1) hn hAge b K hb hK4 ⟨h0,h1,h2,h3⟩",
   "TenPrefixLocalObstructions.no_output_ten_fifteen_fourteen_zero (columnSum c M) M hcA hM4 h0 h1 h2 h3"
  ];
  for(const s of removed)need(c(actual.proof).includes(c(s)),"Ordered exclusion application");
  return{local_minimum_widths:[4,5],actual_age_boundary:5,derived_widths:["L>=9","K>=8","M>=7"],same_actual_ancestors:2,exclusion_calls:3};
 });
 obs("six-symbolic-cases-three-survivors-and-source-only-cone",()=>{
  const candidates=[[10,6,5,0,0],[10,6,14,0,0],[10,6,14,9,9],[10,15,5,0,0],[10,15,14,0,0],[10,15,14,9,9]];
  const classify=decl(A,"symbolic_preceding_parents").header;
  for(const w of candidates)need(c(classify).includes("=["+w.join(",")+"]"),"Complete symbolic necessary case "+w);
  const survivors=[[10,6,14,0,0],[10,6,14,9,9],[10,15,14,9,9]];
  need(eq(map.surviving_words,survivors),"Exactly three recorded survivors");
  const actual=decl(A,"numeric_one_seven_eleven_five_zero_three_parents");
  for(const w of survivors)need(c(actual.header).includes("=["+w.join(",")+"]"),"Entire retained actual result "+w);
  for(const w of [candidates[0],candidates[3],candidates[4]])need(!c(actual.header).includes("=["+w.join(",")+"]"),"Excluded word absent from public result "+w);
  for(const [s,names] of [[L,["no_output_ten_fifteen_fourteen_zero","no_output_ten_six_five_zero_zero"]],[A,["numeric_one_seven_eleven_five_zero_three_parents"]]])for(const name of names)need(!/\b(?:omega|native_decide|sorry|admit)\b/.test(decl(s,name).proof),"Public proof contains no solver or hole "+name);
  need(eq((L.match(/^import .+$/gm)||[]),["import P196.Foundations.LychrelDigitSums"]),"Local canonical Foundation import");
  need(eq((A.match(/^import .+$/gm)||[]),["import P196.Direct196Nongrowth.TenPrefixLocalObstructions","import P196.Direct196Nongrowth.FourColumnForcedGrowthAndClosing"]),"Actual minimal import pair");
  const cone=J("author_input").semantic_source_cone;
  for(const role of cone){const imports=body(role).match(/^import .+$/gm)||[];need(imports.every(s=>!/(?:ActualPrefix|PrefixInverse|PrefixCertificate|Rank)/.test(s)),"Historical finite machinery is not an import: "+role);}
  return{symbolic_necessary_cases:6,actual_surviving_words:survivors,public_solver_calls:0,finite_imports:0,existence_of_survivors_not_claimed:true};
 });
 obs("complete-construction-inverse-and-prepublication-revision",()=>{
  const inv=J("inverse"),revision=J("actual_prepublication_revision_artifact");
  need(eq(inv.counts,{pairs:4,stages:5,positions:15,whole_bodies:6}),"Recorded construction counts");
  need(inv.pairs.length===4&&Object.keys(inv.pool).length===6,"Complete construction bodies");
  for(const [sha,e] of Object.entries(inv.pool)){const r=U.rawIdentity(U.utf8Encode(e.body,33554432));U.assertIdentity(r,e.record,sha);need(r.computed_git_blob===sha,"Inverse pool identity");}
  const apply=(s,spans)=>{for(const p of spans){need(s.slice(p.position,p.position+p.delete_text.length)===p.delete_text,"Exact recorded deleted span");s=s.slice(0,p.position)+p.insert_text+s.slice(p.position+p.delete_text.length);}return s;};
  let stages=0,positions=0;
  for(const p of inv.pairs){
   let state=inv.pool[p.initial].body;
   for(const s of p.stages){need(state===inv.pool[s.before].body,"Stage input");const after=apply(state,s.forward);need(after===inv.pool[s.after].body,"Forward whole body");need(apply(after,s.reverse)===state,"Reverse whole body");state=after;stages++;positions+=s.forward.length;}
   need(state===inv.pool[p.final].body,"Final selected construction");
   need(Object.values(input.selected).some(r=>r.computed_git_blob===p.final),"Selected final target");
  }
  need(stages===5&&positions===15,"Actual construction count");
  need(revision.spans.length===11&&revision.inverse_spans.length===11,"Eleven prepublication changes");
  need(apply(revision.before.body,revision.spans)===revision.after.body,"Exact prepublication successor");
  need(apply(revision.after.body,revision.inverse_spans)===revision.before.body,"Exact prepublication predecessor");
  need(revision.after.body===A&&revision.comparison_invocations===0&&revision.native_invocations===0,"Prepublication chronology and selected actual body");
  need(index.source_changes_after_first===0,"No selected edit after first complete publication");
  return{pairs:4,stages:5,positions:15,whole_bodies:6,prepublication_spans:11,text_inverse_only:true,inverse_algorithm_execution:0};
 });
 obs("qualified-history-existing-receipts-and-independent-scope",()=>{
  const old=J("author_checks"),history=J("history"),manual=J("peer_manual"),author=J("author_review");
  need(eq(old.summary,{total:21,passed:21,failed:0})&&old.invocation===1,"Literal first author21 outcome");
  need(old.lean_or_native_execution===0&&old.predecessor_inverse_or_rank_or_numerical_execution===0&&old.old_observation_replay===0,"Author execution qualification");
  need(history.source_or_comparison_failures.length===0&&history.source_comparison_invocations_before_intent===0,"Retained preparation chronology");
  need(history.prepublication_revision.computed_git_blob===input.roles.actual_prepublication_revision_artifact,"Whole correction history join");
  for(const role of ["primitive_peer_index","primitive_peer_review","four_column_peer_index","four_column_peer_review","carry_peer_index","carry_peer_review","four_column_author_first_result","four_column_author_focused_result"])need(input.pool[input.roles[role]],"Existing closed receipt and qualified history: "+role);
  need(manual.helper_assessments.length===40&&manual.topics.length===18,"Complete meaningful manual coverage");
  need(manual.contribution_disclosure&&input.contribution_disclosure,"Parent contribution disclosure");
  need(input.execution_before_intent,"Independent pre-invocation record");
  return{author_observations_replayed:0,existing_receipts_reused:true,manual_helpers:40,manual_topics:18,own_four_column_authorship_disclosed:true,source_changes:0};
 });
 const passed=observations.filter(x=>x.status==="PASS").length;
 return{schema:"P196_SYMBOLIC_W_INDEPENDENT433_SOURCE_RESULT_V1",status:passed===observations.length?"PASS_SOURCE_API_OBSERVATIONS_ONLY":"FAIL_RETAINED",summary:{total:observations.length,passed,failed:observations.length-passed},observations,invocation:1,operations:{lean:0,native:0,finite_search:0,inverse_algorithm:0,rank:0,model:0,author_or_ancestor_checker_replay:0},qualification:"Independent selected-source/API review and exact text/custody observations. No compilation, kernel verification, survivor realization, actual cycle closure, or global P196 conclusion."};
}
