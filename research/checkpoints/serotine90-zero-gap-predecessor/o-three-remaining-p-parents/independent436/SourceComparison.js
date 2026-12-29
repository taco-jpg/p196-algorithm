function runThreeOPeer436(I,U){
 const B=I.bodies,S=B.source.body,A=B.audit.body,M=B.mini_source.body,MA=B.mini_audit.body,O=[];
 const n=s=>s.replace(/\s+/g,""),has=(s,t)=>n(s).includes(n(t)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const req=(x,msg)=>{if(!x)throw Error(msg);},raw=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const id=(a,b)=>a.bytes===b.bytes&&a.computed_git_blob===b.computed_git_blob&&a.sha256===b.sha256;
 function part(s,name){
  const m=new RegExp("^(?:private )?theorem "+name+"\\b","m").exec(s);req(m,"missing "+name);
  let t=s.slice(m.index),j=t.slice(1).search(/^(?:private theorem\b|theorem\b|def\b|end\b|\/--)/m);if(j>=0)t=t.slice(0,j+1);
  const z=/\s:=\s*by\b/.exec(t);req(z,"proof boundary "+name);
  return{all:t.trim(),header:t.slice(0,z.index).trim(),proof:t.slice(z.index+z[0].length).trim()};
 }
 function observe(name,f){try{f();O.push({name,pass:true});}catch(e){O.push({name,pass:false,error:String(e.message||e)});}}
 const C=[["o_three_growing_profile","q N hq hN hGrow hWord"],["o_three_nongrowing_profile","q N hq hN hZero hWord"],["o_three_remaining_p_parents","n t hn ht p o P O hp ho hO hWord"]];
 const T=[["checked_rows",""],["checked_widths",""],["lookup_p_roots",""],["numeric_after_three_no_p_five_zero_one","n t hn ht d L hd hL"]];
 observe("29 direct body identities and four selected bindings",()=>{
  req(Object.keys(B).length===29&&I.body_count===29,"body count");
  for(const [k,v]of Object.entries(B))req(id(raw(v.body),v.record),"identity "+k);
  for(const k of ["source","audit","mini_source","mini_audit"])req(id(B[k].record,I.selected[k]),"selected "+k);
 });
 observe("seven full audit types and ordered applications, including both let bindings",()=>{
  for(const [s,a,ns,list]of [[S,A,"OThreeRemainingPParents",C],[M,MA,"OThreeNongrowingPCuts",T]]){
   const starts=[...a.matchAll(/^example\b/gm)].map(x=>x.index);req(starts.length===list.length,"examples");
   req((a.match(/^#print axioms /gm)||[]).length===list.length,"axiom queries");
   for(let i=0;i<list.length;i++){
    const [name,args]=list[i],d=part(s,name),x=a.slice(starts[i],starts[i+1]||a.length),z=/\s:=\s*by\b/.exec(x);req(z,"audit separator");
    req(n(d.header.replace(new RegExp("^theorem "+name+"\\b"),""))===n(x.slice(0,z.index).replace(/^example\b/,"")),"full type "+name);
    const q="P196.Direct196Nongrowth."+ns+"."+name;
    req(has(x,"exact "+q+(args?" "+args:""))&&x.includes("#print axioms "+q),"ordered call "+name);
   }
  }
  const h=part(S,C[2][0]).header;
  for(const t of ["let q := columnSum p P","let u := columnSum o O","backCarry q P 5≤1","u 4=17 ∧ q 4=7 ∧ carry q 5=0","u 4=18 ∧ q 4=8 ∧ carry q 5=0"])req(has(h,t),"complete let/tail "+t);
 });
 observe("raw/canonical actual operands, phase ports and minimum domains",()=>{
  for(const t of ["next_zero_overflow q N 1 hq.1 hGrow","next_zero_overflow q N 3 hq.1 hGrow","carry_bounded q N hq.2.2.1 5 hN","backCarry_bounded q N 5 hq.2.2.1","even_no_overflow_inverse q N 0 5","even_no_overflow_inverse q N 1 0","even_no_overflow_inverse q N 2 1","even_no_overflow_inverse q N 3 0","canonical_next_map n (t-1) p o P O hp","numeric_after_three_no_p_five_zero_one n (t-1) hn hClock.2 p P hp hPFive","o_three_growing_profile q P hq hPFive hGrow hRawWord","o_three_nongrowing_profile q P hq hPFive hZero hRawWord"])req(has(S,t),"operand "+t);
  for(const t of ["ht : 4 ≤ t","hO : 5 ≤ O","9 ≤ O ∧ 8 ≤ P","∀ i, i<O → nextColumns q P i=u i"])req(has(part(S,C[2][0]).header,t),"canonical "+t);
  req(has(part(S,"age_four_clock").header,"(t-1)+1=t ∧ 3 ≤ t-1"),"clock4");
  req(has(part(S,"small_output_width").header,"L=5 ∨ L=6 ∨ L=7 ∨ L=8"),"width cases");
  for(const i of [0,1,2,3])req(has(part(S,"o_width_nine").proof,"hq.2.2.2.1 "+i+" (by decide)"),"width symmetry");
 });
 observe("scalar bounds, exact adapters and qualified provider",()=>{
  const bounds={scalar_outer_ten:["x≤18","c≤1"],scalar_outer_back:["b≤1"],scalar_zero_digit:["x≤18","c≤1"],scalar_two_after_zero:["x≤18","c≤1","b≤1","c=x/10"],scalar_two_after_ten:["x≤18","c≤1","b≤1","r≤1","c=(x+1)/10","10*b=x+r"],scalar_nine_from_zero:["x≤18","c≤1"],scalar_nine_back_zero:["b≤1"],scalar_growing_tail:["x≤18","c≤1","r≤1","c=(x+1)/10","0=(x+r)/10"],scalar_nongrowing_tail:["x≤18","c≤1","r≤1","c=x/10","0=(x+r)/10"]};
  for(const [name,bs]of Object.entries(bounds))for(const b of bs)req(has(part(S,name).header,b),"bound "+name+" "+b);
  for(const name of ["fringe_carry_equations","fringe_growing_equation","canonical_next_map","bit_one"])req(part(S,name).all===part(B.literal_helper_donor.body,name).all,"literal copy "+name);
  req(has(part(S,"fringe_nongrowing_equation").proof,"next_column_no_overflow q N i hi hq.2.2.2.1 hZero"),"new adapter");
  req((S.match(/NormalizationBridge\.canonical_admissible/g)||[]).length===2,"two qualified calls");
  for(const [name]of C)req(!/\bomega\b/.test(part(S,name).proof),"public omega");
  req(!/\b(?:sorry|admit|axiom|native_decide)\b/.test(S+"\n"+M),"proof escape");
 });

 observe("saved literal alternatives and four-node miniature data",()=>{
  const P=JSON.parse(B.saved_O_projection.body),Q=JSON.parse(B.saved_four_node_projection.body);
  for(const e of I.selected_saved_rows){const x=P.selected.find(x=>eq(x.word,e.word));req(x&&x.row.r===e.row,"O row");req(eq(x.row.nonOverflow,[e.nonGrowing])&&eq(x.row.overflow,[e.growing]),"O alternatives");}
  req(Q.closure.length===4&&Q.missing.length===0,"four saved rows");
  const nodes=[...M.matchAll(/RankTree\.node\s+(\d+)\s+\[([0-9,\s]+)\]\s+(\d+)/g)].map(x=>({word:x[2].split(",").map(Number),rank:Number(x[3])}));
  req(nodes.length===4,"four tree nodes");
  for(const e of I.expected_new_nodes){const x=Q.closure.find(x=>eq(x.word,e.word));req(x&&x.rank===e.rank&&x.row.r===e.row&&eq(x.row.predecessors,e.parents),"saved node");req(nodes.some(x=>eq(x.word,e.word)&&x.rank===e.rank),"literal node");}
 });
 observe("complete fast obligations and the matching old/new rank-time calls",()=>{
  req((M.match(/decide \+kernel/g)||[]).length===4,"four fast obligations");
  I.expected_new_nodes.forEach((e,i)=>req(has(part(M,"fast_row_"+String(i).padStart(3,"0")).header,"checkRow rankTree SevenColumn.fastPrefixPredecessors ["+e.word.join(",")+"] "+e.rank+" = true"),"fast row "+i));
  for(const t of ["(pred := SevenColumn.prefixPredecessors)","(fast := SevenColumn.fastPrefixPredecessors)","(SevenColumn.fastPrefixPredecessors_mem_iff (p := p) (s := q)).mpr h"])req(has(M,t),"complete direction");
  req(has(B.prefix_certificate.body,"complete : ∀ p q, q ∈ pred p → q ∈ fast p"),"transport contract");
  req(has(B.fast_inverse.body,"s ∈ fastPrefixPredecessors p ↔ s ∈ prefixPredecessors p"),"iff direction");
  req(has(B.old_O35_source.body,"RankTree.node 3128069 [5,0,1,0,4] 2"),"old P50104");
  req((M.match(/numeric_time_le_rank/g)||[]).length===3,"three calls");
  req(has(M,"P196.Direct196Nongrowth.OElevenSavedRankCuts.rankTree P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_rows P196.Direct196Nongrowth.OElevenSavedRankCuts.checked_widths n hn t d L 2 hd hL hLookup"),"old tree call");
  req((n(M).match(/rankTreechecked_rowschecked_widthsnhntdL2hdhLhLookup/g)||[]).length===2,"two mini calls");
  req(has(B.earlier_five.body,"(n : Nat) (hn : 0 < n) (t : Nat) : ∀ (d : Nat → Nat) (L r : Nat), Canonical (orbit n t) d L → 5 ≤ L → lookup tree (wordPrefix (columnSum d L) 5) = some r → t ≤ r"),"numeric contract");
 });
 observe("exact two-qualifier correction and complete text inverse",()=>{
  const old=B.source_before_namespace.body;req(old.replaceAll(":= canonical_admissible",":= NormalizationBridge.canonical_admissible")===S,"qualifier-only change");
  for(const [name]of C)req(part(old,name).header===part(S,name).header,"unchanged type");
  const F=JSON.parse(B.first_complete.body);req(F.selected.source.body===old,"original source");for(const k of ["audit","mini_source","mini_audit"])req(F.selected[k].body===B[k].body,"unchanged first "+k);
  const V=JSON.parse(B.inverse.body),D=new Map(Object.values(V.bodies).map(x=>[x.record.computed_git_blob,x.body]));let stages=0,positions=0;
  for(const pair of V.pairs)for(const stage of pair.stages){
   stages++;positions+=stage.edits.length;const before=D.get(stage.before.computed_git_blob),after=D.get(stage.after.computed_git_blob);req(typeof before==="string"&&typeof after==="string","whole inverse bodies");
   const edits=[...stage.edits].sort((a,b)=>a.char_offset-b.char_offset);let f=before;
   for(const e of [...edits].reverse()){req(before.slice(e.char_offset,e.char_offset+e.delete.length)===e.delete,"delete span");req(U.utf8Encode(before.slice(0,e.char_offset),33554432).length===e.byte_offset,"byte offset");f=f.slice(0,e.char_offset)+e.insert+f.slice(e.char_offset+e.delete.length);}
   req(f===after,"forward");let offset=0;const rev=edits.map(e=>{const v={pos:e.char_offset+offset,ins:e.insert,del:e.delete};offset+=e.insert.length-e.delete.length;return v;});let r=after;
   for(const e of rev.reverse()){req(r.slice(e.pos,e.pos+e.ins.length)===e.ins,"insert span");r=r.slice(0,e.pos)+e.del+r.slice(e.pos+e.ins.length);}req(r===before,"reverse");
  }
  req(V.pairs.length===4&&stages===5&&positions===6&&D.size===6,"inverse counts");
 });
 observe("first author result, correction history and source-only qualifications",()=>{
  const R=JSON.parse(B.author_checks.body),H=JSON.parse(B.history.body),Q=JSON.parse(B.namespace_correction.body),D=JSON.parse(B.independent_manual.body),AR=JSON.parse(B.author_review.body);
  req(R.first_invocation===true&&R.result.status==="PASS"&&R.result.total===38&&R.result.failed.length===0,"first38");
  req(Q.public_types_unchanged===true&&Q.comparison_invocations===0&&Q.native_invocations===0,"correction timing");
  req(H.events.some(x=>x.event==="missing_rank_inlet_resolved")&&H.events.some(x=>x.status==="aborted_before_dispatch"),"history");
  req(D.manual_topic_count===18&&D.scalar_assessments.length===9,"manual coverage");
  req(I.preparation_history.some(x=>x.kind==="precomparison_input_role_correction"),"input correction");
  req(I.trust.new_sources_uncompiled===true&&AR.invocations.native===0&&AR.invocations.new_inverse===0&&AR.invocations.rank_propagation===0,"limits");
 });
 return {schema:"p196.436.three-o.independent-comparison.v1",status:O.every(x=>x.pass)?"PASS":"FAIL",total:O.length,passed:O.filter(x=>x.pass).length,failed:O.filter(x=>!x.pass),observations:O,parser:"Exact := by proof separator includes both let bindings and all final tail correlations.",qualification:"Source/data/API correspondence only; no Lean elaboration or kernel verification.",invocations:{independent_source_comparison:1,author_replay:0,ancestor_replay:0,predecessor_inverse:0,rank_propagation:0,scalar_model:0,provider_proof:0,native:0}};
}

