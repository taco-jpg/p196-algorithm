function reviewMixedActual(transport,wrapper,oldWrapper,ds,finite,guards){
 const checks=[],steps=[];const ck=(n,p,a=null)=>{checks.push([n,!!p,a]);if(!p)throw Error(n+" "+JSON.stringify(a));},norm=s=>s.replace(/\s+/g," ").trim();
 ck("only_scope_token",wrapper.text===oldWrapper.text.replace("open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest\n","open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership PrefixTreeForest JointChargeSupport\n"));
 ck("all_wrapper_declarations_unchanged",JSON.stringify(ds.wrapper)===JSON.stringify(ds.oldWrapper));
 const one=ds.transport.find(d=>d.name==="caps_one_closed_impossible"),mixed=ds.transport.find(d=>d.name==="caps_mixed_closed_impossible");
 const guard=guards.find(d=>d.name==="caps_persistent_one_column_guards");
 const fi=new Map(finite.map(r=>[r.declaration.name,r]));
 let depth=13;
 for(let s=22;s<=52;s++){
  const next=depth-(s%4===0?1:0),t=s+1;
  const a=`have at${t} : (Q ${t}).take ${next}∈oneAt${t} := by exact caps_forest_forward_mem width rows hc b hb ${s} (by decide) ${depth} (by decide) (by omega) oneAt${s} oneTree${t} (oneGuard ${t}) at${s} guard${t} oneStep${s}`;
  const b=`have at${t} : (Q ${t}).take ${next}∈oneAt${t} ∨ (Q ${t}).take ${next+1}∈twoAt${t} := by exact caps_mixed_forward_mem width rows hc b hb ${s} (by decide) ${depth+1} (by decide) (by omega) oneAt${s} twoAt${s} oneTree${t} twoTree${t} (oneGuard ${t}) at${s} guard${t} oneStep${s} twoStep${s}`;
  ck("whole_one_transport",norm(one.body).includes(norm(a)),s);ck("whole_mixed_transport",norm(mixed.body).includes(norm(b)),s);
  ck("actual_guard_depth",guard.type.includes(`extendedGuard ${t} ((rows.getD (b+${t}) []).take ${next})=true`),t);
  ck("finite_one_type",norm(fi.get("oneStep"+s).declaration.type)===`theorem oneStep${s} : forestStepClaim ${s} oneAt${s} oneTree${t} (oneGuard ${t})`,s);
  ck("finite_two_type",norm(fi.get("twoStep"+s).declaration.type)===`theorem twoStep${s} : projectedTreeStepClaim ${s} twoAt${s} oneTree${t} twoTree${t} (oneGuard ${t})`,s);
  ck("positive_bounded_depth",next>=5&&depth+1<=14&&depth+1>=2&&s<=52,s);steps.push({phase:s,one_source_depth:depth,two_source_depth:depth+1,one_target_depth:next,two_target_depth:next+1,one_finite:fi.get("oneStep"+s),two_finite:fi.get("twoStep"+s)});depth=next;
 }
 ck("31_each_transport",(one.body.match(/exact caps_forest_forward_mem /g)||[]).length===31&&(mixed.body.match(/exact caps_mixed_forward_mem /g)||[]).length===31);
 ck("one_terminal",one.body.includes("simpa only [emptyOne53,List.not_mem_nil] using at53"));ck("mixed_terminal",mixed.body.includes("simpa only [emptyOne53,emptyTwo53,List.not_mem_nil,or_self] using at53"));
 function binders(ty){const out=[];let i=ty.indexOf("(");for(;i<ty.length;i++){if(ty[i]===":")break;if(ty[i]!=="(")continue;const b=i;let n=1;while(++i<ty.length&&n){if(ty[i]==="(")n++;else if(ty[i]===")")n--;}out.push(norm(ty.slice(b,i+1)));}return out;}
 const pub=ds.wrapper.find(d=>d.name==="caps_phase20_low_twelve_two_column_four_excluded"),old=ds.scaffold.find(d=>d.name==="caps_original22_eleven"),pb=binders(pub.type),ob=binders(old.type);
 ck("15_original_binders",pb.length===15&&ob.length===14);ck("14_prior_binders_exact",JSON.stringify(pb.slice(0,14))===JSON.stringify(ob.map(b=>b.replace("(hw11 : 11≤width)","(hw12 : 12≤width)"))));ck("only_h36_added",pb[14]==="(h36 : (rows.getD (b+36) []).getD 4 0=13)");
 ck("no_public_h27",!pub.type.includes("(h27"));ck("derived_phase27",pub.body.includes("Terminal20TwelvePhase27Guard.caps_phase20_low_twelve_phase27_prefix"));
 const p=ds.wrapper.find(d=>d.name==="caps_phase22_four_seed_impossible");for(const t of ["have hw13 := caps_phase22_four_seed_width_thirteen","have hnot13 : width≠13","rcases scalar_extension_cover i j","have hi0 : i=⟨0,by decide⟩","have hb80 : b=80","let eta := highCarry (b+22) (Q 22) 13","have forced : (Q 23).getD 12 0=10","have scalar23 : scalar (b+23)=16","have hw14 : 14≤width","Nat.lt_succ_of_le ext13.1","Nat.lt_succ_of_le ext14.1","exact caps_mixed_closed_impossible"])ck("width_actual_step_"+t,p.body.includes(t));
 ck("four_parameters_literal",ds.wrapper.find(d=>d.name==="badParameters").body==="[(6,0,0,11),(6,0,9,1),(10,0,9,13),(10,0,9,17)]");
 ck("four_seed_cases",(pub.body.match(/apply finish ⟨[0-3],by decide⟩/g)||[]).length===4);
 ck("proper_scope",wrapper.text.includes("PrefixTreeForest JointChargeSupport\n"));ck("native_none",!/\b(sorry|admit|native_decide|by_contra)\b/.test(transport.text+wrapper.text));
 return{schema:"p196-mixed-four-actual-independent-comparison-v1",status:"PASS_SOURCE_MATH_API_NATIVE_PENDING",checks,steps,original_binders:pb,whole_declarations:[...ds.transport,...ds.wrapper],counts:{checks:checks.length,transports:62,declarations:ds.transport.length+ds.wrapper.length},qualification:"Finite table truth remains the parent's independent finite review plus future Lean qualification. This peer verifies complete actual source, widths, SAME-row carries, exact called APIs and original premises."};
}