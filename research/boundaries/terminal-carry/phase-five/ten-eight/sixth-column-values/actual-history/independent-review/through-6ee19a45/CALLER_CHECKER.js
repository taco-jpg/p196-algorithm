function checkSixthValuesCallers(a,parent) {
 const checks=[],ck=(name,ok)=>checks.push({name,ok:!!ok}),norm=s=>s.replace(/\s+/g,"");
 const ds=a.own_declarations.filter(d=>d.module.endsWith("Actual")),D=new Map(ds.map(d=>[d.name,d]));
 const text=n=>D.get(n).full_declaration,has=(n,s)=>norm(text(n)).includes(norm(s));
 const witnesses=a.original_caller.ordered_witnesses,joined=witnesses.join(" "),comma=witnesses.join(",");
 const bits=Array.from({length:16},(_,i)=>"L"+(i+5)),bitString=bits.join(" ");
 const oldBits="A B C D E F G J K L M N O P R S a b c d e f";
 const tp=text("TransportProfile"),transport=text("profile_transport");
 const model={5:"row5 w x y.val"};
 for(let t=6;t<=9;t++)model[t]="row"+t+" w x y.val "+bits.slice(0,t-5).map(b=>b+".val").join(" ");
 for(let t=10;t<=13;t++)model[t]="row"+t+" ("+model[9]+") "+bits.slice(4,t-5).map(b=>b+".val").join(" ");
 for(let t=14;t<=17;t++)model[t]="row"+t+" ("+model[13]+") "+bits.slice(8,t-5).map(b=>b+".val").join(" ");
 for(let t=18;t<=21;t++)model[t]="row"+t+" ("+model[17]+") "+bits.slice(12,t-5).map(b=>b+".val").join(" ");
 ck("transport.width_internal_field",has("TransportProfile","width_six : 6≤width"));
 ck("transport.actual_y_field",has("TransportProfile","yvalue : y.val=(Q rows base 5).getD 5 0"));
 ck("transport.actual_source",has("TransportProfile","source : (Q rows base 5).take 6=row5 w x y.val"));
 ck("forward.required_same_cut",has("forward_model","c.val=H rows base s k"));
 ck("forward.accepted_call",has("forward_model","ActualPrefixForward.caps_forward_prefix width rows hc base hb s hs k hk hw n bound"));
 ck("forward.full_model_length",has("forward_model","have image_length : (step s model c.val).length=n"));
 ck("forward.exact_uncropped_model",has("forward_model","exact ⟨c,cut,image,direct.trans crop⟩"));
 ck("crop.min_bound",has("crop_model","List.take_take,Nat.min_eq_left hn"));
 ck("transport.y_from_source",has("profile_transport","take_value _ _ 6 5 (by decide) source6"));
 ck("transport.same_y_orientation",has("profile_transport","yvalue := yvalue.symm"));
 for(const r of a.physical_columns.new_sixth){
  const {phase:t,cut:b,source_depth:k,target_depth:n,target_phase:u}=r,q="column."+t;
  ck(q+".phase_and_bit",t>=5&&t<=20&&u===t+1&&b==="L"+t);
  ck(q+".expected_depths",k===(t<=8?6:t<=12?5:t<=16?4:3)&&n===(u<=8?6:u<=12?5:u<=16?4:u<=20?3:2));
  ck(q+".actual_cut",has("TransportProfile",`cut${t} : ${b}.val=H rows base ${t} ${k}`));
  ck(q+".actual_forward",has("TransportProfile",`forward${t} : (Q rows base ${u}).take ${n}=(step ${t} ((Q rows base ${t}).take ${k}) ${b}.val).take ${n}`));
  ck(q+".model_field",has("TransportProfile",`q${u} : (Q rows base ${u}).take ${n}=${model[u]}`));
  ck(q+".physical_call",has("profile_transport",`obtain ⟨${b},cut${t},out${t},q${u}⟩ := forward_model width rows hc base hb ${t} ${k} ${n} (by decide) (by decide) hw${k} (by decide)`));
  ck(q+".same_row_change",has("profile_transport",`change (Q rows base ${u}).take ${n}=${model[u]} at q${u}`));
  ck(q+".same_prefix_input",has("profile_transport",`(${model[t]}) ${t===5?"source6":"q"+t} len${t}`));
  ck(q+".length_supplier",has("profile_transport",`step_length ${t} (${model[t]}) ${b}.val`));
  ck(q+".retain_cut",has("profile_transport",`cut${t} := cut${t}`));
  ck(q+".retain_forward",has("profile_transport",`forward${t} := out${t}`));
  ck(q+".retain_model",has("profile_transport",`q${u} := q${u}`));
 }
 ck("transport.each_call_once",(transport.match(/:= forward_model/g)||[]).length===16);
 const crops=[[6,6,4],[7,6,4],[8,6,4],[9,5,3],[10,5,3],[11,5,3],[12,5,3],[13,4,2],[14,4,2],[15,4,2],[16,4,2],[17,3,1],[18,3,1],[19,3,3],[20,3,3],[21,2,2]];
 for(const [t,k,n]of crops)ck("gates.same_crop."+t,has("profile_gates",`crop_model _ _ ${k} ${n} (by decide) tr.q${t}`));
 ck("gates.future_same_values",has("profile_gates","rcases values with ⟨cut5,cut7,selected,future⟩"));
 ck("gates.future_full_tuple",has("profile_gates","rcases future with ⟨cut11,cut13,cut15,q11,q12,q13,q14,q15,q16,q17⟩"));
 ck("gates.bound11_exact_entry",has("profile_gates","Terminal11SixFourth.caps_phase11_six_fourth_bound width rows hc base hb q11"));
 ck("gates.bound11_same_coordinate",has("profile_gates","have value11 := take_value _ _ 5 3 (by decide) tr.q11"));
 ck("gates.bound11_rewrite",has("profile_gates","rw [←value11] exact upper11"));
 ck("gates.phase19_20_actual_common",has("profile_gates","Terminal17Backward.caps_phase19_common_future width rows hc base hb"));
 ck("gates.phase21_actual_rigid",has("profile_gates","(Terminal21RigidFuture.caps_phase21_to24_rigid width rows hc base hb).1"));
 ck("gates.same_branch_w",has("profile_gates","have weq : w=6 := currentw.symm.trans oldw")&&has("profile_gates","have weq : w=7 := currentw.symm.trans oldw"));
 for(const n of ["six_one_sixth_values","six_six_sixth_values","seven_one_sixth_values","seven_five_sixth_values"]){
  ck("values.same16cuts."+n,has("profile_values",n+" y "+bitString+" g5 g9 g13 g17"));
 }
 const lists=[
 [6,1,[0,3,4,5,7,9,10,12,13,14,15,17,18],"six_one_sixth_values"],
 [6,6,[0,2,3,4,5,7,8,9],"six_six_sixth_values"],
 [7,1,[0,1,2,3,5,6,7,8,9,10,12,14,16],"seven_one_sixth_values"],
 [7,5,[1,3,5,8,9,10,11,12,13,14,15,16,17,18],"seven_five_sixth_values"]
 ];
 for(const[w,x,ys,n]of lists){ck("values.literal_cover."+w+"."+x,has("SixthValues",`w=${w} ∧ x=${x} ∧ y∈[${ys.join(",")}]`));const pure=a.own_declarations.find(d=>d.name===n);ck("values.closed_pure_cover."+n,norm(pure.full_type).includes(norm(`y.val ∈ [${ys.join(",")}]`)));}
 ck("columns.width_from_same_parent",has("profile_columns","have hw6 : 6≤width := Nat.le_trans (by decide) old.width_seven"));
 ck("columns.source7_to6",has("profile_columns","have source6 := crop_model _ _ 7 6 (by decide) old.deep.source"));
 ck("columns.old_priors",has("profile_columns","tr old.prior_values")&&has("profile_columns","old.selected gates.1 gates.2.1 gates.2.2.1 gates.2.2.2"));
 ck("columns.prior_literal",has("profile_columns","{ prior := old, columns := tr, gates := gates, common_future := common"));
 ck("columns.common_retained",has("SixthProfile","common_future : Terminal17Backward.CommonFuture rows base"));
 ck("columns.cut19_from_same_actual",has("profile_columns","have high19 : H rows base 19 3=1 := common.1")&&has("profile_columns","cut19_one := tr.cut19.trans high19"));
 ck("columns.cut20_from_same_actual",has("profile_columns","have high20 : H rows base 20 3=0 := common.2.1")&&has("profile_columns","cut20_zero := tr.cut20.trans high20"));
 ck("columns.retains_old22",has("SixthProfile","prior : Terminal5TenEightFourPairs.FourPairsProfile width rows base w x y z "+oldBits));
 ck("columns.selected_actual_coordinate",has("caps_phase5_ten_eight_sixth_values","rw [←old.wvalue,←old.xvalue,←old.deep.yvalue]"));
 const oldProfile=parent.own_declarations.find(d=>d.name==="OriginalProfile");
 ck("original.same105_header",D.get("OriginalProfile").full_type===oldProfile.full_type);
 ck("original.prior105_order",has("OriginalProfile","prior : Terminal5TenEightFourPairs.OriginalProfile width rows base "+joined));
 ck("original.argument105_order",has("profile_original","(old : Terminal5TenEightFourPairs.OriginalProfile width rows base "+joined+")"));
 ck("original.result105_order",has("profile_original","OriginalProfile width rows base "+joined+" := by"));
 const original=text("profile_original");
 ck("original.same_old_columns",has("profile_original","old.four_pair_columns six seven eight height75 nine"));
 ck("original.wrapped_base_call",has("profile_original","profile_columns width rows hc (nextBase base) (nextBase_allowed base hb)"));
 ck("original.retains_old",has("profile_original","refine { prior := old, sixth_columns := columns, sixth_values := ?_ }"));
 ck("original.same_coordinate_values",has("profile_original","rw [←current.prior.wvalue,←current.prior.xvalue,←current.prior.deep.yvalue]"));
 const pub="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_sixth_values_profile";
 ck("public.unpack105",has(pub,"obtain ⟨"+comma+",old⟩"));
 ck("public.adapter105",has(pub,"profile_original width rows hc base hb "+joined+" old"));
 ck("public.return105",has(pub,"exact ⟨"+comma+",profile⟩"));
 ck("public.same_parent_caller",has(pub,"Terminal5TenEightFourPairs.caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_four_pairs_profile width rows hc base hb hfive hseventeen hfifth hone htwo"));
 const parentPub=parent.own_declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_four_pairs_profile");
 const entrance=d=>d.full_type.slice(d.full_type.indexOf("(width"),d.full_type.indexOf(":\n    ∃")).trim();
 ck("public.unchanged_entrance",entrance(D.get(pub))===entrance(parentPub));
 const endpoint="caps_phase57_five_seventeen_four69two_seventh69_six_seven_eight_high_sixth_values";
 ck("endpoint.unpack_same105",has(endpoint,"obtain ⟨"+comma+",profile⟩"));
 ck("endpoint.same_early_prior18",has(endpoint,"profile"+".prior".repeat(18)+".fifth"));
 ck("endpoint.same_columns_prior4",has(endpoint,"profile"+".prior".repeat(4)+".selected six seven eight height75 nine"));
 ck("endpoint.same_fifth_exclusion",has(endpoint,"profile"+".prior".repeat(3)+".fifth_four_excluded six seven eight height75 nine"));
 ck("endpoint.same_seventwo_exclusion",has(endpoint,"profile"+".prior".repeat(2)+".seven_two_excluded six seven eight height75 nine"));
 ck("endpoint.same_fourpairs",has(endpoint,"profile.prior.four_pairs six seven eight height75 nine"));
 ck("endpoint.new_values",has(endpoint,"profile.sixth_values six seven eight height75 nine"));
 ck("endpoint.same_nextbase_early",has(endpoint,"Terminal0SixOneFifth.ActualProfile width rows (nextBase base) p2 z0 y1 J0 J1 J2 J3 J4 A0 A1"));
 ck("endpoint.same_early_coordinate_join",has(endpoint,"early.zvalue.symm.trans selected.1")&&has(endpoint,"early.pvalue.symm.trans selected.2.1"));
 return {schema:"P196_SIXTH_VALUES_ACTUAL_INDEPENDENT_CALLER_CHECKS_V1",scope:"Literal source/caller/cut/crop and witness-order checks only; manual source review supplies semantic coverage. No arithmetic enumeration, Lean or classifier execution.",count:checks.length,checks,failed:checks.filter(c=>!c.ok)};
}
