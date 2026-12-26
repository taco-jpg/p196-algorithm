function verifyInterfaces(S, pins, H) {
  const checks=[];
  const add=(id,ok,evidence)=>checks.push({id,pass:!!ok,evidence});
  for(const [k,p] of Object.entries(pins)){
    const h=H(S[k]);
    add("source_identity:"+k,h.bytes===p.bytes&&h.sha256===p.sha256&&h.git_blob===p.git_blob,{expected:p,observed:h});
  }
  const has=(k,s)=>S[k].includes(s);
  const head=(k,n)=>{const re=new RegExp("^(?:theorem|private theorem) "+n+"\\b","m");const m=re.exec(S[k]);if(!m)throw Error(n);const e=S[k].indexOf(":= by",m.index);if(e<0)throw Error(n+" proof delimiter");return S[k].slice(m.index,e).trim();};
  const k2head=head("k2","returning_phase43_two_sources");
  const k3head=head("k3_refinement","returning_phase43_three_refinement");
  add("k2_retains_returning_cap",k2head.includes("(h : ReturningLeftCap 0 Q)"),k2head);
  add("k3_retains_returning_cap",k3head.includes("(h : ReturningLeftCap 0 Q)"),k3head);
  add("k2_original_guards",["hsix","hp","hk2"].every(s=>k2head.includes(s)),k2head);
  add("k3_original_guards",["hsix","hp","hk3"].every(s=>k3head.includes(s)),k3head);
  add("branch_headers_no_canonical_or_orbit196",!/\bCanonical\b|\borbit\b|\b196\b/.test(k2head+k3head),"Only a source-header fact; no global nonexistence claim.");
  add("cap_two_synthetic_collars",has("leftphase","(Q++[uniformValue t r,uniformValue t r])"),"leftCapStep source");
  add("cap_228_phase_loop",has("leftphase","∀ t, t<228 → leftCapStep t r (Q (t%228)) (Q ((t+1)%228))"),"ReturningLeftCap source");
  add("leftframe_replaces_high_inlet",has("gluing_core","highIn := c"),"leftFrame");
  add("leftframe_replaces_lowhead",has("gluing_core","lowHead0 := [d]")&&has("gluing_core","lowHead1 := [d]"),"leftFrame");
  add("leftframe_replaces_right_target",has("gluing_core","targetRight := List.replicate f.targetRight.length v"),"leftFrame");
  add("seam_contains_left_cap",has("first228","P (t%228) ++ List.replicate (n+4) (U (t%228)) ++ R (t%228)"),"seam");
  add("caps_need_both_sides",has("first228","left : ∀ t, t < 228 →")&&has("first228","right : ∀ t, t < 228 →"),"Caps228");
  add("first228_is_conditional",head("first228","first228_of_caps").includes("(h : Caps228 P R U C D)"),head("first228","first228_of_caps"));
  add("seed_result_is_not196",head("first228","lychrel_of_caps").includes("N76CycleLift.seed")&&!/\borbit 196\b/.test(head("first228","lychrel_of_caps")),head("first228","lychrel_of_caps"));
  add("junction_surrounds_seam",has("assembly_core","def junction (p : Pieces) (Q : List Nat) := p.left ++ Q ++ p.right"),"junction");
  add("leftword_fixed_and_repeated_prefix",has("assembly_core","def leftWord (p : Pieces) (a : Nat) := p.B ++ rp p.U a ++ p.left"),"leftWord");
  add("word_folded_exact",has("assembly_core","word p Q a k = PaperMod11.folded (leftWord p a ++ Q ++ rightWord p k) p.C"),"word_folded");
  add("folded_is_symmetric_list",has("folded_word","def folded (H C : List Nat) : List Nat := H ++ C ++ H.reverse"),"PaperMod11.folded is not a Canonical predicate.");
  function literal(name,next){
    const start=S.assembly_data.indexOf("def "+name+" : List (List Nat) := ");
    if(start<0)throw Error(name);
    const a=S.assembly_data.indexOf(":=",start)+2,b=S.assembly_data.indexOf("\ndef "+next,a);
    return JSON.parse(S.assembly_data.slice(a,b).trim());
  }
  const heads=literal("rootHeads","outerBands"),bands=literal("outerBands","innerBands");
  const t=42, h=heads[t%8], u=bands[t%8], displacement=Math.floor(t*10/76), left=u.slice(0,displacement%20);
  const projection={phase:t,root_head:h[0],root_length:h.length,band_length:u.length,displacement,left_prefix:left,left_length:left.length,offset_formula:"44 + 20*a",minimum_at_a_2:84};
  add("rp_recursive_definition",has("lattice_band","| q + 1 => W ++ rp W q"),"LatticeBand.rp");
  add("rp_length_public_api",has("lattice_band","theorem length_rp (W : List Nat) : ∀ q, (rp W q).length = W.length * q"),"Existing length_rp, reused without proof execution.");
  add("phase42_root_length",h.length===39,projection);
  add("phase42_band_length",u.length===20,projection);
  add("phase42_left_length",left.length===5,projection);
  add("phase42_raw_outer17",h[0]===17,projection);
  add("phase42_interior_offset",h.length+left.length===44&&h.length+2*u.length+left.length===84,projection);
  add("k2_literal_q42",has("k2","Q 41=10::4::C ∧ Q 42=1::10::N ∧ Q 43=6::2::L"),"TwoActualTrace");
  add("k3_literal_q42",has("k3_refinement","Q 41=10::5::C ∧ Q 42=1::11::N ∧ Q 43=6::3::L"),"ThreeActualTrace");
  add("k2_n_actual_aligned",has("k2","N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1"),"TwoActualTrace");
  add("k3_n_actual_aligned",has("k3_refinement","N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1"),"ThreeActualTrace");
  add("k3_39_to40_low0_high1",has("k3_refinement","(11::5::A) 0 1 := by"),"Actual hDword");
  add("k3_41_to42_low1_high1",has("k3_refinement","(10::5::C) 1 1 := by"),"Actual hFword");
  add("aligned_same_coordinate_definition",has("neutral","List.zipWith (·+·) (digits A l) (digits A.reverse h).reverse"),"aligned");
  add("aligned_cons_actual_reverse_outlet",has("neutral","((a+l)%10 + (a+exitCarry A.reverse h)%10) ::"),"aligned_cons");
  add("k3_actual_ports",has("k3_refinement","exitCarry A.reverse 1=1")&&has("k3_refinement","exitCarry C.reverse 1=0"),"ThreeActualTrace");
  add("k2_actual_ports",has("k2","exitCarry A.reverse 1=0")&&has("k2","exitCarry C.reverse 1=1"),"TwoActualTrace");
  add("global_requires_same_canonical196",head("global_source","actual196_outer_one_tail").includes("(hc : Canonical (orbit 196 t) d W)"),head("global_source","actual196_outer_one_tail"));
  add("global_derives_second_at_most10",head("global_source","actual196_outer_one_tail").includes("columnSum d W 1 ≤ 10"),"Current expanded public type");
  add("global_no_caller_width_hypothesis",!head("global_source","actual196_outer_one_tail").includes("(hW"),"Width is derived internally.");
  add("global_one_ten_bound_is_outer",head("outer_source","actual196_one_ten_third_at_least_eight").includes("(hzero : columnSum d W 0 = 1)")&&head("outer_source","actual196_one_ten_third_at_least_eight").includes("(hone : columnSum d W 1 = 10)"),head("outer_source","actual196_one_ten_third_at_least_eight"));
  return {schema:"p196-ffba-outer-one-interface-static-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,projection,enumerations:0,native_calls:0,original_payload_reads:0};
}
