function buildZ9Transport(){
 const header=`import P196.W20ScalarT240.Terminal21TwelfthNineShortTo36Support
import P196.W20ScalarT240.Terminal21TwelfthNineLongTo53Support
import P196.W20ScalarT240.Terminal20TwelfthSixBoundary
import P196.W20ScalarT240.Terminal20LowTwelveSources
import P196.W20ScalarT240.ActualPrefixForward

namespace W20ScalarT240.Terminal20TwelveTwelfthNineTransport
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership ActualPrefixForward CyclicPrefixPhysical
open Terminal20ThreeFiveFourteenLowCoreSupport Terminal20TwelveTwelfthNineSupport
open Terminal21TwelfthNineShortLevels Terminal21TwelfthNineShortTo36Support
open Terminal21TwelfthNineLongLevels Terminal21TwelfthNineLongTo53Support
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

private theorem base_phase_lt240 (b s : Nat)
    (hb : b=0 ∨ b=80 ∨ b=160) (hs : s≤53) : b+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

`;
 function one(short){
  const initial=short?12:13,end=short?36:53,p=short?"s":"l",guard=short?"shortGuard":"longGuard",label=short?"short":"long",name=short?"caps_phase21_nine_bad_twelfth_impossible":"caps_phase21_nine_long_impossible",depth=s=>initial-Math.floor((s-21)/4);
  let t=`theorem ${name}
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw${initial} : ${initial}≤width)
`;
  if(short)t+=`    (w : Fin 19)
    (h21 : (rows.getD (b+21) []).take 12=core21 ++ [w.val])
    (hbad : w.val∉goodShort)
`;else t+=`    (h21 : (rows.getD (b+21) []).take 13∈longSeeds)
`;
  t+=`    (h22 : (rows.getD (b+22) []).getD 10 0=9)
    (h27 : (rows.getD (b+27) []).getD 6 0≠10)
    (h36 : (rows.getD (b+36) []).getD 4 0=15)
    (h3615 : (rows.getD (b+36) []).getD 5 0=15)
    (h360 : (rows.getD (b+36) []).getD 6 0=0)
`;
  if(!short)t+=`    (h37 : (rows.getD (b+37) []).take 6=[12,11,4,7,12,6])
    (h45 : (rows.getD (b+45) []).take 4=[4,5,12,14])
`;
  t+=`    : False := by
  let Q (s : Nat) := rows.getD (b+s) []
`;
  t+=short?"  change (Q 21).take 12=core21 ++ [w.val] at h21\n":"  change (Q 21).take 13∈longSeeds at h21\n";
  t+=`  change (Q 22).getD 10 0=9 at h22
  change (Q 27).getD 6 0≠10 at h27
  change (Q 36).getD 4 0=15 at h36
  change (Q 36).getD 5 0=15 at h3615
  change (Q 36).getD 6 0=0 at h360
`;
  if(!short)t+=`  change (Q 37).take 6=[12,11,4,7,12,6] at h37
  change (Q 45).take 4=[4,5,12,14] at h45
`;
  for(let k=initial-1;k>=depth(end);k--)t+=`  have hw${k} : ${k}≤width := Nat.le_trans (by decide : ${k}≤${initial}) hw${initial}\n`;
  if(!short)t+=`  have necessary53 := Terminal20TwelfthSixBoundary.caps_fifth_necessary
    width rows hc b hb hw5
  change cyclicPrefixChainB 12 53 ((Q 53).take 5)=true at necessary53
`;
  t+=`  have hlen (s : Nat) (hs : s≤53) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (base_phase_lt240 b s hb hs)).source_length
  have crop (s k j : Nat) (hs : s≤53) (hk : k≤width) (hj : j<k) :
      ((Q s).take k).getD j 0=(Q s).getD j 0 := by
    exact (retainedLowTenth% getD_take_before) (Q s) k j
      (by rw [hlen s hs]; exact hk) hj
  have actualHead (s k : Nat) (hs : s≤53) (hk0 : 0<k) (hk : k≤width)
      (ports : headDomain (b+s)=headDomain s) :
      headDigit ((Q s).take k)∈headDomain s := by
    unfold headDigit
    rw [crop s k 0 hs hk hk0]
    have original := caps_head_domain width rows hc (b+s) (base_phase_lt240 b s hb hs)
    change (Q s).getD 0 0∈headDomain (b+s) at original
    rw [ports] at original
    exact original
`;
  for(let s=22;s<=end;s++){
   const k=depth(s),q=`((Q ${s}).take ${k})`;t+=`  have head${s} : headDigit ${q}∈headDomain ${s} :=
    actualHead ${s} ${k} (by decide) (by decide) hw${k}
      (by rcases hb with rfl | rfl | rfl <;> decide)
  have guard${s} : ${guard} ${s} ${q}=true := by
`;
   const es=[`decide (headDigit ${q}∈headDomain ${s})`],ps=[`head${s}`];
   if(s===22){t+=`    have eleventh : ${q}.getD 10 0=9 := by
      rw [crop 22 ${k} 10 (by decide) hw${k} (by decide)]
      exact h22
`;es.push(`decide (${q}.getD 10 0=9)`);ps.push("eleventh");}else es.push("true");
   if(s===27){t+=`    have seventh : ${q}.getD 6 0≠10 := by
      rw [crop 27 ${k} 6 (by decide) hw${k} (by decide)]
      exact h27
`;es.push(`decide (${q}.getD 6 0≠10)`);ps.push("seventh");}else es.push("true");
   if(s===36){for(const[n,j,h]of[["fifth",4,"h36"],["sixth",5,"h3615"],["seventh",6,"h360"]])t+=`    have ${n} : ${q}.getD ${j} 0=${j===6?0:15} := by
      rw [crop 36 ${k} ${j} (by decide) hw${k} (by decide)]
      exact ${h}
`;es.push(`((decide (${q}.getD 4 0=15) && decide (${q}.getD 5 0=15)) && decide (${q}.getD 6 0=0))`);ps.push("(And.intro (And.intro fifth sixth) seventh)");}else es.push("true");
   if(!short){for(const[at,n,row]of[[37,6,"[12,11,4,7,12,6]"],[45,4,"[4,5,12,14]"]]){if(s===at){t+=`    have fixedPrefix : ${q}.take ${n}=${row} := by
      rw [List.take_take]
      exact h${s}
`;es.push(`decide (${q}.take ${n}=${row})`);ps.push("fixedPrefix");}else es.push("true");}
    if(s===53){t+=`    have physical : cyclicPrefixChainB 12 53 (${q}.take 5)=true := by
      rw [List.take_take]
      exact necessary53
`;es.push(`cyclicPrefixChainB 12 53 (${q}.take 5)`);ps.push("physical");}else es.push("true");
   }
   const expression=es.slice(1).reduce((a,b)=>`(${a} && ${b})`,es[0]),proof=ps.slice(1).reduce((a,b)=>`(And.intro ${a} ${b})`,ps[0]);t+=`    change (${expression})=true
    simpa only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] using ${proof}
`;
  }
  if(short)t+=`  have reach21 : (Q 21).take 12∈sAt21 := by
    rw [h21]
    exact contains_mem _ _ (seedShort w hbad)
`;else t+=`  have reach21 : (Q 21).take 13∈lAt21 :=
    contains_mem _ _ (List.all_eq_true.mp seedLong _ h21)
`;
  for(let s=21;s<end;s++){const k=depth(s),n=depth(s+1);t+=`  have reach${s+1} : (Q ${s+1}).take ${n}∈${p}At${s+1} := by
    exact caps_tree_forward_mem width rows hc b hb ${s} (by decide)
      ${k} (by decide) hw${k} ${p}At${s} ${p}Tree${s+1} (${guard} ${s+1})
      reach${s} guard${s+1} ${label}Step${s}
`;}
  t+=`  simpa only [${p}At${end}, ${p}Tree${end}, members, List.not_mem_nil] using reach${end}

`;return t;
 }
 return header+one(true)+one(false)+`#print axioms caps_phase21_nine_bad_twelfth_impossible
#print axioms caps_phase21_nine_long_impossible
end W20ScalarT240.Terminal20TwelveTwelfthNineTransport
`;
}
