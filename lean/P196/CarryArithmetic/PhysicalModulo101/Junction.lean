import P196.CarryArithmetic.PhysicalModulo101.MomentWords

/-! Complete ordered forward/reverse residue sets for arbitrary bounded
junction words. The listed residues have actual coefficient-word witnesses. -/

namespace PaperPhysical101

open PaperBulkLinearCharges

def momentResidues (j : Nat) : List (Int×Int) :=
  (scalarResidues ((j+1)/2)).flatMap (fun e=>(scalarResidues (j/2)).map (fun o=>(e,o)))

def project (j : Nat) (v : Int×Int) : Int×Int :=
  ((v.1+10*v.2)%101,(10^(j-1)*(v.1-10*v.2))%101)

def junctionResidues (j : Nat) : List (Int×Int) := (momentResidues j).map (project j)

theorem scalar_mem_bounds (n : Nat) (z : Int) (hz : z∈scalarResidues n) : 0≤z ∧ z<101 := by
  obtain ⟨i,_,he⟩:=List.mem_map.mp hz
  rw [←he]
  exact ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩

theorem mem_momentResidues (j : Nat) (e o : Int) :
    (e,o)∈momentResidues j ↔ e∈scalarResidues ((j+1)/2) ∧ o∈scalarResidues (j/2) := by
  simp only [momentResidues,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,he,ho⟩
    subst a
    subst b
    exact ⟨ha,hb⟩
  · intro h
    exact ⟨e,h.1,o,h.2,rfl,rfl⟩

theorem momentResidues_nodup (j : Nat) : (momentResidues j).Nodup := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro e he
    apply List.pairwise_map.mpr
    exact (scalarResidues_nodup (j/2)).imp (fun {a b} h heq=>h (congrArg Prod.snd heq))
  · apply (scalarResidues_nodup ((j+1)/2)).imp
    intro e f hef x hx y hy heq
    obtain ⟨o,_,rfl⟩:=List.mem_map.mp hx
    obtain ⟨p,_,rfl⟩:=List.mem_map.mp hy
    exact hef (congrArg Prod.fst heq)

private theorem cross_length {α β : Type} (u : List α) (v : List β) :
    (u.flatMap (fun a=>v.map (fun b=>(a,b)))).length=u.length*v.length := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.flatMap_cons,List.length_append,List.length_map,ih,
      List.length_cons,Nat.add_mul,Nat.one_mul]; omega

theorem momentResidues_length (j : Nat) :
    (momentResidues j).length=min 101 (18*((j+1)/2)+1)*min 101 (18*(j/2)+1) := by
  rw [momentResidues,cross_length,scalarResidues_length,scalarResidues_length]

theorem cancel_unit (a ai x y : Int) (hu : Eq101 (ai*a) 1)
    (h : Eq101 (a*x) (a*y)) : Eq101 x y := by
  have hx:=hu.mul_right x
  have hy:=hu.mul_right y
  simp only [Int.one_mul,Int.mul_assoc] at hx hy
  exact hx.symm.trans ((h.mul_left ai).trans hy)

theorem project_injective (j : Nat) (e o f p : Int)
    (he : 0≤e ∧ e<101) (ho : 0≤o ∧ o<101)
    (hf : 0≤f ∧ f<101) (hp : 0≤p ∧ p<101)
    (h : project j (e,o)=project j (f,p)) : e=f ∧ o=p := by
  have h1:=congrArg Prod.fst h
  have h2:=congrArg Prod.snd h
  have hs : Eq101 (e+10*o) (f+10*p) := (cong_iff_emod _ _ _).mpr h1
  have ht : Eq101 (10^(j-1)*(e-10*o)) (10^(j-1)*(f-10*p)) := (cong_iff_emod _ _ _).mpr h2
  have hu : Eq101 ((-10)^(j-1)*10^(j-1)) 1 := by
    simpa only [Int.mul_comm] using inverse_powers (j-1)
  have hd:=cancel_unit (10^(j-1)) ((-10)^(j-1)) _ _ hu ht
  have hsum : Eq101 (2*e) (2*f) := by
    have hh:=hs.add hd
    have hx : e+10*o+(e-10*o)=2*e := by omega
    have hy : f+10*p+(f-10*p)=2*f := by omega
    rwa [hx,hy] at hh
  have hdiff : Eq101 (20*o) (20*p) := by
    have hh:=hs.sub hd
    have hx : (e+10*o)-(e-10*o)=20*o := by omega
    have hy : (f+10*p)-(f-10*p)=20*p := by omega
    rwa [hx,hy] at hh
  exact ⟨(cancel_unit 2 51 e f (by decide) hsum).eq_of_bounds he hf,
    (cancel_unit 20 96 o p (by decide) hdiff).eq_of_bounds ho hp⟩

theorem project_mod (j : Nat) (e o : Int) :
    project j (e%101,o%101)=project j (e,o) := by
  apply Prod.ext
  · exact (cong_iff_emod _ _ _).mp ((cong_mod 101 e).add ((cong_mod 101 o).mul_left 10))
  · exact (cong_iff_emod _ _ _).mp
      (((cong_mod 101 e).sub ((cong_mod 101 o).mul_left 10)).mul_left (10^(j-1)))

theorem word_projection (w : List Nat) :
    project w.length (moment w)=(value 10 w%101,value 10 w.reverse%101) := by
  apply Prod.ext
  · exact ((cong_iff_emod _ _ _).mp (value_ten_moment w)).symm
  · by_cases hw : w=[]
    · subst w
      rfl
    · have hh:=(value_reverse w hw).trans ((value_negten_moment w).mul_left (10^(w.length-1)))
      exact ((cong_iff_emod _ _ _).mp hh).symm

theorem junctionResidues_nodup (j : Nat) : (junctionResidues j).Nodup := by
  unfold junctionResidues
  apply List.pairwise_map.mpr
  apply (momentResidues_nodup j).imp_of_mem
  intro v w hv hw hne heq
  have hv':=(mem_momentResidues j v.1 v.2).mp hv
  have hw':=(mem_momentResidues j w.1 w.2).mp hw
  have hh:=project_injective j v.1 v.2 w.1 w.2
    (scalar_mem_bounds _ _ hv'.1) (scalar_mem_bounds _ _ hv'.2)
    (scalar_mem_bounds _ _ hw'.1) (scalar_mem_bounds _ _ hw'.2) heq
  exact hne (Prod.ext hh.1 hh.2)

theorem junctionResidues_length (j : Nat) :
    (junctionResidues j).length=min 101 (18*((j+1)/2)+1)*min 101 (18*(j/2)+1) := by
  rw [junctionResidues,List.length_map,momentResidues_length]

theorem mem_junctionResidues (j : Nat) (x y : Int) :
    (x,y)∈junctionResidues j ↔ ∃ w,w.length=j ∧ Coefficients w ∧
      value 10 w%101=x ∧ value 10 w.reverse%101=y := by
  constructor
  · intro h
    obtain ⟨⟨e,o⟩,hv,hp⟩:=List.mem_map.mp h
    obtain ⟨w,hlen,hc,he,ho⟩:=(moment_residue_rectangle j e o).mpr ((mem_momentResidues j e o).mp hv)
    have hh:=word_projection w
    rw [←project_mod,he,ho,hlen,hp] at hh
    exact ⟨w,hlen,hc,(congrArg Prod.fst hh).symm,(congrArg Prod.snd hh).symm⟩
  · rintro ⟨w,hlen,hc,hx,hy⟩
    apply List.mem_map.mpr
    refine ⟨((moment w).1%101,(moment w).2%101),?_,?_⟩
    · exact (mem_momentResidues j _ _).mpr
        ((moment_residue_rectangle j _ _).mp ⟨w,hlen,hc,rfl,rfl⟩)
    · rw [project_mod,←hlen,word_projection,hx,hy]

theorem junctionResidues_exact (j : Nat) :
    (junctionResidues j).Nodup ∧
    (junctionResidues j).length=min 101 (18*((j+1)/2)+1)*min 101 (18*(j/2)+1) ∧
    ∀ x y,(x,y)∈junctionResidues j ↔ ∃ w,w.length=j ∧ Coefficients w ∧
      value 10 w%101=x ∧ value 10 w.reverse%101=y :=
  ⟨junctionResidues_nodup j,junctionResidues_length j,mem_junctionResidues j⟩

theorem project_surjective (j : Nat) (x y : Int)
    (hx : 0≤x ∧ x<101) (hy : 0≤y ∧ y<101) :
    ∃ e o,(0≤e ∧ e<101) ∧ (0≤o ∧ o<101) ∧ project j (e,o)=(x,y) := by
  let a : Int := (-10)^(j-1)*y
  let e : Int := 51*(x+a)
  let o : Int := 96*(x-a)
  refine ⟨e%101,o%101,⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩,
    ⟨Int.emod_nonneg _ (by decide),Int.emod_lt_of_pos _ (by decide)⟩,?_⟩
  rw [project_mod]
  apply Prod.ext
  · have h : Eq101 (e+10*o) x := by
      unfold Eq101 Cong
      refine ⟨10*x-9*a,?_⟩
      dsimp only [e,o]
      omega
    exact ((cong_iff_emod _ _ _).mp h).trans (Int.emod_eq_of_lt hx.1 hx.2)
  · have h : Eq101 (e-10*o) a := by
      unfold Eq101 Cong
      refine ⟨-9*x+10*a,?_⟩
      dsimp only [e,o]
      omega
    have hu := (inverse_powers (j-1)).mul_right y
    simp only [Int.one_mul,Int.mul_assoc] at hu
    have hh := (h.mul_left (10^(j-1))).trans hu
    exact ((cong_iff_emod _ _ _).mp hh).trans (Int.emod_eq_of_lt hy.1 hy.2)

theorem all_junction_residues (j : Nat) (hj : 12≤j) (x y : Int)
    (hx : 0≤x ∧ x<101) (hy : 0≤y ∧ y<101) :
    ∃ w,w.length=j ∧ Coefficients w ∧ value 10 w%101=x ∧ value 10 w.reverse%101=y := by
  obtain ⟨e,o,he,ho,hp⟩:=project_surjective j x y hx hy
  have hE := (mem_scalarResidues ((j+1)/2) e).mpr
    (all_scalar_residues ((j+1)/2) (by omega) e he)
  have hO := (mem_scalarResidues (j/2) o).mpr
    (all_scalar_residues (j/2) (by omega) o ho)
  apply (mem_junctionResidues j x y).mp
  exact List.mem_map.mpr ⟨(e,o),(mem_momentResidues j e o).mpr ⟨hE,hO⟩,hp⟩

theorem junction_count_table :
    (List.range 13).map (fun j=>(junctionResidues j).length)=
      [1,19,361,703,1369,2035,3025,4015,5329,6643,8281,9191,10201] := by
  have h : (fun j=>(junctionResidues j).length)=
      (fun j=>min 101 (18*((j+1)/2)+1)*min 101 (18*(j/2)+1)) := by
    funext j
    exact junctionResidues_length j
  rw [h]
  decide

end PaperPhysical101
