import P196.Automata.RootLanguages.AdjacentCounts.Three

/-! Complete temporal peeling and gluing for arbitrary repetition counts. -/
namespace P196.PaperAdjacentCounts

open PaperAdjacentOnes

theorem three_split (k : Nat) (h : Three) (hh : BasedThree (k+1) h) :
    ∃ a b : Bool, ∃ tail : Three, BasedThree k tail ∧ h=joinThree (threeBlock a b) tail := by
  have hn := three_next_boundary (by omega : 0 < k+1) hh
  obtain ⟨h0,e0,h1,e1,h2,e2⟩ := hh
  rw [schedule_succ,rootSchedule_succ] at h0
  obtain ⟨a0,b0,ha0,hb0,he0⟩ := realizes_split G (schedule k) rootInputs (rootSchedule k) (by decide) h0
  have ea0 : a0.stop=9 := by
    have he : value h.one 5=a0.stop := by rw [he0]; exact split_boundary ha0 hb0
    exact he.symm.trans hn.1
  have eb0 : b0.stop=9 := by simpa only [he0,join] using e0
  rw [schedule_succ,he0] at h1
  obtain ⟨a1,b1,ha1,hb1,he1⟩ := realizes_split G (schedule k) a0.ports b0.ports
    (realizes_lengths ha0).2.2.2 h1
  have ea1 : a1.stop=13 := by
    have he : value h.two 5=a1.stop := by rw [he1]; exact split_boundary ha1 hb1
    exact he.symm.trans hn.2.1
  have eb1 : b1.stop=13 := by simpa only [he1,join] using e1
  rw [schedule_succ,he1] at h2
  obtain ⟨a2,b2,ha2,hb2,he2⟩ := realizes_split G (schedule k) a1.ports b1.ports
    (realizes_lengths ha1).2.2.2 h2
  have ea2 : a2.stop=15 := by
    have he : value h.three 5=a2.stop := by rw [he2]; exact split_boundary ha2 hb2
    exact he.symm.trans hn.2.2
  have eb2 : b2.stop=15 := by simpa only [he2,join] using e2
  let head : Three := ⟨a0,a1,a2⟩
  let tail : Three := ⟨b0,b1,b2⟩
  have hh : BasedThree 1 head := ⟨ha0,ea0,ha1,ea1,ha2,ea2⟩
  obtain ⟨a,b,he⟩ := threeBlock_complete head hh
  have ht : BasedThree k tail :=
    ⟨by rwa [ea0] at hb0,eb0,by rwa [ea1] at hb1,eb1,by rwa [ea2] at hb2,eb2⟩
  refine ⟨a,b,tail,ht,?_⟩
  have heq : h=joinThree head tail := three_ext he0 he1 he2
  rwa [he] at heq

/-- The singleton case keeps an otherwise unused final bit so that this
encoding is globally injective. Only even lengths represent valid histories. -/
def encodeThree : List Bool → Three
  | [] => emptyThree
  | [a] => ⟨emptyTrace 9,emptyTrace 13,⟨15,15,[],[a],[]⟩⟩
  | a::b::bs => joinThree (threeBlock a b) (encodeThree bs)

def decodeThree : List Bool → List Bool
  | a::b::_::_::_::cs => a::b::decodeThree cs
  | cs => cs

theorem decode_encodeThree : ∀ bs : List Bool, decodeThree (encodeThree bs).three.carries=bs
  | [] => rfl
  | [a] => rfl
  | a::b::bs => by simp [encodeThree,joinThree,join,threeBlock,thirdBlock,decodeThree,decode_encodeThree bs]

theorem encodeThree_injective {a b : List Bool} (he : encodeThree a=encodeThree b) : a=b := by
  have hh := congrArg (fun h => decodeThree h.three.carries) he
  simpa only [decode_encodeThree] using hh

/-- Every actual three-column history is exactly the gluing of one of
the four complete local realizations at each time block, and conversely. -/
theorem three_encoding (k : Nat) (h : Three) :
    BasedThree k h ↔ ∃ bs : List Bool, bs.length=2*k ∧ h=encodeThree bs := by
  induction k generalizing h with
  | zero =>
    constructor
    · rintro ⟨h0,e0,h1,e1,h2,e2⟩
      have he0 : h.one=emptyTrace 9 := h0.2
      rw [he0] at h1
      have he1 : h.two=emptyTrace 13 := h1.2
      rw [he1] at h2
      have he2 : h.three=emptyTrace 15 := h2.2
      exact ⟨[],rfl,three_ext he0 he1 he2⟩
    · rintro ⟨bs,hlen,rfl⟩
      have he : bs=[] := List.length_eq_zero_iff.mp (by omega)
      subst bs
      exact emptyThree_realizes
  | succ k ih =>
    constructor
    · intro hh
      obtain ⟨a,b,tail,ht,he⟩ := three_split k h hh
      obtain ⟨bs,hlen,henc⟩ := (ih tail).mp ht
      exact ⟨a::b::bs,by simp [hlen,Nat.mul_succ],by simpa only [encodeThree,henc] using he⟩
    · rintro ⟨bs,hlen,rfl⟩
      obtain ⟨a,bs,rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < bs.length)
      obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_length_pos
        (by simp only [List.length_cons] at hlen; omega : 0 < bs.length)
      have hlen' : bs.length=2*k := by simp only [List.length_cons] at hlen; omega
      exact threeBlock_join a b ((ih _).mpr ⟨bs,hlen',rfl⟩)

def threeHistories (k : Nat) : List Three := (F1.allWords (2*k)).map encodeThree

theorem mem_threeHistories (k : Nat) (hk : 0 < k) (h : Three) :
    h ∈ threeHistories k ↔ ThreeHistory k h := by
  rw [three_history_iff_based k hk h,three_encoding]
  constructor
  · intro hm
    obtain ⟨bs,hbs,he⟩ := List.mem_map.mp hm
    exact ⟨bs,F1.mem_allWords_length _ _ hbs,he.symm⟩
  · rintro ⟨bs,hlen,he⟩
    exact List.mem_map.mpr ⟨bs,by simpa only [hlen] using F1.mem_allWords bs,he.symm⟩

theorem threeHistories_nodup (k : Nat) : (threeHistories k).Nodup :=
  List.Pairwise.map encodeThree (fun _ _ h he => h (encodeThree_injective he)) (F1.nodup_allWords (2*k))

theorem threeHistories_length (k : Nat) : (threeHistories k).length=4^k := by
  simp only [threeHistories,List.length_map,F1.length_allWords]
  rw [Nat.pow_mul]

/-- Complete enumeration, no duplicates, and exact count of all three
spatial columns' coefficient/carry histories for every positive k. -/
theorem exact_three_column_count (k : Nat) (hk : 0 < k) :
    (threeHistories k).Nodup ∧
      (∀ h, h ∈ threeHistories k ↔ ThreeHistory k h) ∧ (threeHistories k).length=4^k :=
  ⟨threeHistories_nodup k,mem_threeHistories k hk,threeHistories_length k⟩

theorem root_carries_determine_history {k : Nat} (hk : 0 < k) {a b : Trace}
    (ha : RootHistory k a) (hb : RootHistory k b) (hc : a.carries=b.carries) : a=b := by
  obtain ⟨as,_,ea⟩ := (root_encoding k a).mp ((root_history_iff_based k hk a).mp ha)
  obtain ⟨bs,_,eb⟩ := (root_encoding k b).mp ((root_history_iff_based k hk b).mp hb)
  have he : as=bs := by
    have hh := congrArg decodeRoot hc
    simpa only [ea,eb,decode_encodeRoot] using hh
  rw [ea,eb,he]

/-- Earlier-column carries and all coefficient/digit data are forced;
only the two genuine third-column carries per time block remain free. -/
theorem third_carries_determine_history {k : Nat} (hk : 0 < k) {a b : Three}
    (ha : ThreeHistory k a) (hb : ThreeHistory k b)
    (hc : a.three.carries=b.three.carries) : a=b := by
  obtain ⟨as,_,ea⟩ := (three_encoding k a).mp ((three_history_iff_based k hk a).mp ha)
  obtain ⟨bs,_,eb⟩ := (three_encoding k b).mp ((three_history_iff_based k hk b).mp hb)
  have he : as=bs := by
    have hh := congrArg decodeThree hc
    simpa only [ea,eb,decode_encodeThree] using hh
  rw [ea,eb,he]

end P196.PaperAdjacentCounts
