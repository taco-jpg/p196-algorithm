import P196.N228ClosingPrefix173.FifthOne

namespace N228ClosingPrefix173Sixth
set_option Elab.async false
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

private def sourceThird (i : Fin 2) : Nat := if i.val=0 then 4 else 13
def sourceFifth (i : Fin 4) : Nat :=
  if i.val=0 then 0 else if i.val=1 then 9 else if i.val=2 then 1 else 10

theorem preimages_checked :
    ∀ i : Fin 2, ∀ d e : Fin 19, ∀ p : Fin 2,
      let c := sourceThird i
      let l := (d.val+c/10)/10
      let u := (d.val+c/10)%10+(c+(d.val+(e.val+p.val)/10)/10)%10
      let v := (e.val+l)%10+(d.val+(e.val+p.val)/10)%10
      u=10 →
      (v=6 → e.val=0 ∨ (e.val=9 ∧ p.val=1 ∧ l=1)) ∧
      (v=7 → e.val=1 ∨ e.val=10) := by
  decide +kernel

theorem preimages (c d e p : Nat)
    (hc : c=4 ∨ c=13) (hd : d≤18) (he : e≤18) (hp : p≤1)
    (hu : (d+c/10)%10+(c+(d+(e+p)/10)/10)%10=10) :
    let l := (d+c/10)/10
    let v := (e+l)%10+(d+(e+p)/10)%10
    (v=6 → e=0 ∨ (e=9 ∧ p=1 ∧ l=1)) ∧
    (v=7 → e=1 ∨ e=10) := by
  rcases hc with rfl|rfl
  · exact preimages_checked ⟨0,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu
  · exact preimages_checked ⟨1,by decide⟩ ⟨d,by omega⟩
      ⟨e,by omega⟩ ⟨p,by omega⟩ hu

theorem middle_checked :
    ∀ i : Fin 4, ∀ f g : Fin 19, ∀ l k : Fin 2,
      let e := sourceFifth i
      let p := (f.val+(g.val+k.val)/10)/10
      let s := (f.val+(e+l.val)/10)%10+(e+p)%10
      let t := (g.val+(f.val+(e+l.val)/10)/10)%10+(f.val+(g.val+k.val)/10)%10
      2≤s → s≤9 →
      (i.val=0 ∨ (i.val=1 ∧ p=1 ∧ l.val=1) → s≤t+1 ∧ t≤s+10) ∧
      (i.val=2 ∨ i.val=3 → s≤t+2 ∧ t≤s+9) := by
  decide +kernel

theorem middle_bounds (e f g l k : Nat)
    (hf : f≤18) (hg : g≤18) (hl : l≤1) (hk : k≤1)
    (hs : 2≤(f+(e+l)/10)%10+(e+(f+(g+k)/10)/10)%10)
    (hs' : (f+(e+l)/10)%10+(e+(f+(g+k)/10)/10)%10≤9) :
    let p := (f+(g+k)/10)/10
    let s := (f+(e+l)/10)%10+(e+p)%10
    let t := (g+(f+(e+l)/10)/10)%10+(f+(g+k)/10)%10
    (e=0 ∨ (e=9 ∧ p=1 ∧ l=1) → s≤t+1 ∧ t≤s+10) ∧
    (e=1 ∨ e=10 → s≤t+2 ∧ t≤s+9) := by
  dsimp only
  constructor
  · intro he
    rcases he with rfl | ⟨rfl,hp,hl1⟩
    · exact (middle_checked ⟨0,by decide⟩ ⟨f,by omega⟩
        ⟨g,by omega⟩ ⟨l,by omega⟩ ⟨k,by omega⟩ hs hs').1 (Or.inl rfl)
    · exact (middle_checked ⟨1,by decide⟩ ⟨f,by omega⟩
        ⟨g,by omega⟩ ⟨l,by omega⟩ ⟨k,by omega⟩ hs hs').1
        (Or.inr ⟨rfl,hp,hl1⟩)
  · intro he
    rcases he with rfl | rfl
    · exact (middle_checked ⟨2,by decide⟩ ⟨f,by omega⟩
        ⟨g,by omega⟩ ⟨l,by omega⟩ ⟨k,by omega⟩ hs hs').2 (Or.inl rfl)
    · exact (middle_checked ⟨3,by decide⟩ ⟨f,by omega⟩
        ⟨g,by omega⟩ ⟨l,by omega⟩ ⟨k,by omega⟩ hs hs').2 (Or.inr rfl)

theorem fourth_ports_checked :
    ∀ e : Fin 19, ∀ h : Fin 2, (e.val+h.val)/10=0 →
      let w := (e.val+1)%10+(e.val+h.val)%10
      (w=13 → e.val=6 ∧ h.val=0) ∧
      (w=15 → e.val=7 ∧ h.val=0) := by
  decide +kernel

theorem output_checked :
    ∀ s t : Fin 19, ∀ h : Fin 2,
      2≤s.val → s.val≤9 → (s.val+(t.val+h.val)/10)/10=0 →
      let x := s.val%10+(s.val+(t.val+h.val)/10)%10
      let y := t.val%10+(t.val+h.val)%10
      (s.val≤t.val+1 ∧ t.val≤s.val+10 →
        (x%2=0 → x≤y+2) ∧ (x%2=1 → y≤x ∨ y=9)) ∧
      (s.val≤t.val+2 ∧ t.val≤s.val+9 →
        (x%2=0 → x≤y+4) ∧ (x%2=1 → y+2≤x ∨ y=9)) := by
  decide +kernel

#print axioms preimages_checked
#print axioms middle_checked
#print axioms fourth_ports_checked
#print axioms output_checked
end N228ClosingPrefix173Sixth
