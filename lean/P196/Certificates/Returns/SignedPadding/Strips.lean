import P196.Certificates.Returns.SignedPadding.Covariance

/-! Computable maximal removal of a constant prefix/suffix. Distinct
interface letters give a unique simultaneous two-sided decomposition. -/

namespace PaperSignedPadding

variable {α : Type u} [instDecidableEq : DecidableEq α]

def PrefixReduced (c : α) (W : List α) : Prop := W.head? ≠ some c

def SuffixReduced (c : α) (W : List α) : Prop := W.getLast? ≠ some c

def prefixStrip (c : α) : List α → Nat × List α
  | [] => (0,[])
  | a::W => if a=c then ((prefixStrip c W).1+1,(prefixStrip c W).2) else (0,a::W)

theorem prefix_decomposition (c : α) (W : List α) :
    W=List.replicate (prefixStrip c W).1 c++(prefixStrip c W).2 := by
  induction W with
  | nil => rfl
  | cons a W ih =>
      by_cases h : a=c
      · subst a
        simp only [prefixStrip,if_pos rfl,List.replicate_succ,List.cons_append]
        exact congrArg (c::·) ih
      · simp [prefixStrip,h]

theorem prefix_reduced (c : α) (W : List α) :
    PrefixReduced c (prefixStrip c W).2 := by
  induction W with
  | nil => simp [prefixStrip,PrefixReduced]
  | cons a W ih =>
      by_cases h : a=c
      · simpa [prefixStrip,h] using ih
      · simp [prefixStrip,h,PrefixReduced]

theorem prefix_of_reduced (c : α) (W : List α) (h : PrefixReduced c W) :
    prefixStrip c W=(0,W) := by
  cases W with
  | nil => rfl
  | cons a W =>
      have ha : a≠c := by simpa [PrefixReduced] using h
      simp [prefixStrip,ha]

theorem prefix_padding (c : α) (n : Nat) (W : List α) :
    prefixStrip c (List.replicate n c++W)=
      (n+(prefixStrip c W).1,(prefixStrip c W).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp [List.replicate_succ,prefixStrip,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem prefix_unique (c : α) (n : Nat) (W : List α) (h : PrefixReduced c W) :
    prefixStrip c (List.replicate n c++W)=(n,W) := by
  rw [prefix_padding,prefix_of_reduced c W h]
  simp

include instDecidableEq in
theorem prefix_reduced_left (c : α) (U V : List α)
    (h : PrefixReduced c (U++V)) : PrefixReduced c U := by
  cases U with
  | nil => simp [PrefixReduced]
  | cons a U => simpa [PrefixReduced] using h

include instDecidableEq in
theorem prefix_reduced_right_padding (c d : α) (n : Nat) (W : List α)
    (hne : c≠d) (h : PrefixReduced c W) : PrefixReduced c (W++List.replicate n d) := by
  cases W with
  | nil =>
      cases n with
      | zero => simp [PrefixReduced]
      | succ n => simpa [PrefixReduced,List.replicate_succ] using Ne.symm hne
  | cons a W => simpa [PrefixReduced] using h

def suffixStrip (c : α) (W : List α) : Nat × List α :=
  ((prefixStrip c W.reverse).1,(prefixStrip c W.reverse).2.reverse)

theorem suffix_decomposition (c : α) (W : List α) :
    W=(suffixStrip c W).2++List.replicate (suffixStrip c W).1 c := by
  have h:=congrArg List.reverse (prefix_decomposition c W.reverse)
  simpa only [suffixStrip,List.reverse_reverse,List.reverse_append,List.reverse_replicate] using h

theorem suffix_reduced (c : α) (W : List α) :
    SuffixReduced c (suffixStrip c W).2 := by
  simpa only [suffixStrip,SuffixReduced,List.getLast?_reverse,PrefixReduced]
    using prefix_reduced c W.reverse

theorem suffix_unique (c : α) (n : Nat) (W : List α) (h : SuffixReduced c W) :
    suffixStrip c (W++List.replicate n c)=(n,W) := by
  have hp : PrefixReduced c W.reverse := by simpa [PrefixReduced,SuffixReduced] using h
  simp only [suffixStrip,List.reverse_append,List.reverse_replicate,prefix_unique c n W.reverse hp,
    List.reverse_reverse]

theorem suffix_padding (c : α) (n : Nat) (W : List α) :
    suffixStrip c (W++List.replicate n c)=
      (n+(suffixStrip c W).1,(suffixStrip c W).2) := by
  simp only [suffixStrip,List.reverse_append,List.reverse_replicate,prefix_padding]

structure InterfaceStrip (α : Type u) where
  left : Nat
  right : Nat
  core : List α
  deriving DecidableEq, Repr

def InterfaceReduced (c d : α) (W : List α) : Prop :=
  PrefixReduced c W ∧ SuffixReduced d W

def interfaceStrip (c d : α) (W : List α) : InterfaceStrip α :=
  let p:=prefixStrip c W
  let q:=suffixStrip d p.2
  ⟨p.1,q.1,q.2⟩

theorem interface_decomposition (c d : α) (W : List α) :
    W=List.replicate (interfaceStrip c d W).left c++(interfaceStrip c d W).core++
      List.replicate (interfaceStrip c d W).right d := by
  have hp:=prefix_decomposition c W
  have hq:=suffix_decomposition d (prefixStrip c W).2
  change W=List.replicate (prefixStrip c W).1 c++(suffixStrip d (prefixStrip c W).2).2++
    List.replicate (suffixStrip d (prefixStrip c W).2).1 d
  calc
    W=List.replicate (prefixStrip c W).1 c++(prefixStrip c W).2 := hp
    _=_ := by
      simpa only [List.append_assoc] using
        congrArg (fun V=>List.replicate (prefixStrip c W).1 c++V) hq

theorem interface_reduced (c d : α) (W : List α) :
    InterfaceReduced c d (interfaceStrip c d W).core := by
  refine ⟨?_,suffix_reduced d (prefixStrip c W).2⟩
  have hp:=prefix_reduced c W
  rw [suffix_decomposition d (prefixStrip c W).2] at hp
  exact prefix_reduced_left c _ _ hp

theorem interface_unique (c d : α) (a r : Nat) (W : List α)
    (hne : c≠d) (h : InterfaceReduced c d W) :
    interfaceStrip c d (List.replicate a c++W++List.replicate r d)=⟨a,r,W⟩ := by
  have hp:=prefix_unique c a (W++List.replicate r d)
    (prefix_reduced_right_padding c d r W hne h.1)
  simp only [List.append_assoc] at hp ⊢
  simp only [interfaceStrip,hp,suffix_unique d r W h.2]

theorem interface_padding (c d : α) (a r : Nat) (W : List α) (hne : c≠d) :
    interfaceStrip c d (List.replicate a c++W++List.replicate r d)=
      ⟨a+(interfaceStrip c d W).left,r+(interfaceStrip c d W).right,
        (interfaceStrip c d W).core⟩ := by
  have h:=interface_unique c d (a+(interfaceStrip c d W).left)
    (r+(interfaceStrip c d W).right) (interfaceStrip c d W).core hne (interface_reduced c d W)
  have he : List.replicate a c++W++List.replicate r d=
      List.replicate (a+(interfaceStrip c d W).left) c++(interfaceStrip c d W).core++
        List.replicate (r+(interfaceStrip c d W).right) d := by
    conv => lhs; rw [interface_decomposition c d W]
    rw [Nat.add_comm r (interfaceStrip c d W).right]
    simp only [←List.replicate_append_replicate,List.append_assoc]
  rw [he]
  exact h

end PaperSignedPadding

#print axioms PaperSignedPadding.prefix_decomposition
#print axioms PaperSignedPadding.prefix_reduced
#print axioms PaperSignedPadding.prefix_unique
#print axioms PaperSignedPadding.suffix_decomposition
#print axioms PaperSignedPadding.suffix_reduced
#print axioms PaperSignedPadding.suffix_unique
#print axioms PaperSignedPadding.interface_decomposition
#print axioms PaperSignedPadding.interface_reduced
#print axioms PaperSignedPadding.interface_unique
#print axioms PaperSignedPadding.interface_padding
