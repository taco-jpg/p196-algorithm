import P196.Foundations.LychrelDigitSums
namespace Fusion196.BoundedRootCoBuchi
open Lychrel196
set_option autoImplicit false
set_option warningAsError true

/-- Number of actual decimal palindromes among the first H values of
the unchanged numeric reverse-and-add orbit, including time zero. -/
def palCount (n:Nat):Nat→Nat
  |0=>0
  |H+1=>palCount n H+(if Palindrome (orbit n H) then 1 else 0)

theorem palCount_step_le (n H:Nat):palCount n H≤palCount n (H+1):=by
  change palCount n H≤palCount n H+(if Palindrome (orbit n H) then 1 else 0)
  omega

theorem palCount_mono (n a b:Nat)(hab:a≤b):palCount n a≤palCount n b:=by
  induction b generalizing a with
  |zero=>
    have ha:a=0:=by omega
    subst a
    exact Nat.le_refl _
  |succ b ih=>
    by_cases he:a=b+1
    · subst a
      exact Nat.le_refl _
    · exact Nat.le_trans (ih a (by omega)) (palCount_step_le n b)

theorem orbit_add (n a b:Nat):orbit (orbit n a) b=orbit n (a+b):=by
  induction b with
  |zero=>rfl
  |succ b ih=>
    change step (orbit (orbit n a) b)=step (orbit n (a+b))
    rw [ih]

/-- Under denial of existence, every finite age has a later actual
palindrome, because its current numeric value is not Lychrel. -/
theorem later_pal_of_no_existence (h:¬DecimalLychrelExistence)(n a:Nat):
    ∃b,Palindrome (orbit n (a+b)):=by
  classical
  apply Classical.byContradiction
  intro hN
  apply h
  refine ⟨orbit n a,?_⟩
  intro b hb
  apply hN
  exact ⟨b,by rwa [←orbit_add]⟩

theorem count_unbounded_of_no_existence (h:¬DecimalLychrelExistence)(n C:Nat):
    ∃H,C<palCount n H:=by
  induction C with
  |zero=>
    obtain ⟨b,hb⟩:=later_pal_of_no_existence h n 0
    have hB:Palindrome (orbit n b):=by simpa only [Nat.zero_add] using hb
    refine ⟨b+1,?_⟩
    simp [palCount,hB]
  |succ C ih=>
    obtain ⟨a,ha⟩:=ih
    obtain ⟨b,hb⟩:=later_pal_of_no_existence h n a
    have hm:=palCount_mono n a (a+b) (by omega)
    refine ⟨a+b+1,?_⟩
    simp only [palCount,if_pos hb]
    omega

/-- Uniformize the finite set of possible numeric roots; no
infinite-tree compactness or regular recognition is assumed. -/
theorem bounded_roots_uniform_count (h:¬DecimalLychrelExistence)(B C:Nat):
    ∃H,∀n,n≤B→C<palCount n H:=by
  induction B with
  |zero=>
    obtain ⟨H,hH⟩:=count_unbounded_of_no_existence h 0 C
    refine ⟨H,?_⟩
    intro n hn
    have hz:n=0:=by omega
    subst n
    exact hH
  |succ B ih=>
    obtain ⟨H,hH⟩:=ih
    obtain ⟨K,hK⟩:=count_unbounded_of_no_existence h (B+1) C
    refine ⟨max H K,?_⟩
    intro n hn
    by_cases hB:n≤B
    · exact Nat.lt_of_lt_of_le (hH n hB) (palCount_mono n H (max H K) (Nat.le_max_left _ _))
    · have he:n=B+1:=by omega
      subst n
      exact Nat.lt_of_lt_of_le hK (palCount_mono (B+1) K (max H K) (Nat.le_max_right _ _))

/-- A fixed finite root bound and uniform finite palindrome budget
along arbitrarily long actual orbit prefixes suffices for decimal
Lychrel existence. The prefixes need not all avoid palindromes. -/
theorem bounded_root_count_existence (B C:Nat)
    (h:∀H:Nat,∃n:Nat,n≤B∧palCount n H≤C):
    DecimalLychrelExistence:=by
  classical
  apply Classical.byContradiction
  intro hn
  obtain ⟨H,hH⟩:=bounded_roots_uniform_count hn B C
  obtain ⟨n,hnB,hC⟩:=h H
  have hh:=hH n hnB
  omega

theorem palCount_safe_interval (n a H:Nat)
    (h:∀k,k<H→¬Palindrome (orbit n (a+k))):
    palCount n (a+H)=palCount n a:=by
  induction H with
  |zero=>rfl
  |succ H ih=>
    have hPrev:=ih (fun k hk=>h k (by omega))
    have hLast:=h H (by omega)
    change palCount n (a+H)+(if Palindrome (orbit n (a+H)) then 1 else 0)=palCount n a
    simp [hPrev,hLast]

/-- Bounded-root inverse selectors may pass a uniformly bounded
number of genuine palindromes before reaching an arbitrarily long
safe interval. This still proves existence, if such selectors are found. -/
theorem bounded_root_safe_interval_existence (B C:Nat)
    (h:∀H:Nat,∃n a:Nat,n≤B∧palCount n a≤C∧
      ∀k,k<H→¬Palindrome (orbit n (a+k))):
    DecimalLychrelExistence:=by
  apply bounded_root_count_existence B C
  intro H
  obtain ⟨n,a,hn,hC,hSafe⟩:=h H
  have hEq:=palCount_safe_interval n a H hSafe
  have hM:=palCount_mono n H (a+H) (by omega)
  exact ⟨n,hn,by omega⟩

#print axioms palCount_mono
#print axioms orbit_add
#print axioms later_pal_of_no_existence
#print axioms count_unbounded_of_no_existence
#print axioms bounded_roots_uniform_count
#print axioms bounded_root_count_existence
#print axioms palCount_safe_interval
#print axioms bounded_root_safe_interval_existence
end Fusion196.BoundedRootCoBuchi
