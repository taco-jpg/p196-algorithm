import DerivativeMaskGeometry

namespace Fusion196.CyclotomicMaskTransform
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.RunDerivativeOracle
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem pow_pos (n : Nat) : 0<10^n := Nat.pow_pos (by decide)

def rho (u : Nat) := 10^(2*u)-10^u+1

/-- Explicit symmetric three-run substitution. The substituted run
occupies h+2u digits, and the final following gap is supplied
separately (interior gap decreases by 2u). -/
def tile (u h g : Nat) (rs : List Run) : List Run :=
  (u,u)::(h-2*u,u)::(u,g)::rs

def transform (u : Nat) (rs : List Run) : List Run :=
  match rs with
  | []=>[]
  | [(h,g)]=>tile u h g []
  | (h,g)::r::rs=>tile u h (g-2*u) (transform u (r::rs))

/-- All original runs and gaps may be independent. No common
multiple of 2u is necessary. -/
theorem run_factor (u h : Nat) (hu:0<u) (hh:3*u≤h) :
    rho u*(10^h-1)=
      (10^u-1)+10^(2*u)*(10^(h-2*u)-1)+10^(h+u)*(10^u-1) := by
  let P:=10^u
  let Q:=10^(2*u)
  let S:=10^h
  let T:=10^(h-2*u)
  let R:=rho u
  have hP:0<P:=pow_pos _
  have hQ:0<Q:=pow_pos _
  have hS:0<S:=pow_pos _
  have hT:0<T:=pow_pos _
  have hQP:P≤Q:=Nat.pow_le_pow_right (by decide :0<10) (by omega)
  have hQ':Q=P*P:=by unfold Q P;rw [←Nat.pow_add];congr 1;omega
  have hS':Q*T=S:=by unfold Q T S;rw [←Nat.pow_add,show 2*u+(h-2*u)=h by omega]
  have hsp:10^(h+u)=S*P:=by unfold S P;rw [Nat.pow_add]
  have hR:R+P=Q+1:=by unfold R rho P Q;omega
  have h1:=congrArg (fun t=>R*t) (Nat.sub_add_cancel (show 1≤S by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h1
  have h2:=congrArg (fun t=>t*S) hR
  simp only [Nat.add_mul,Nat.one_mul] at h2
  have h3:=congrArg (fun t=>Q*t) (Nat.sub_add_cancel (show 1≤T by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h3
  rw [hS'] at h3
  have h4:=congrArg (fun t=>(S*P)*t) (Nat.sub_add_cancel (show 1≤P by omega))
  simp only [Nat.mul_add,Nat.mul_one] at h4
  rw [show S*P*P=Q*S by rw [hQ'];ac_rfl] at h4
  rw [hsp]
  change R*(S-1)=(P-1)+Q*(T-1)+(S*P)*(P-1)
  rw [Nat.mul_comm P S] at h2
  omega

theorem tile_length (u h g : Nat) (rs : List Run) (hh:3*u≤h) :
    length (tile u h g rs)=h+2*u+g+length rs := by
  simp [tile,length];omega

theorem tile_good (u h g : Nat) (rs : List Run) (hh:3*u≤h) (hg:u≤g)
    (hr:Good u rs) : Good u (tile u h g rs) := by
  exact ⟨by omega,by omega,by omega,by omega,by omega,hg,hr⟩

theorem tile_mask (u h g : Nat) (rs : List Run) (hu:0<u) (hh:3*u≤h) :
    mask (tile u h g rs)=rho u*(10^h-1)+10^(h+2*u+g)*mask rs := by
  unfold tile
  simp only [mask_cons]
  rw [run_factor u h hu hh]
  simp only [Nat.mul_add]
  have hp1:10^(u+u)=10^(2*u):=by congr 1;omega
  have hp2:10^(2*u)*10^(h-2*u+u)=10^(h+u):=by
    rw [←Nat.pow_add];congr 1;omega
  have hp3:10^(h+u)*10^(u+g)=10^(h+2*u+g):=by
    rw [←Nat.pow_add];congr 1;omega
  rw [hp1,
    show 10^(2*u)*(10^(h-2*u+u)*(10^u-1))=10^(h+u)*(10^u-1) by rw [←Nat.mul_assoc,hp2],
    show 10^(2*u)*(10^(h-2*u+u)*(10^(u+g)*mask rs))=10^(h+2*u+g)*mask rs by
      rw [←Nat.mul_assoc,hp2,←Nat.mul_assoc,hp3]]
  omega

theorem transform_spec (u h g : Nat) (rs : List Run) (hu:0<u)
    (hr:Good (3*u) ((h,g)::rs)) :
    Good u (transform u ((h,g)::rs)) ∧
    length (transform u ((h,g)::rs))=length ((h,g)::rs)+2*u ∧
    mask (transform u ((h,g)::rs))=rho u*mask ((h,g)::rs) := by
  induction rs generalizing h g with
  | nil=>
    have hh:=hr.1
    have hg:=hr.2.1
    simp only [transform]
    refine ⟨tile_good u h g [] hh (by omega) True.intro,?_,?_⟩
    · rw [tile_length u h g [] hh];simp [length];omega
    · rw [tile_mask u h g [] hu hh,mask_cons];simp [mask,maskWord,num]
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    have hh:=hr.1
    have hg:=hr.2.1
    obtain ⟨hg',hl,hm⟩:=ih h' g' hr.2.2
    simp only [transform]
    refine ⟨tile_good u h (g-2*u) _ hh (by omega) hg',?_,?_⟩
    · rw [tile_length u h (g-2*u) _ hh,hl]
      simp only [length]
      omega
    · rw [tile_mask u h (g-2*u) _ hu hh,hm,mask_cons]
      rw [show h+2*u+(g-2*u)=h+g by omega,Nat.mul_add]
      simp only [mask_cons,Nat.mul_add]
      ac_rfl

/-- Reverse padded mask words directly, preserving original list
widths and all top zeros. -/
theorem backwards_mask_cons (h g : Nat) (rs : List Run) :
    backwards (maskWord ((h,g)::rs))=
      backwards (maskWord rs)+10^(length rs+g)*(10^h-1) := by
  simp only [maskWord,backwards,scale,mask_scale,reverse_zero,reverse_nines,Nat.mul_zero,Nat.add_zero]
  rw [Nat.pow_add]
  ac_rfl

theorem tile_backwards (u h g : Nat) (rs : List Run) (hu:0<u) (hh:3*u≤h) :
    backwards (maskWord (tile u h g rs))=
      backwards (maskWord rs)+10^(length rs+g)*rho u*(10^h-1) := by
  unfold tile
  simp only [backwards_mask_cons,length]
  -- Normalize the common factor of each of the three blocks.
  have he1:10^(u+g+length rs+u)=10^(length rs+g)*10^(2*u):=by
    rw [←Nat.pow_add];congr 1;omega
  have he2:10^(h-2*u+u+(u+g+length rs)+u)=10^(length rs+g)*10^(h+u):=by
    rw [←Nat.pow_add];congr 1;omega
  rw [he1,he2]
  rw [show 10^(length rs+g)*rho u*(10^h-1)=10^(length rs+g)*(rho u*(10^h-1)) by ac_rfl,run_factor u h hu hh]
  simp only [Nat.mul_add]
  ac_rfl

theorem transform_backwards (u h g : Nat) (rs : List Run) (hu:0<u)
    (hr:Good (3*u) ((h,g)::rs)) :
    backwards (maskWord (transform u ((h,g)::rs)))=
      rho u*backwards (maskWord ((h,g)::rs)) := by
  induction rs generalizing h g with
  | nil=>
    have hh:=hr.1
    simp only [transform,tile_backwards u h g [] hu hh,backwards_mask_cons,maskWord,backwards,length,Nat.zero_add]
    simp [reverse_zero,reverse_nines,scale]
    ac_rfl
  | cons z rs ih=>
    rcases z with ⟨h',g'⟩
    have hh:=hr.1
    have hg:=hr.2.1
    have htail:=ih h' g' hr.2.2
    have hlen:=
      (transform_spec u h' g' rs hu hr.2.2).2.1
    simp only [transform]
    rw [tile_backwards u h (g-2*u) _ hu hh,htail,hlen,backwards_mask_cons,Nat.mul_add]
    rw [show length ((h',g')::rs)+2*u+(g-2*u)=length ((h',g')::rs)+g by omega]
    simp only [backwards_mask_cons,Nat.mul_add]
    ac_rfl

#print axioms run_factor
#print axioms transform_spec
#print axioms transform_backwards
end Fusion196.CyclotomicMaskTransform
