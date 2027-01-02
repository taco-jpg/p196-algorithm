import ElasticCorridorMorphology
namespace Fusion196.CorridorRankRepick.Elastic.Periodic
open Lychrel196 X07GuardBridge PaperX07Rigidity Fusion196.CompressedRankBridge
open Fusion196.DerivativeAmplitudeReset
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def treps {α:Type} (xs:List α) : Nat→List α
  | 0=>[]
  | n+1=>xs++treps xs n

theorem treps_length {α:Type} (xs:List α) (n:Nat) :
    (treps xs n).length=xs.length*n := by
  induction n with
  | zero=>simp [treps]
  | succ n ih=>simp [treps,ih,Nat.mul_succ,Nat.add_comm]

theorem treps_add {α:Type} (xs:List α) (n m:Nat) :
    treps xs (n+m)=treps xs n++treps xs m := by
  induction n with
  | zero=>simp [treps]
  | succ n ih=>
    rw [show n+1+m=n+m+1 by omega]
    simp [treps,ih,List.append_assoc]

theorem pack_append (r:Nat) (xs ys:List Slice) :
    pack r (xs++ys)=pack r xs++pack r ys := by simp [pack,List.map_append]
theorem pack_reps (r n:Nat) (xs:List Slice) :
    pack r (treps xs n)=reps (pack r xs) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [treps,reps,pack_append,ih]
theorem split_append (r:Nat) (xs ys:List Slice) :
    splitSlices r (xs++ys)=splitSlices r xs++splitSlices r ys := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    obtain ⟨b,c⟩:=a
    simp only [List.cons_append,splitSlices,ih]

def motif : List Slice := [(true,999),(true,933),(false,175),(false,66),(true,824)]
def basePre : List Slice := [(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824)]
def basePost : List Slice := [(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933),(false,175),(false,66),(true,824),(true,999),(true,933)]
def palPre : List Slice := [(false,66),(true,829),(true,999),(false,437),(false,770),(false,66),(true,824),(true,999),(true,932),(false,175),(true,165),(true,429),(true,999),(false,433),(false,770),(false,66),(true,824),(true,999),(true,932),(false,175),(true,66),(true,829),(true,999),(true,433),(false,770),(false,66),(true,824),(true,999),(true,932),(false,175),(false,66),(true,824)]
def palPost : List Slice := [(true,999),(true,933),(false,175),(false,66),(true,924),(true,999),(true,933),(false,175),(false,560),(true,829),(true,999),(false,433),(false,175),(false,66),(true,924),(true,999),(true,933),(false,175),(true,560),(true,829),(true,999),(false,437),(false,274),(false,66),(true,924),(true,999),(true,933),(false,175),(true,560),(true,429),(true,999),(true,433)]
def body (m:Nat) := treps motif (2*m)
def baseSlices (m:Nat) := basePre++(body m++basePost)
def palSlices (m:Nat) := palPre++(body m++palPost)
def baseSplit (r m:Nat) := splitSlices r (baseSlices m)++[(3,175)]
def palSplit (r m:Nat) := splitSlices r (palSlices m)++[(3,175)]
def palWord (r m:Nat) := uniform r (pack r (palSlices m))++cap 3 175

theorem pre_eq : basePre=[(false,66),(true,824)]++treps motif 6 := by decide +kernel
theorem post_eq : basePost=treps motif 6++[(true,999),(true,933)] := by decide +kernel
theorem pack_motif (r:Nat) : pack r motif=(p7 r).mid := by
  change [1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,
    1000*stockVal r false+66,1000*stockVal r true+824]=_
  rw [pack_true _ _ (by decide : 999<1000),pack_true _ _ (by decide : 933<1000),
    pack_false,pack_false,pack_true _ _ (by decide : 824<1000)]
  rfl
theorem pack_base (r m:Nat) : pack r (baseSlices m)=vals (p7 r) (12+2*m) := by
  rw [baseSlices,pre_eq,post_eq,body]
  simp only [pack_append,pack_reps,pack_motif,List.append_assoc]
  let z:=pack r [(true,999),(true,933)]
  have he:reps (p7 r).mid 6++(reps (p7 r).mid (2*m)++(reps (p7 r).mid 6++z))=
      reps (p7 r).mid (12+2*m)++z := by
    rw [←List.append_assoc (reps (p7 r).mid (2*m)) (reps (p7 r).mid 6) z,←reps_add]
    rw [←List.append_assoc (reps (p7 r).mid 6) (reps (p7 r).mid (2*m+6)) z,←reps_add]
    rw [show 6+(2*m+6)=12+2*m by omega]
  rw [he]
  change [1000*stockVal r false+66,1000*stockVal r true+824]++(reps (p7 r).mid (12+2*m)++
    [1000*stockVal r true+999,1000*stockVal r true+933])=_
  rw [pack_false,pack_true _ _ (by decide : 824<1000),pack_true _ _ (by decide : 999<1000),
    pack_true _ _ (by decide : 933<1000)]
  rfl

theorem base_num (r m:Nat) : num (baseSplit r m)=num (word r (p7 r) (12+2*m)) := by
  unfold baseSplit
  rw [split_num_cap,pack_base]
  rfl
theorem base_width (r m:Nat) : width (baseSplit r m)=width (word r (p7 r) (12+2*m)) := by
  unfold baseSplit
  rw [split_width_cap,pack_base]
  rfl
theorem pal_num (r m:Nat) : num (palSplit r m)=num (palWord r m) := split_num_cap _ _
theorem pal_width (r m:Nat) : width (palSplit r m)=width (palWord r m) := split_width_cap _ _

theorem caps_motif : ∀ z∈motif,z.2<1000 := by decide +kernel
theorem caps_reps {xs:List Slice} (h:∀ z∈xs,z.2<1000) (n:Nat) :
    ∀ z∈treps xs n,z.2<1000 := by
  induction n with
  | zero=>simp [treps]
  | succ n ih=>
    intro z hz
    rw [treps,List.mem_append] at hz
    exact hz.elim (h z) (ih z)
theorem split_bounded (r:Nat) (xs:List Slice) (h:∀ z∈xs,z.2<1000) :
    Bounded (splitSlices r xs) := by
  induction xs with
  | nil=>exact True.intro
  | cons a xs ih=>
    obtain ⟨b,c⟩:=a
    exact ⟨h (b,c) (by simp),stock_bound r b,ih (fun x hx=>h x (by simp [hx]))⟩
theorem body_bound (r m:Nat) : Bounded (splitSlices r (body m)) :=
  split_bounded _ _ (caps_reps caps_motif (2*m))
def inner (r m:Nat) := splitSlices r (body m)++[(3,999)]
theorem inner_same (r m:Nat) : Same (inner r m) (inner r m) := by
  have h:Bounded (inner r m):=bound_append _ _ (body_bound _ _) (by exact ⟨by decide,True.intro⟩)
  exact ⟨rfl,h,h,rfl⟩

theorem pal_same (r m:Nat) : Same (baseSplit r m) (palSplit r m) := by
  have h0:=inner_same r m
  have h1:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h0
  have h2:= shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h1
  have h3:= stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h2
  have h4:= shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h3
  have h5:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h4
  have h6:= shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h5
  have h7:= stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h6
  have h8:Same ([(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824)])) ([(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h7
  have h9:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h8
  have h10:= shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h9
  have h11:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h10
  have h12:= shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h11
  have h13:= stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h12
  have h14:= shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h13
  have h15:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h14
  have h16:Same ([(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66)])) ([(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 175 66 770 560 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h15
  have h17:= stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h16
  have h18:= shell_same 3 933 824 433 829 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h17
  have h19:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h18
  have h20:= shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h19
  have h21:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h20
  have h22:= shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h21
  have h23:= stock_shell_pair r false true true false _ _ (by simp [stockVal,Nat.add_comm]) h22
  have h24:Same ([(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)])) ([(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h23
  have h25:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h24
  have h26:= shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h25
  have h27:= stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h26
  have h28:= shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h27
  have h29:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h28
  have h30:= shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h29
  have h31:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h30
  have h32:Same ([(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933)])) ([(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h31
  have h33:= stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h32
  have h34:= shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h33
  have h35:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h34
  have h36:= shell_same 3 175 66 770 560 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h35
  have h37:= stock_shell_pair r true false false true _ _ (by simp [stockVal,Nat.add_comm]) h36
  have h38:= shell_same 3 933 824 433 829 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h37
  have h39:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h38
  have h40:Same ([(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999)])) ([(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h39
  have h41:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h40
  have h42:= shell_same 3 824 933 429 437 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h41
  have h43:= stock_shell_pair r false true true false _ _ (by simp [stockVal,Nat.add_comm]) h42
  have h44:= shell_same 3 66 175 165 274 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h43
  have h45:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h44
  have h46:= shell_same 3 175 66 175 66 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h45
  have h47:= stock_shell_pair r true false true false _ _ (by simp [stockVal,Nat.add_comm]) h46
  have h48:Same ([(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824)])) ([(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,165),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,274),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 933 824 932 924 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h47
  have h49:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h48
  have h50:= shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h49
  have h51:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h50
  have h52:= shell_same 3 824 933 824 933 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h51
  have h53:= stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h52
  have h54:= shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h53
  have h55:= stock_shell_pair r false false false false _ _ (by simp [stockVal,Nat.add_comm]) h54
  have h56:Same ([(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66)])) ([(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,165),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,274),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 175 66 770 560 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h55
  have h57:= stock_shell_pair r true false false true _ _ (by simp [stockVal,Nat.add_comm]) h56
  have h58:= shell_same 3 933 824 437 429 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h57
  have h59:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h58
  have h60:= shell_same 3 999 999 999 999 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h59
  have h61:= stock_shell_pair r true true true true _ _ (by simp [stockVal,Nat.add_comm]) h60
  have h62:= shell_same 3 824 933 829 433 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h61
  have h63:= stock_shell_pair r false true false true _ _ (by simp [stockVal,Nat.add_comm]) h62
  have h64:Same ([(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)])) ([(3,66),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,165),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(inner r m++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,274),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,175)])):= by
    simpa only [shell,List.append_assoc,List.cons_append,List.nil_append] using shell_same 3 66 175 66 175 _ _ (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) h63
  unfold baseSplit palSplit baseSlices palSlices
  simp only [split_append,List.append_assoc]
  change Same ([(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(splitSlices r (body m)++([(3,999)]++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175)]))) ([(3,66),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,165),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,770),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true),(3,999),(r,stockVal r true),(3,932),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,824),(r,stockVal r true)]++(splitSlices r (body m)++([(3,999)]++[(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r false),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r false),(3,175),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,829),(r,stockVal r true),(3,999),(r,stockVal r true),(3,437),(r,stockVal r false),(3,274),(r,stockVal r false),(3,66),(r,stockVal r false),(3,924),(r,stockVal r true),(3,999),(r,stockVal r true),(3,933),(r,stockVal r true),(3,175),(r,stockVal r false),(3,560),(r,stockVal r true),(3,429),(r,stockVal r true),(3,999),(r,stockVal r true),(3,433),(r,stockVal r true),(3,175)])))
  simpa only [inner,List.append_assoc] using h64
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

theorem caps_pre : ∀ z∈palPre,z.2<1000 := by
  have h:palPre.all (fun z=>decide (z.2<1000))=true := by decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
theorem caps_post : ∀ z∈palPost,z.2<1000 := by
  have h:palPost.all (fun z=>decide (z.2<1000))=true := by decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)
theorem pal_caps (m:Nat) : ∀ z∈palSlices m,z.2<1000 := by
  intro z hz
  simp only [palSlices,List.mem_append] at hz
  rcases hz with hp|hb|hs
  · exact caps_pre z hp
  · exact caps_reps caps_motif _ z hb
  · exact caps_post z hs
theorem base_full (r m:Nat) : Full (baseSplit r m) := by
  unfold Full
  rw [base_num,base_width]
  exact full7 _ _
theorem palWord_full (r m:Nat) : Full (palWord r m) :=
  full_append _ _ (uniform_bound _ _ (pack_bound r (palSlices m) (pal_caps m))) (full_single 3 175 (by decide) (by decide) (by decide))
theorem palWord_bound (r m:Nat) : Bounded (palWord r m) :=
  bound_append _ _ (uniform_bound _ _ (pack_bound r (palSlices m) (pal_caps m))) (cap_bound 3 175 (by decide))
theorem pal_full (r m:Nat) : Full (palSplit r m) := by
  unfold Full
  rw [pal_num,pal_width]
  exact palWord_full r m
theorem pal_shared_step (r m:Nat) :
    step (num (palWord r m))=step (num (word r (p7 r) (12+2*m))) := by
  rw [←pal_num,←base_num,step,step,actual_reverse _ (pal_same r m).rightBound (pal_full _ _),
    actual_reverse _ (pal_same r m).leftBound (base_full _ _)]
  exact (pal_same r m).sum_eq.symm
theorem pal_safe (r m:Nat) : ¬Palindrome (num (palWord r m)) := by
  have hm:num (palWord r m)%100=66 := by
    have h:palWord r m=(sz r,66)::(uniform r (pack r (palSlices m).tail)++cap 3 175) := rfl
    rw [h,num_mod100_cons]
  have hr:backwards (palWord r m)%100=71 := by
    unfold palWord
    rw [back_append,cap_back _ _ (by decide : 175<10^3),cap_scale]
    rw [show paddedReverse 3 175=571 by decide +kernel,Nat.add_mod,Nat.mul_mod]
    simp
  exact nonpal_by_mod (palWord r m) (palWord_bound r m) (palWord_full r m) hm hr

theorem pal_width_gain (r m:Nat) :
    width (palWord r m)=width (word r (p0 r) (12+2*m))+3 := by
  rw [←pal_width,←(pal_same r m).width_eq,base_width,word_width,word_width]
  simp [vals,reps_len,p0,p7]

theorem pal_connected (r m:Nat) :
    SafeComponent.Connected step Palindrome (num (word r (p0 r) (12+2*m))) (num (palWord r m)) := by
  let n:=12+2*m
  have h0:SafeComponent.Connected step Palindrome (num (word r (p0 r) n)) (num (word r (p0 r) n)):=.refl
  have h1:=h0.forward (safe0 r n)
  rw [step0] at h1
  have h2:=h1.forward (safe1 r n)
  rw [step1] at h2
  have h3:=h2.forward (safe2 r n)
  rw [step2] at h3
  have h4:=h3.forward (safe3 r n)
  rw [step3] at h4
  have h5:=h4.forward (safe4 r n)
  rw [step4] at h5
  have h6:=h5.forward (safe5 r n)
  rw [step5] at h6
  have h7:=h6.forward (safe6 r n)
  rw [step6] at h7
  have h8:=h7.forward (safe7 r n)
  change SafeComponent.Connected step Palindrome (num (word r (p0 r) n))
    (step (num (word r (p7 r) (12+2*m)))) at h8
  rw [←pal_shared_step] at h8
  exact h8.backward (pal_safe r m)

theorem pal_eval (r m:Nat) : num (palWord r m)=ev (X r) (pack r (palSlices m)++[175]) := by
  rw [palWord,num_append,uniform_num,uniform_scale,cap_num _ _ (by decide),ev_append]
  simp [ev]
theorem cg_pair_motif (r:Nat) :
    Cong (M2 r) (ev (X r) (pack r motif++pack r motif)) 0 := by
  have h:=eval_cong r (pack r motif++pack r motif)
  rw [pack_motif] at h ⊢
  have he:evenSum ((p7 r).mid++(p7 r).mid)=3*(X r-1) := by
    simp only [p7,List.cons_append,List.nil_append,evenSum]
    have hx:=x_large r
    omega
  have ho:oddSum ((p7 r).mid++(p7 r).mid)=3*(X r-1) := by
    simp only [p7,List.cons_append,List.nil_append,oddSum]
    have hx:=x_large r
    omega
  rw [he,ho] at h
  have hmul:(X r-1)*(X r+1)=M2 r := by
    unfold M2
    rw [Nat.mul_add,Nat.mul_one,Nat.sub_mul,Nat.one_mul,Nat.pow_two]
    have hx:=x_pos r
    have he:=Nat.le_mul_of_pos_left (X r) hx
    rw [Nat.mul_comm] at he
    omega
  have h3:3*(X r-1)+X r*(3*(X r-1))=3*M2 r := by
    calc
      _=(3*(X r-1))*(X r+1) := by
        rw [Nat.mul_add,Nat.mul_one]
        ac_rfl
      _=3*M2 r := by rw [Nat.mul_assoc,hmul]
  rw [h3] at h
  exact cg_trans h ⟨0,3,by simp⟩

theorem pack_body_len (r m:Nat) : (pack r (body m)).length=10*m := by
  simp [pack,body,treps_length,motif]
  omega
theorem pack_pre_len (r:Nat) : (pack r palPre).length=32 := by simp [pack,palPre]
theorem body_cong (r m:Nat) : Cong (M2 r) (ev (X r) (pack r (body m))) 0 := by
  induction m with
  | zero=>exact cg_refl _ _
  | succ m ih=>
    have h:pack r (body (m+1))=(pack r motif++pack r motif)++pack r (body m) := by
      unfold body
      rw [show 2*(m+1)=2+2*m by omega,treps_add,pack_append]
      rfl
    rw [h]
    have hlen:(pack r motif++pack r motif).length=2*5 := by simp [pack,motif]
    exact cg_trans (cg_eval_append r _ _ 5 hlen) (by simpa using cg_add (cg_pair_motif r) ih)
theorem eval_m_cong_zero (r m:Nat) :
    Cong (M2 r) (num (palWord r m)) (num (palWord r 0)) := by
  rw [pal_eval,pal_eval]
  have he:pack r (palSlices m)++[175]=pack r palPre++(pack r (body m)++(pack r palPost++[175])) := by
    simp only [palSlices,pack_append,List.append_assoc]
  have h0:pack r (palSlices 0)++[175]=pack r palPre++(pack r palPost++[175]) := by
    simp only [palSlices,body,Nat.mul_zero,treps,pack_append,List.append_assoc]
    rfl
  rw [he,h0]
  have h1:=cg_eval_append r (pack r palPre) (pack r (body m)++(pack r palPost++[175])) 16 (pack_pre_len r)
  have h2:=cg_eval_append r (pack r (body m)) (pack r palPost++[175]) (5*m) (by rw [pack_body_len];omega)
  have h3:=cg_trans h2 (by simpa using cg_add (body_cong r m) (cg_refl (M2 r) (ev (X r) (pack r palPost++[175]))))
  exact cg_trans h1 (cg_trans (cg_add (cg_refl _ _) h3) (cg_symm (cg_eval_append r _ _ 16 (pack_pre_len r))))
theorem pal_even0 (r:Nat) : evenSum (pack r (palSlices 0)++[175])=23*X r-16 := by
  have hx:=x_eq r
  have hv:=v_pos r
  have he:1000*stockVal r true=X r-1000 := by
    change 1000*(V r-1)=_
    rw [Nat.mul_sub,Nat.mul_one,hx]
  change evenSum [1000*stockVal r false+66,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+437,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r true+165,1000*stockVal r true+429,1000*stockVal r true+999,1000*stockVal r false+433,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r true+66,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r true+433,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+560,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+433,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r true+560,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+437,1000*stockVal r false+274,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r true+560,1000*stockVal r true+429,1000*stockVal r true+999,1000*stockVal r true+433,175]=_
  simp only [pack_false,he,evenSum]
  omega
theorem pal_odd0 (r:Nat) : oddSum (pack r (palSlices 0)++[175])=16*X r-23 := by
  have hx:=x_eq r
  have hv:=v_pos r
  have he:1000*stockVal r true=X r-1000 := by
    change 1000*(V r-1)=_
    rw [Nat.mul_sub,Nat.mul_one,hx]
  change oddSum [1000*stockVal r false+66,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+437,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r true+165,1000*stockVal r true+429,1000*stockVal r true+999,1000*stockVal r false+433,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r true+66,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r true+433,1000*stockVal r false+770,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+932,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+824,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r false+560,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+433,1000*stockVal r false+175,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r true+560,1000*stockVal r true+829,1000*stockVal r true+999,1000*stockVal r false+437,1000*stockVal r false+274,1000*stockVal r false+66,1000*stockVal r true+924,1000*stockVal r true+999,1000*stockVal r true+933,1000*stockVal r false+175,1000*stockVal r true+560,1000*stockVal r true+429,1000*stockVal r true+999,1000*stockVal r true+433,175]=_
  simp only [pack_false,he,oddSum]
  omega
theorem pal_divides0 (r:Nat) : M2 r∣num (palWord r 0) := by
  rw [pal_eval]
  have h:=eval_cong r (pack r (palSlices 0)++[175])
  rw [pal_even0,pal_odd0] at h
  have he:23*X r-16+X r*(16*X r-23)=16*M2 r := by
    unfold M2
    rw [Nat.mul_sub,Nat.mul_sub,Nat.pow_two]
    have hx:=x_large r
    have hm:X r*(16*X r)=16*(X r*X r) := by ac_rfl
    rw [hm,Nat.mul_comm (X r) 23]
    have hp:=Nat.mul_le_mul_left (16*X r) (show 1≤X r by omega)
    have hq:=Nat.mul_le_mul_left (X r) (show 23≤16*X r by omega)
    rw [Nat.mul_one] at hp
    have hh:16*X r*X r=16*(X r*X r) := by ac_rfl
    rw [hh] at hp
    have hh':X r*(16*X r)=16*(X r*X r) := by ac_rfl
    rw [hh',Nat.mul_comm (X r) 23] at hq
    omega
  rw [he] at h
  exact cg_dvd (cg_trans h ⟨0,16,by simp⟩)
theorem pal_divides (r m:Nat) : M2 r∣num (palWord r m) := by
  obtain ⟨q,hq⟩:=pal_divides0 r
  have h:Cong (M2 r) (num (palWord r 0)) 0 := by
    refine ⟨0,q,?_⟩
    rw [hq]
    simp [Nat.mul_comm]
  exact cg_dvd (cg_trans (eval_m_cong_zero r m) h)
#print axioms pal_shared_step
#print axioms pal_safe
#print axioms pal_width_gain
#print axioms pal_connected
#print axioms pal_divides


open Fusion196.CorridorRankRepick.Elastic

def qPre : List Int := [-66,171,-66,-267,-836,-333,-660,-333,-593,-509,242,61,242,-373,-528,-439,-352,-439,-285,-615,649,-445,649,121,-122,55,54,55,121,-121,55,55]
def qPost : List Int := [55,121,-121,55,-45,55,21,-121,-539,50,-539,-384,-714,-450,-638,-450,-572,-626,-132,-456,-132,-894,-406,-960,-330,-960,-264,-1136,176,-566,176,0]
def qMotif : List Int := [55,121,-121,55,55]
def qWord (m:Nat) := qPre++(treps qMotif (2*m)++qPost)

def zShift (n:Nat) (xs:List Int) : List Int := List.replicate n 0++xs
def slicePoly (xs:List Slice) := zAdd (zConst xs) (0::zFlag xs)
def pPre := slicePoly palPre
def pChunk := slicePoly (motif++motif)
def pPost := slicePoly (palPost++[(false,175)])
def qChunk := qMotif++qMotif
def pFlux := zAdd (zAdd pPre (zShift 32 pChunk)) (zNeg (zShift 10 pPre))
def qFlux := zAdd (zAdd qPre (zShift 32 qChunk)) (zNeg (zShift 10 qPre))
def pBase := zAdd pPre (zShift 32 pPost)
def qBase := qPre++qPost

theorem zEval_append (x:Int) (xs ys:List Int) :
    zEval x (xs++ys)=zEval x xs+x^xs.length*zEval x ys := by
  induction xs with
  | nil=>simp [zEval]
  | cons a xs ih=>
    simp only [List.cons_append,zEval,ih,List.length_cons,Int.pow_succ,Int.mul_add]
    ac_rfl
theorem zEval_shiftN (x:Int) (n:Nat) (xs:List Int) :
    zEval x (zShift n xs)=x^n*zEval x xs := by
  induction n with
  | zero=>simp [zShift,zEval]
  | succ n ih=>
    change zEval x (0::zShift n xs)=_
    rw [zEval_shift,ih,Int.pow_succ]
    ac_rfl
theorem zEval_zero_tail (x:Int) (xs:List Int) :
    zEval x (xs++[0])=zEval x xs := by simp [zEval_append,zEval]

theorem base_poly_eq : pBase=zAdd (zShift 2 qBase) (zNeg qBase) := by decide +kernel
theorem flux_poly_eq : pFlux++[0]=zAdd (zShift 2 qFlux) (zNeg qFlux) := by decide +kernel

theorem zFactor (x:Int) (p q:List Int) (h:p=zAdd (zShift 2 q) (zNeg q)) :
    zEval x p=(x*x-1)*zEval x q := by
  rw [h,zEval_add,zEval_shiftN,zEval_neg,Int.sub_mul,Int.one_mul,Int.sub_eq_add_neg]
  have h2:x^2=x*x := by rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul]
  rw [h2]
theorem base_factor (x:Int) : zEval x pBase=(x*x-1)*zEval x qBase :=
  zFactor x _ _ base_poly_eq
theorem flux_factor (x:Int) : zEval x pFlux=(x*x-1)*zEval x qFlux := by
  have h:=zFactor x _ _ flux_poly_eq
  rwa [zEval_zero_tail] at h

theorem cast_ev_list (r:Nat) (xs:List Nat) :
    (ev (X r) xs:Int)=zEval (X r) (xs.map Int.ofNat) := by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>
    change ((a+X r*ev (X r) xs:Nat):Int)=_
    rw [Int.ofNat_add,Int.ofNat_mul,ih]
    rfl

theorem slice_poly_eval (r:Nat) (xs:List Slice) :
    zEval (X r) (slicePoly xs)=(ev (X r) (pack r xs):Int) := by
  rw [slicePoly,zEval_add,zEval_shift,cast_evaluate]

theorem insertion_eval (x:Int) (a b c:List Int) :
    zEval x (a++(b++c))=
      zEval x a+x^a.length*zEval x b+
        x^b.length*(zEval x (a++c)-zEval x a) := by
  simp only [zEval_append]
  have he:zEval x a+x^a.length*zEval x c-zEval x a=x^a.length*zEval x c := by omega
  rw [he]
  simp only [Int.mul_add]
  ac_rfl

theorem pVal_base (r:Nat) : (num (palWord r 0):Int)=zEval (X r) pBase := by
  rw [pal_eval,pBase,zEval_add,zEval_shiftN,pPre,pPost,slice_poly_eval,slice_poly_eval]
  have h:pack r (palSlices 0)++[175]=pack r palPre++pack r (palPost++[(false,175)]) := by
    simp only [palSlices,body,Nat.mul_zero,treps,pack_append,List.append_assoc]
    rfl
  rw [h,ev_append,pack_pre_len,Int.ofNat_add,Int.ofNat_mul]
  have hp:((X r^32:Nat):Int)=(X r:Int)^32 := by
    simp only [Nat.pow_succ,Int.pow_succ,Int.ofNat_mul,Nat.pow_zero,Int.ofNat_eq_coe]
    rfl
  rw [hp]

theorem qVal_base (r:Nat) : zEval (X r) (qWord 0)=zEval (X r) qBase := rfl

theorem pVal_succ (r m:Nat) :
    (num (palWord r (m+1)):Int)=
     zEval (X r) pFlux+(X r:Int)^10*(num (palWord r m):Int) := by
  rw [pal_eval,pal_eval,cast_ev_list,cast_ev_list]
  let a:List Int := (pack r palPre).map Int.ofNat
  let b:List Int := (pack r (motif++motif)).map Int.ofNat
  let c:List Int := (pack r (body m)++pack r palPost++[175]).map Int.ofNat
  have he:(pack r (palSlices (m+1))++[175]).map Int.ofNat=a++(b++c) := by
    unfold a b c palSlices body
    rw [show 2*(m+1)=2+2*m by omega,treps_add]
    simp only [pack_append,List.map_append,List.append_assoc]
    rfl
  have hf:(pack r (palSlices m)++[175]).map Int.ofNat=a++c := by
    simp only [a,c,palSlices,pack_append,List.map_append,List.append_assoc]
  rw [he,hf,insertion_eval]
  have ha:a.length=32 := by simp [a,pack_pre_len]
  have hb:b.length=10 := by simp [b,pack,motif]
  rw [ha,hb,pFlux,zEval_add,zEval_add,zEval_shiftN,zEval_neg,zEval_shiftN]
  have hA:zEval (X r) pPre=zEval (X r) a := by
    rw [pPre,slice_poly_eval,cast_ev_list]
  have hB:zEval (X r) pChunk=zEval (X r) b := by
    rw [pChunk,slice_poly_eval,cast_ev_list]
  rw [hA,hB,Int.mul_sub,Int.sub_eq_add_neg]
  exact (show ∀ a b c d:Int,a+b+(c+d)=a+b+d+c from by omega) _ _ _ _

theorem qVal_succ (r m:Nat) :
    zEval (X r) (qWord (m+1))=
      zEval (X r) qFlux+(X r:Int)^10*zEval (X r) (qWord m) := by
  let c:List Int:=treps qMotif (2*m)++qPost
  have he:qWord (m+1)=qPre++(qChunk++c) := by
    unfold qWord qChunk c
    rw [show 2*(m+1)=2+2*m by omega,treps_add]
    rfl
  have hf:qWord m=qPre++c:=rfl
  rw [he,hf,insertion_eval]
  have ha:qPre.length=32 := rfl
  have hb:qChunk.length=10 := rfl
  rw [ha,hb,qFlux,zEval_add,zEval_add,zEval_shiftN,zEval_neg,zEval_shiftN,Int.mul_sub,Int.sub_eq_add_neg]
  exact (show ∀ a b c d:Int,a+b+(c+d)=a+b+d+c from by omega) _ _ _ _

theorem combine_flux (h f fq p q t:Int) (hp:p=h*q) (hf:f=h*fq) :
    f+t*p=h*(fq+t*q) := by
  rw [hp,hf,Int.mul_add]
  ac_rfl

theorem whole_quotient (r m:Nat) :
    (num (palWord r m):Int)=((X r:Int)*(X r:Int)-1)*zEval (X r) (qWord m) := by
  induction m with
  | zero=>rw [pVal_base,qVal_base,base_factor]
  | succ m ih=>
    rw [pVal_succ,qVal_succ]
    exact combine_flux _ _ _ _ _ _ ih (flux_factor _)
#print axioms whole_quotient

end Fusion196.CorridorRankRepick.Elastic.Periodic