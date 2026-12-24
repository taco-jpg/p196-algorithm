import P196.Certificates.Returns.UniformTemplates.Oracle
import P196.Certificates.Graphs.BoundedTemplateGraph.States
import P196.Automata.RootLanguages.AdjacentTransferCounts.Walks

/-! Complete finite generation of every bounded template and every
bounded translation. Filtering uses the proved full-orthant tests. -/

namespace PaperUniformTemplates

open PaperFiniteArithmetic PaperInterfaceDictionary PaperBoundedTemplateGraph
open P196.Agent9.Ensemble P196.PaperAdjacentTransferCounts

theorem choices_const_length {α : Type} (r : Nat) (L : List α) :
    (choices r (fun _=>L)).length=L.length^r := by
  induction r with
  | zero => simp [choices]
  | succ r ih =>
    rw [choices,length_flatMap_map,ih,Nat.pow_succ]
    exact Nat.mul_comm _ _

abbrev TemplateCode (r : Nat) := (Fin r → Nat) × (Fin r → List Nat) × List Nat × List Nat

def encodeTemplate {r : Nat} (v : Template r) : TemplateCode r :=
  (v.letters,v.blocks,v.tail,v.center)
def decodeTemplate {r : Nat} (c : TemplateCode r) : Template r :=
  ⟨c.1,c.2.1,c.2.2.1,c.2.2.2⟩

theorem decode_encode_template {r : Nat} (v : Template r) : decodeTemplate (encodeTemplate v)=v := rfl
theorem encode_decode_template {r : Nat} (v : TemplateCode r) : encodeTemplate (decodeTemplate v)=v := rfl

theorem decodeTemplate_injective {r : Nat} (a b : TemplateCode r)
    (h : decodeTemplate a=decodeTemplate b) : a=b :=
  (encode_decode_template a).symm.trans ((congrArg encodeTemplate h).trans (encode_decode_template b))

def templateCodes (r B : Nat) : List (TemplateCode r) :=
  cart (choices r (fun _=>List.range 19))
    (cart (choices r (fun _=>boundedWords B)) (cart (boundedWords B) (boundedWords B)))

def templates (r B : Nat) : List (Template r) := (templateCodes r B).map decodeTemplate

def vertexCount (r B : Nat) : Nat := 19^r*(coreCount B)^(r+2)

theorem mem_templateCodes {r : Nat} (B : Nat) (v : Template r) :
    encodeTemplate v∈templateCodes r B ↔ v.Bounded B := by
  simp only [encodeTemplate,templateCodes,mem_cart,mem_choices,List.mem_range,
    mem_boundedWords_iff,Template.Bounded]
  constructor
  · rintro ⟨ha,hB,ht,hC⟩
    exact ⟨fun i=>by have hh:=ha i; omega,hB,ht.1,ht.2,hC⟩
  · rintro ⟨ha,hB,ht0,ht1,hC⟩
    exact ⟨fun i=>by have hh:=ha i; omega,hB,⟨ht0,ht1⟩,hC⟩

theorem mem_templates {r : Nat} (B : Nat) (v : Template r) :
    v∈templates r B ↔ v.Bounded B := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp h
    apply (mem_templateCodes B _).mp
    simpa only [encode_decode_template] using hx
  · intro h
    exact List.mem_map.mpr ⟨encodeTemplate v,(mem_templateCodes B v).mpr h,decode_encode_template v⟩

theorem templates_length (r B : Nat) : (templates r B).length=vertexCount r B := by
  simp only [templates,List.length_map,templateCodes,cart_length,choices_const_length,
    List.length_range,boundedWords_length,vertexCount,Nat.pow_succ]
  ac_rfl

theorem templates_nodup (r B : Nat) : (templates r B).Nodup := by
  have h : (templateCodes r B).Nodup :=
    cart_nodup _ _ (choices_nodup _ _ (fun _=>List.nodup_range))
      (cart_nodup _ _ (choices_nodup _ _ (fun _=>boundedWords_nodup B))
        (cart_nodup _ _ (boundedWords_nodup B) (boundedWords_nodup B)))
  exact List.Pairwise.map decodeTemplate
    (fun a b hn he=>hn (decodeTemplate_injective a b he)) h

def vertices (r B H : Nat) : List (Template r) :=
  (templates r B).filter (fun v=>decide (v.Valid B) && v.safeTest H)

theorem mem_vertices {r : Nat} (B H : Nat) (hH : 0<H) (v : Template r) :
    v∈vertices r B H ↔ v.Valid B ∧ v.Safe H := by
  rw [vertices,List.mem_filter,mem_templates,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨hb,hv,hs⟩
    exact ⟨hv,(v.safeTest_spec H B hH hb).mp hs⟩
  · rintro ⟨hv,hs⟩
    exact ⟨hv.1,hv,(v.safeTest_spec H B hH hv.1).mpr hs⟩

theorem vertices_nodup (r B H : Nat) : (vertices r B H).Nodup :=
  (templates_nodup r B).filter _

theorem vertices_bound (r B H : Nat) : (vertices r B H).length≤vertexCount r B := by
  rw [←templates_length]
  exact List.length_filter_le _ _

abbrev Edge (r : Nat) := Template r × Template r × (Fin r → Int)

def edgeCodes (r B H D : Nat) : List (Edge r) :=
  cart (vertices r B H) (cart (vertices r B H) (choices r (fun _=>intRange D)))

def edges (r B H D : Nat) : List (Edge r) :=
  (edgeCodes r B H D).filter (fun e=>Template.uniformTest H e.1 e.2.1 e.2.2)

def edgeCount (r B D : Nat) : Nat := (vertexCount r B)^2*(2*D+1)^r

theorem mem_edgeCodes {r : Nat} (B H D : Nat) (e : Edge r) :
    e∈edgeCodes r B H D ↔ e.1∈vertices r B H ∧ e.2.1∈vertices r B H ∧
      ∀ i,-(D:Int)≤e.2.2 i ∧ e.2.2 i≤(D:Int) := by
  cases e with
  | mk v rest =>
    cases rest with
    | mk w δ => simp only [edgeCodes,mem_cart,mem_choices,mem_intRange]

theorem mem_edges {r : Nat} (B H D : Nat) (hH : 0<H) (e : Edge r) :
    e∈edges r B H D ↔ e.1.Valid B ∧ e.1.Safe H ∧ e.2.1.Valid B ∧ e.2.1.Safe H ∧
      (∀ i,-(D:Int)≤e.2.2 i ∧ e.2.2 i≤(D:Int)) ∧ Template.Uniform H e.1 e.2.1 e.2.2 := by
  rw [edges,List.mem_filter,mem_edgeCodes,mem_vertices B H hH,mem_vertices B H hH]
  constructor
  · rintro ⟨⟨⟨hv,hvs⟩,⟨hw,hws⟩,hd⟩,he⟩
    exact ⟨hv,hvs,hw,hws,hd,(Template.uniformTest_spec H B hH _ _ hv.1 hw.1 _).mp he⟩
  · rintro ⟨hv,hvs,hw,hws,hd,he⟩
    exact ⟨⟨⟨hv,hvs⟩,⟨hw,hws⟩,hd⟩,(Template.uniformTest_spec H B hH _ _ hv.1 hw.1 _).mpr he⟩

theorem edgeCodes_nodup (r B H D : Nat) : (edgeCodes r B H D).Nodup :=
  cart_nodup _ _ (vertices_nodup r B H)
    (cart_nodup _ _ (vertices_nodup r B H) (choices_nodup _ _ (fun _=>intRange_nodup D)))

theorem edges_nodup (r B H D : Nat) : (edges r B H D).Nodup :=
  (edgeCodes_nodup r B H D).filter _

theorem edgeCodes_bound (r B H D : Nat) : (edgeCodes r B H D).length≤edgeCount r B D := by
  simp only [edgeCodes,cart_length,choices_const_length,intRange_length,edgeCount]
  have h:=vertices_bound r B H
  have hh:=Nat.mul_le_mul h h
  have hm:=Nat.mul_le_mul_right ((2*D+1)^r) hh
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using hm

theorem edges_bound (r B H D : Nat) : (edges r B H D).length≤edgeCount r B D :=
  Nat.le_trans (List.length_filter_le _ _) (edgeCodes_bound r B H D)

def graph (r B H D : Nat) : FiniteGraph (Template r) (Edge r) where
  vertices:=vertices r B H
  edges:=edges r B H D
  source:=fun e=>e.1
  target:=fun e=>e.2.1
  vertices_nodup:=vertices_nodup r B H
  edges_nodup:=edges_nodup r B H D
  edge_vertices:=by
    intro e he
    have hh:=(mem_edgeCodes B H D e).mp (List.mem_filter.mp he).1
    exact ⟨hh.1,hh.2.1⟩

theorem graph_exact {r : Nat} (B H D : Nat) (hH : 0<H) (v w : Template r)
    (δ : Fin r → Int) :
    (v,w,δ)∈(graph r B H D).edges ↔
      v.Valid B ∧ v.Safe H ∧ w.Valid B ∧ w.Safe H ∧
      (∀ i,-(D:Int)≤δ i ∧ δ i≤(D:Int)) ∧ Template.Uniform H v w δ :=
  mem_edges B H D hH (v,w,δ)

end PaperUniformTemplates
