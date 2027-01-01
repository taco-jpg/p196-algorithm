import MultiwallCutMacro
import MultiwallVariableRecharge

/-! SOURCE_ONLY / NOT COMPILED. Eight actual steps from four independent nine stocks.
One base loop cell at each cut was inserted to reuse the original Valid interface.
The center uses the original doubled coefficient. -/
namespace Fusion196.FourNineTimerAncestor
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (Phase)
open Fusion196.MultiwallCutMacro
open Fusion196.MultiwallVariableRecharge (SafePath SafeWord of_family)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def phases : List Phase := [
⟨":47546352703299<44571142554562034285750349311873667818451@9992129>:979<6547131459=B8277180>9456518145569>35499A735<95:999999499>2>9949:59<537A922089>18297339;290417268199676;93341601061624?999921879@29229A638685=950172281949>434818544<99230725364574:999999999",none,";D47546352703=::F4457114255456203428575034931187366781845<JMMM21=:SDMB:F65471314@:RL827718;HM4565181455A:H35?::K73@FM@DMMMMMM?::H=HMM?:D@:F53BKM220C:H182973>:E29041726819967AEM334160106162?IMMMM218B:J292=:K63868@GM501722819?:H43481854?FMM23072536457?ONNNNNNNNN",1⟩,
⟨"15;<9:9879735<92789<82567:99;82376:=<<537=<429?:9<=?99<968699<33<460AA29;9;84459?3=A:9>89854>9;;69959:;@4889>97?:882?6099999>>947749>>06?288:?7<428B469:;@:6=14;945898>9:B?==81=675761167786:5999<39?A69;;4<7>9;>>=93?51894:9:=>4977<99=98729<5379789:9<;5100000000",some 0,"00:NNNDD00000:DD00::D0000:NNND0000:NNND00:ND0::NNNNNNNNDD00:::D0:D00:ND::NND000::D:NNNND0000:NNND000::NND00::DD:ND00:D0::::::NDD000::ND0:D00:ND:D00:D0::NNND:D0:DD0000:NNNNNND0:D00000000000:D::::D::ND::ND:D:NNNNNDD:D0000:NNNND000:NNNDD00::D00000::NNND0000000000",0⟩,
⟨"2;36019A>B>6;495>A94A4:<?1003A46>=1865;6?75959;2068<0059=@=9947749<1??69303A88;9:87@209AB@:99043=BB;914=9@A989@;1A@5:=1999999999>>99991=:5@A1;@494A@9=914>1>639299:@BA902B<87A36=>:><22<>>@=0<999489;?>933:4@904::798:;2@B9102899B>?50079A>594;6>B>A91063;200000000",some 0,"0:D000::NNND:D00:NDD:D:NND000:D0:ND000:D:D000::D000:D00::NNDDD000::D:ND0000:D0:NND0:D0::NNNDDD00:NNNDD0:NNNDD::ND:ND:ND::::::::::NDDDDD:ND:ND:ND00:NNNDD0:D:D000:::NNNDD0:ND0:D0:NNNND0:NNNND:DDDD0::NNDD0:D:DD0:ND00:ND:NDD000:::NND000::ND00:D:NNNDD000:D000000000",0⟩,
⟨"527<039?:B9>29B;9?9:>:16;3007>9=973@<;2>:?:B;9250<A410;97>7999>>9944;;=B607>AA301A?<519?B>1991877BB393970>?9B9=34?=<174999999999999999471<=?43=9B9?>07939848=6B5991>B?915A5A?>7=7:2:5555::>7249999A93<99770:<91911?BA136=A9304A99A:;;00?9?9;B92>9B:?930<72500000000",some 0,"000:D0::NNNND::NNNNNNND0:D000:NNDD0:NND:NNNNNDD00:ND00:DD:D::::NDDD0:NNND00:NND00:NND0::NND000000:ND00000:NNNNND0:NND00000000000000000000:NND0:NNNNND0000000:D:D000:NNDD0:D:NND:D:D:D000:NND00:::::DD:DDD00:NDD000:NND00:NDD00:NNNNNND0:NNNNNDD:NNNNDD0:D00000000000",0⟩,
⟨":4?4179;2B0969A40<02:13=2700?9079?7=63692<2B395:15?92129@8@999999999348A=0?9@?703?<5;39;B93BB2@>?AA7B6B>19<0B0779;853>8BBBBBBBBBBBBBBB8>358;9770B0<91>B6B@8A6>@;BB39B;93;><?<9@6@060;::;129?499999>98499?>11593B23;B?36=7?9709?00@24311;0<04A9690B2;9714?4:00000000",some 0,";D?I41B:E=L09A:K4;F0=D1>G270;IM0B:IBG6369=F=L39@D1@IM21=:JCJMMMMMMMMM34CVG;TNUI70>TF@E>:PLM>WL=USTVKBLAWH<:F;L07B:E85>HCWWWWWWWWWWWWWWLCH35CEM77;L;FM<SLAWJCKASUPWL>:WEM>PSQTQNJAJ06;POOE1=:I?:::::HM8?::TH1159>L2>PWI3AGBIM7;:I0;J2431<E;F0?KM69;L=EM71?I?D00000000",1⟩,
⟨"15::58A14;99?@7<43323247697065:7A5=;:99?;55;<<>626;5<33<6??699999999=7<@<4667==7399875=1;8=<B;9<;>@?@??>6;23997>A1:=88=ABBBBBBBBBBBBBBA=88=:1A>79932;6>??@?@>;<9;B<=8;1=5789937==766232333<5:>999944B<>95;626><<;55;?99:;=5A7:56079674232334<7@?99;41A85::5100000000",none,"00:ND0:D0:NNNND:D0000000000000:D:D:NNNNNND0:NNND00:D:D0:D:ND:::::::::D:NND000:ND000000:D:D:NNNNNNNNNNNNND:D0000:ND:ND0:NNNNNNNNNNNNNNNNND0:ND:ND0000:D:NNNNNNNNNNNNND:D:D000000:ND00000000:D:NDDDDD0:NNDD:D00:NNND0:NNNNNND:D:D0000000000000:D:NNNND0:D0:ND0000000000",0⟩,
⟨"2;11;A>39300<=@49664648><B>0<;0@><74200<3;;3669=4=2<4774>;;>999999996@5>59<<?77?6BB@>;642B76B4064:><><<9>256BB?9?417AA7@BBBBBBBBBBBBBB@7AA714?9?BB652>9<<><>:4604B67B246;>@BB6?77?<<4646674<19999999A699<2=4=9663;;3<00247<>@0;<0>B<>84646694@=<00393>A;11;200000000",none,"0:D0:NND0000:NND0000000:NNND:ND:NND0000:D:ND00::D:D:D000:NNNDDDDDDDDD:D:D::NND0:D:NNNND00:D0:D000:NNNNNNND00:NNNND00:ND:NNNNNNNNNNNNNNND:ND00:NNNND00:NNNNNNND000:D0:D00:NNNND:D0:NND000000:D::::::::D:::D:D:DD00:ND:D0000:NND:ND:NNND0000000:NND0000:NND0:D000000000",0⟩,
⟨"52333@97B60158=9B<<8<8A96B92532=:5?840148337<=96:6649>>9944999999999><<8<956;??:>AB>:3=85@?=@90<91:6:66095:=AB<0;92???@=BBBBBBBBBBBBBB=@???29;0<BA=:59066:6:19<09@=?@58=3:>BA>:??;659<8<<>9449999999>>99466:69=<733841048?5:=23529B69A8<8<<B9=85106B79@3332500000000",none,"00000:DD:D0000:NNNND:D:DD:DD000:ND:D00000000:NDD:D00::NDDD0::::::::::NND:DD0:NNNNNNNND:D0:NNNDD:DD:D:D0000:NNNND:DD:NNNNNNNNNNNNNNNNNNNNNNND::D:NNNND0000:D:D::D::NNND0:D:NNNNNNNND0::D:NNDD0::::::::NDDD00:D::ND00000000:D:ND000::D::D:D:NNNND0000:D::D0000000000000",0⟩,
⟨":4667<9@@=02:A70B65B4B>9>@95:6571<:A8028@66?579>0=<99999999999999999965B49;=3<<2:@B:186A;=<8=924940>0=<0B;18@B52296;<<>8BBBBBBBBBBBBBB8><<;69225B@81;B0<=0>049429=8<=;A681:B@:2<<3=;94B569999999999999999<=0>975?66@8208A:<1756:59@>9>B4B56B07A:20=@@9<7664:00000000",none,";D466BQNUUG0=OK7;L6@L?WSNSJM@D657<QOK802CJ6AI5B:H;RFMMMMMMMMMMMMMMMMMM6@L?:PG>QF=OUWD18AVPRFCGM2494;H;RF;WE1CUL5229APQQHCWWWWWWWWWWWWWLCSQQE6922@WJ8<PL;QG;H0494=:GCQRPK68<OWUD=QF>REM?L5A::::::::::::::::QG;HM7@I6AJ820CVOF175AD@:USNSL?L5AL0BVD2;RUUNF766?D00000000",1⟩
]
def phase (t : Nat) : Phase := phases.getD t ⟨"",none,"",0⟩
def cuts : List Nat := [60,126,192,255]
def param (u h v z i : Nat) : Nat := if i=60 then u else if i=126 then h else if i=192 then v else if i=255 then z else 0
def row (t u h v z : Nat) : Word := word (phase t) (param u h v z) cuts

def Edge (t : Nat) : Prop := Valid (phase t) (phase (t+1)) cuts
instance (t : Nat) : Decidable (Edge t) := by unfold Edge; infer_instance
theorem edge_0 : Edge 0 := by decide +kernel
theorem edge_1 : Edge 1 := by decide +kernel
theorem edge_2 : Edge 2 := by decide +kernel
theorem edge_3 : Edge 3 := by decide +kernel
theorem edge_4 : Edge 4 := by decide +kernel
theorem edge_5 : Edge 5 := by decide +kernel
theorem edge_6 : Edge 6 := by decide +kernel
theorem edge_7 : Edge 7 := by decide +kernel
theorem finite_edge (t : Nat) (ht : t < 8) : Edge t := by
  by_cases h0:t=0
  · rw [h0]; exact edge_0
  by_cases h1:t=1
  · rw [h1]; exact edge_1
  by_cases h2:t=2
  · rw [h2]; exact edge_2
  by_cases h3:t=3
  · rw [h3]; exact edge_3
  by_cases h4:t=4
  · rw [h4]; exact edge_4
  by_cases h5:t=5
  · rw [h5]; exact edge_5
  by_cases h6:t=6
  · rw [h6]; exact edge_6
  by_cases h7:t=7
  · rw [h7]; exact edge_7
  omega

theorem step_at (t u h v z : Nat) (ht : t < 8) : CompleteStep (row t u h v z) (row (t+1) u h v z) :=
  step_of_valid _ _ _ _ (finite_edge t ht)

def SafePre (t : Nat) : Prop := (segment (phase t) 0 60).any (fun q=>decide (9<q ∧ q≠11))=true
instance (t : Nat) : Decidable (SafePre t) := by unfold SafePre; infer_instance
theorem pre_0 : SafePre 0 := by decide +kernel
theorem pre_1 : SafePre 1 := by decide +kernel
theorem pre_2 : SafePre 2 := by decide +kernel
theorem pre_3 : SafePre 3 := by decide +kernel
theorem pre_4 : SafePre 4 := by decide +kernel
theorem pre_5 : SafePre 5 := by decide +kernel
theorem pre_6 : SafePre 6 := by decide +kernel
theorem pre_7 : SafePre 7 := by decide +kernel
theorem pre_8 : SafePre 8 := by decide +kernel
theorem finite_safe (t : Nat) (ht : t ≤ 8) : SafePre t := by
  by_cases h0:t=0
  · rw [h0]; exact pre_0
  by_cases h1:t=1
  · rw [h1]; exact pre_1
  by_cases h2:t=2
  · rw [h2]; exact pre_2
  by_cases h3:t=3
  · rw [h3]; exact pre_3
  by_cases h4:t=4
  · rw [h4]; exact pre_4
  by_cases h5:t=5
  · rw [h5]; exact pre_5
  by_cases h6:t=6
  · rw [h6]; exact pre_6
  by_cases h7:t=7
  · rw [h7]; exact pre_7
  by_cases h8:t=8
  · rw [h8]; exact pre_8
  omega

theorem safe_at (t u h v z : Nat) (ht : t ≤ 8) : SafeWord (row t u h v z) := by
  obtain ⟨q,hq,hv⟩:=List.any_eq_true.mp (finite_safe t ht)
  have he : 9<q ∧ q≠11 := of_decide_eq_true hv
  refine ⟨q,?_,he⟩
  change q ∈ segment (phase t) 0 60 ++ List.replicate (param u h v z 60) (qAt (phase t) 60) ++ stretch (phase t) 60 (param u h v z) [126,192,255]
  simp only [List.mem_append]
  exact Or.inl (Or.inl hq)

theorem ancestor_path (u h v z : Nat) : SafePath 8 (row 0 u h v z) (row 8 u h v z) :=
  of_family (fun t=>row t u h v z) 8 (fun t ht=>step_at t u h v z ht) (fun t ht=>safe_at t u h v z ht)

#print axioms ancestor_path
end Fusion196.FourNineTimerAncestor
