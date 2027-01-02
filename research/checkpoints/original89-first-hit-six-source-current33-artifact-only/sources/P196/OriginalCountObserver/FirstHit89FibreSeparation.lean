import P196.OriginalCountObserver.FirstHit89InverseCertificate
import P196.OriginalCountObserver.WeightedPrefixComputation

/-!
Exact finite replay of four already-saved words. The saved local numbers are
lookup addresses. Actual outer keys compare complete decoded child layers;
no injectivity or closure of the saved bank is assumed.
-/
namespace P196.OriginalCountObserver.FirstHit89FibreSeparation

open Agent107.FoldedTransducer Agent107.FoldedDFA
open P196.OriginalForwardImage
open P196.OriginalCountObserver.CorrelatedPredecessors
open P196.OriginalCountObserver.CorrelatedPredecessorEquality
open P196.OriginalCountObserver.WeightedPrefixComputation
open P196.OriginalCountObserver.RawPrefixProjection
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89FibreCertificate (weakWords full_signature_implies_four)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

deriving instance DecidableEq for Node

private structure SavedRow where
  base : Nat
  pairs : List (Nat × Nat)
  extras : List (Nat × Nat)

private def idx (n : Nat) : Fin BaseSize :=
  ⟨n % BaseSize, Nat.mod_lt _ (by decide)⟩

private def localIdx (n : Nat) : Fin 65 :=
  ⟨n % 65, Nat.mod_lt _ (by decide)⟩

private def physical : Nat → SmallState
  | 0 => ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,none,false⟩
  | 1 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨1,by decide⟩,false⟩
  | 2 => ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,none,true⟩
  | 3 => ⟨⟨0,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,none,true⟩
  | 4 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨0,by decide⟩,true⟩
  | 5 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨0,by decide⟩,true⟩
  | 6 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨1,by decide⟩,true⟩
  | 7 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨1,by decide⟩,true⟩
  | 8 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨2,by decide⟩,true⟩
  | 9 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨2,by decide⟩,true⟩
  | 10 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨3,by decide⟩,true⟩
  | 11 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨3,by decide⟩,true⟩
  | 12 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨4,by decide⟩,true⟩
  | 13 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨4,by decide⟩,true⟩
  | 14 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨5,by decide⟩,true⟩
  | 15 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨5,by decide⟩,true⟩
  | 16 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨6,by decide⟩,true⟩
  | 17 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨6,by decide⟩,true⟩
  | 18 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨7,by decide⟩,true⟩
  | 19 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨7,by decide⟩,true⟩
  | 20 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨8,by decide⟩,true⟩
  | 21 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨8,by decide⟩,true⟩
  | 22 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨9,by decide⟩,true⟩
  | 23 => ⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,none,true⟩
  | 24 => ⟨⟨0,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,none,true⟩
  | 25 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨0,by decide⟩,true⟩
  | 26 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨1,by decide⟩,true⟩
  | 27 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨1,by decide⟩,true⟩
  | 28 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨2,by decide⟩,true⟩
  | 29 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨2,by decide⟩,true⟩
  | 30 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨3,by decide⟩,true⟩
  | 31 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨3,by decide⟩,true⟩
  | 32 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨4,by decide⟩,true⟩
  | 33 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨4,by decide⟩,true⟩
  | 34 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨5,by decide⟩,true⟩
  | 35 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨5,by decide⟩,true⟩
  | 36 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨6,by decide⟩,true⟩
  | 37 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨6,by decide⟩,true⟩
  | 38 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨7,by decide⟩,true⟩
  | 39 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨7,by decide⟩,true⟩
  | 40 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨8,by decide⟩,true⟩
  | 41 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨8,by decide⟩,true⟩
  | 42 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨1,by decide⟩,some ⟨9,by decide⟩,true⟩
  | 43 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨0,by decide⟩,some ⟨9,by decide⟩,true⟩
  | 44 => ⟨⟨1,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,some ⟨0,by decide⟩,true⟩
  | 45 => ⟨⟨1,by decide⟩,⟨0,by decide⟩,⟨0,by decide⟩,some ⟨9,by decide⟩,true⟩
  | _ => initialZero

private def center (n : Nat) : Center :=
  if n = 0 then none else some ⟨(n-1)%10, Nat.mod_lt _ (by decide)⟩

private def decodeRow {P : Nat} (f : Nat → Fin P) (r : SavedRow) :
    List (Node BaseSize P) :=
  .echo (idx r.base) ::
    (r.pairs.map (fun p => .live (f p.2) (physical p.1)) ++
      r.extras.map (fun p => .done (f p.1) (center p.2)))

private def bank1 : List SavedRow := [
⟨0,[(0,0),(1,0)],[]⟩,
⟨17287327,[(2,13000951),(11,55860791),(12,55860791)],[]⟩,
⟨73003775,[(3,34431499)],[]⟩,
⟨17293684,[(2,81579202),(25,283010273),(26,283010273),(44,321589676)],[(55860791,1)]⟩,
⟨407295983,[(23,175865290)],[]⟩,
⟨415875416,[(3,171579544),(24,193009462)],[]⟩,
⟨17293684,[(2,8722132),(25,283000154),(26,283000154),(44,321616985)],[(283010273,1)]⟩,
⟨385860641,[(2,578717596)],[]⟩,
⟨398717468,[(3,595865002)],[]⟩,
⟨398743907,[(23,197296384),(24,690152290)],[]⟩,
⟨115860625,[(3,90151990)],[]⟩,
⟨364438694,[(23,180167554)],[]⟩,
⟨364446707,[(3,578724589),(24,621579163)],[]⟩,
⟨377296115,[(24,197289121)],[]⟩,
⟨377311256,[(2,600152692),(23,643009378)],[]⟩,
⟨364432154,[(2,1367287954)],[]⟩,
⟨377288981,[(3,1384430938)],[]⟩,
⟨407296082,[(24,707303476)],[]⟩,
⟨407289257,[(2,1362998995)],[]⟩,
⟨407295791,[(23,175867570)],[]⟩,
⟨415867199,[(23,690152764)],[]⟩,
⟨415912943,[(2,698724040),(3,1418716603),(23,707300062)],[]⟩,
⟨415875224,[(3,1418731453),(24,193010257)],[]⟩,
⟨115867519,[(23,124454218)],[]⟩,
⟨407285681,[],[]⟩,
⟨407315387,[(23,175867864),(24,617294953)],[]⟩,
⟨407289251,[(2,1363009090)],[]⟩,
⟨115882963,[(2,471625654),(23,510194254)],[]⟩,
⟨407296085,[(24,707330785)],[]⟩,
⟨407289248,[(2,1362998974)],[]⟩,
⟨407285684,[],[]⟩,
⟨407285696,[],[]⟩,
⟨407296085,[(24,617299987)],[]⟩,
⟨407289254,[(2,1362998977)],[]⟩,
⟨415882652,[(2,698717194),(23,707311069)],[]⟩,
⟨415939670,[(2,698744812),(3,1418716618),(3,1418731468),(23,707320273),(24,193010239)],[]⟩,
⟨415902545,[(3,1418758792),(23,690145951),(24,193029841)],[]⟩,
⟨34431499,[(2,17287327),(19,73003775),(20,73003775)],[]⟩,
⟨98722141,[(2,17293684),(25,407295983),(26,407295983),(44,415875416)],[(73003775,1)]⟩,
⟨98722474,[(3,17293684),(5,398717468),(5,398743907),(6,398717468),(6,398743907),(27,385860641),(28,385860641)],[(407295983,6),(415875416,6)]⟩,
⟨98726140,[(7,377288981),(7,377296115),(7,377311256),(8,377288981),(8,377296115),(8,377311256),(24,115860625),(29,364432154),(29,364438694),(29,364446707),(30,364432154),(30,364438694),(30,364446707)],[(385860641,2),(398717468,2),(398743907,2)]⟩,
⟨98725606,[(24,115867519),(25,407285681),(25,407289251),(25,407289257),(25,407295791),(25,407296082),(25,407315387),(26,407285681),(26,407289251),(26,407289257),(26,407295791),(26,407296082),(26,407315387),(44,415867199),(44,415875224),(44,415912943)],[(364432154,1),(364438694,1),(364446707,1),(377288981,1),(377296115,1),(377311256,1)]⟩,
⟨98725606,[(24,115882963),(25,407285684),(25,407285696),(25,407289248),(25,407289254),(25,407296085),(26,407285684),(26,407285696),(26,407289248),(26,407289254),(26,407296085),(44,415882652),(44,415902545),(44,415939670)],[(407285681,1),(407289251,1),(407289257,1),(407295791,1),(407296082,1),(407315387,1)]⟩,
⟨98723542,[(3,81579868),(13,330146108),(13,330172547),(14,330146108),(14,330172547),(35,304432151),(36,304432151)],[(283010273,8),(321589676,8)]⟩,
⟨98726140,[(7,377288981),(7,377296115),(7,377311256),(8,377288981),(8,377296115),(8,377311256),(24,115860625),(29,364432154),(29,364438694),(29,364446707),(30,364432154),(30,364438694),(30,364446707)],[(304432151,2),(330146108,2),(330172547,2)]⟩,
⟨13000951,[(2,8857765),(7,47289299),(8,47289299)],[]⟩,
⟨55860791,[(3,26287984)],[]⟩,
⟨81579202,[(2,8718799),(25,283010180),(26,283010180),(44,321589616)],[(47289299,1)]⟩,
⟨283010273,[(23,176866120)],[]⟩,
⟨321589676,[(3,171580078),(24,193009996)],[]⟩,
⟨81579868,[(2,8719132),(7,47289662),(7,47315804),(8,47289662),(8,47315804),(29,291574841),(30,291574841)],[(283010180,2)]⟩,
⟨304432151,[(2,587289016)],[]⟩,
⟨330146108,[(3,604436422)],[]⟩,
⟨330172547,[(23,205867804),(24,647295190)],[]⟩,
⟨115860625,[(3,90148723)],[]⟩,
⟨115867519,[(23,124450357)],[]⟩,
⟨115882963,[(2,471617932),(23,510164257)],[]⟩,
⟨17294386,[(3,8722465),(9,51575183),(9,51601622),(10,51575183),(10,51601622),(31,295860956),(32,295860956)],[(283010273,7),(321589676,7)]⟩,
⟨98726674,[(11,325860473),(11,325867607),(11,325882748),(12,325860473),(12,325867607),(12,325882748),(24,115867723),(33,300146516),(33,300153023),(33,300161069),(34,300146516),(34,300153023),(34,300161069)],[(51575183,3),(51601622,3),(295860956,3)]⟩,
⟨98725606,[(24,115867519),(25,407285702),(25,407289239),(25,407289245),(25,407295779),(25,407296070),(25,407315375),(26,407285702),(26,407289239),(26,407289245),(26,407295779),(26,407296070),(26,407315375),(44,415867220),(44,415875212),(44,415912931)],[(300146516,1),(300153023,1),(300161069,1),(325860473,1),(325867607,1),(325882748,1)]⟩,
⟨98725606,[(24,115882963),(25,407285675),(25,407285696),(25,407289260),(25,407289266),(25,407296097),(26,407285675),(26,407285696),(26,407289260),(26,407289266),(26,407296097),(44,415882664),(44,415902557),(44,415939682)],[(407285702,1),(407289239,1),(407289245,1),(407295779,1),(407296070,1),(407315375,1)]⟩,
⟨17293720,[(3,8722132),(5,43003691),(5,43030130),(6,43003691),(6,43030130),(27,287289464),(28,287289464)],[(283010273,6),(321589676,6)]⟩,
⟨98728990,[(15,64432142),(15,64439276),(15,64454417),(16,64432142),(16,64439276),(16,64454417),(24,115860862),(37,308717915),(37,308724455),(37,308732468),(38,308717915),(38,308724455),(38,308732468)],[(43003691,4),(43030130,4),(287289464,4)]⟩,
⟨98725606,[(24,115867519),(25,407285690),(25,407289260),(25,407289266),(25,407295800),(25,407296091),(25,407315396),(26,407285690),(26,407289260),(26,407289266),(26,407295800),(26,407296091),(26,407315396),(44,415867208),(44,415875233),(44,415912952)],[(64432142,1),(64439276,1),(64454417,1),(308717915,1),(308724455,1),(308732468,1)]⟩,
⟨98725606,[(24,115882963),(25,407285675),(25,407285687),(25,407289239),(25,407289245),(25,407296076),(26,407285675),(26,407285687),(26,407289239),(26,407289245),(26,407296076),(44,415882643),(44,415902536),(44,415939661)],[(407285690,1),(407289260,1),(407289266,1),(407295800,1),(407296091,1),(407315396,1)]⟩]

private def row1 (i : Nat) : SavedRow := bank1.getD i ⟨0,[],[]⟩

private def bank2 : List SavedRow := [
⟨0,[(0,0),(1,0)],[]⟩,
⟨34431499,[(2,1),(19,2),(20,2)],[]⟩,
⟨98722141,[(2,3),(25,4),(26,4),(44,5)],[(2,1)]⟩,
⟨98722474,[(3,6),(5,8),(5,9),(6,8),(6,9),(27,7),(28,7)],[(4,6),(5,6)]⟩,
⟨98726140,[(7,13),(7,14),(7,16),(8,13),(8,14),(8,16),(24,10),(29,11),(29,12),(29,15),(30,11),(30,12),(30,15)],[(7,2),(8,2),(9,2)]⟩,
⟨98725606,[(24,23),(25,17),(25,18),(25,19),(25,24),(25,25),(25,26),(26,17),(26,18),(26,19),(26,24),(26,25),(26,26),(44,20),(44,21),(44,22)],[(11,1),(12,1),(13,1),(14,1),(15,1),(16,1)]⟩,
⟨98725606,[(24,27),(25,28),(25,29),(25,30),(25,31),(25,32),(25,33),(26,28),(26,29),(26,30),(26,31),(26,32),(26,33),(44,34),(44,35),(44,36)],[(17,1),(18,1),(19,1),(24,1),(25,1),(26,1)]⟩,
⟨17287327,[(2,45),(11,46),(12,46)],[]⟩,
⟨17293684,[(2,47),(25,48),(26,48),(44,49)],[(46,1)]⟩,
⟨98723542,[(3,50),(13,52),(13,53),(14,52),(14,53),(35,51),(36,51)],[(48,8),(49,8)]⟩,
⟨98726140,[(7,13),(7,14),(7,16),(8,13),(8,14),(8,16),(24,54),(29,11),(29,12),(29,15),(30,11),(30,12),(30,15)],[(51,2),(52,2),(53,2)]⟩,
⟨98725606,[(24,55),(25,17),(25,18),(25,19),(25,24),(25,25),(25,26),(26,17),(26,18),(26,19),(26,24),(26,25),(26,26),(44,20),(44,21),(44,22)],[(11,1),(12,1),(13,1),(14,1),(15,1),(16,1)]⟩,
⟨98725606,[(24,56),(25,28),(25,29),(25,30),(25,31),(25,32),(25,33),(26,28),(26,29),(26,30),(26,31),(26,32),(26,33),(44,34),(44,35),(44,36)],[(17,1),(18,1),(19,1),(24,1),(25,1),(26,1)]⟩]

private def row2 (i : Nat) : SavedRow := bank2.getD i ⟨0,[],[]⟩

private def innerLayer (i : Nat) : List (Node BaseSize BaseSize) := decodeRow idx (row1 i)

private def outerLayer (i : Nat) : List (Node BaseSize 65) := decodeRow localIdx (row2 i)

private def cacheRows : List (List Nat) := [
[0,0,45,0,1,0,0,0,37,0,0,0,0,46,0,0,0,2,0],
[0,0,0,0,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[4,0,0,0,0,0,0,0,0,5,0,0,0,0,0,0,0,0,0],
[6,61,0,57,0,43,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,7,0,0,0,0,0,0,0,0,8,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,9,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,10,0,0,0,0,0,0,0],
[0,0,15,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0],
[0,0,11,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0],
[0,0,12,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,23,0,0,0,0,0,0,0,0],
[24,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[25,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[17,0,0,0,0,0,0,0,0,20,0,0,0,0,0,0,0,0,0],
[18,0,0,0,0,0,0,0,0,21,0,0,0,0,0,0,0,0,0],
[26,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[19,0,0,0,0,0,0,0,0,22,0,0,0,0,0,0,0,0,0],
[28,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[29,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[30,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,35,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,36,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,27,0,0,0,0,0,0,0,0,0],
[31,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[32,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[33,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,0,0,0],
[0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,40,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,44,0,0,0,0,0,0,0,0,0,0,0],
[0,0,41,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,47,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[48,0,0,0,0,0,0,0,0,49,0,0,0,0,0,0,0,0,0],
[0,0,50,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,51,0,0,0,0,0,0,0,0,52,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,53,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,54,0,0,0,0,0],
[0,0,15,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,0],
[0,0,11,0,0,0,0,0,0,0,0,13,0,0,0,0,0,0,0],
[0,0,12,0,0,0,0,0,0,0,0,14,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,55,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,56,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,58,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,59,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[60,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,62,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,63,0,0,0,0,0,0,0,0,0,0,0,0],
[64,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],
[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]]

private def cacheNext (i x : Nat) : Nat := (cacheRows.getD i []).getD x 0

private def cached : DFA 65 where
  positive := by decide
  step a q := localIdx (cacheNext a.val q)
  final _ _ := true

private def innerMoves_0 : List (Nat × Nat × Nat) := [(0,2,45),(0,4,1),(0,8,37),(0,13,46)]

private def innerMoves_1 : List (Nat × Nat × Nat) := [(0,17,2),(1,4,3),(2,0,4),(2,9,5)]

private def innerMoves_2 : List (Nat × Nat × Nat) := [(3,0,6),(3,1,61),(3,3,57),(3,5,43)]

private def innerMoves_3 : List (Nat × Nat × Nat) := [(4,1,7),(4,10,8),(5,10,9),(6,11,10)]

private def innerMoves_4 : List (Nat × Nat × Nat) := [(7,2,15),(7,11,16),(8,2,11),(8,11,13)]

private def innerMoves_5 : List (Nat × Nat × Nat) := [(9,2,12),(9,11,14),(10,10,23),(11,0,24)]

private def innerMoves_6 : List (Nat × Nat × Nat) := [(12,0,25),(13,0,17),(13,9,20),(14,0,18)]

private def innerMoves_7 : List (Nat × Nat × Nat) := [(14,9,21),(15,0,26),(16,0,19),(16,9,22)]

private def innerMoves_8 : List (Nat × Nat × Nat) := [(17,0,28),(18,0,29),(19,0,30),(20,9,34)]

private def innerMoves_9 : List (Nat × Nat × Nat) := [(21,9,35),(22,9,36),(23,9,27),(24,0,31)]

private def innerMoves_10 : List (Nat × Nat × Nat) := [(25,0,32),(26,0,33),(37,8,38),(38,1,39)]

private def innerMoves_11 : List (Nat × Nat × Nat) := [(39,3,40),(40,2,41),(41,0,42),(43,7,44)]

private def innerMoves_12 : List (Nat × Nat × Nat) := [(44,2,41),(45,2,47),(46,0,48),(46,9,49)]

private def innerMoves_13 : List (Nat × Nat × Nat) := [(47,2,50),(48,5,51),(48,14,52),(49,14,53)]

private def innerMoves_14 : List (Nat × Nat × Nat) := [(50,13,54),(51,2,15),(51,11,16),(52,2,11)]

private def innerMoves_15 : List (Nat × Nat × Nat) := [(52,11,13),(53,2,12),(53,11,14),(54,10,55)]

private def innerMoves_16 : List (Nat × Nat × Nat) := [(55,9,56),(57,7,58),(58,4,59),(59,0,60)]

private def innerMoves_17 : List (Nat × Nat × Nat) := [(61,7,62),(62,6,63),(63,0,64)]

private def innerMoves : List (Nat × Nat × Nat) :=
  innerMoves_0 ++ innerMoves_1 ++ innerMoves_2 ++ innerMoves_3 ++ innerMoves_4 ++ innerMoves_5 ++ innerMoves_6 ++ innerMoves_7 ++ innerMoves_8 ++ innerMoves_9 ++ innerMoves_10 ++ innerMoves_11 ++ innerMoves_12 ++ innerMoves_13 ++ innerMoves_14 ++ innerMoves_15 ++ innerMoves_16 ++ innerMoves_17

private def outerMoves_0 : List (Nat × Nat × Nat) := [(0,4,7),(0,8,1),(1,8,2),(2,1,3)]

private def outerMoves_1 : List (Nat × Nat × Nat) := [(3,3,4),(4,2,5),(5,0,6),(7,4,8)]

private def outerMoves_2 : List (Nat × Nat × Nat) := [(8,5,9),(9,7,10),(10,2,11),(11,0,12)]

private def outerMoves : List (Nat × Nat × Nat) :=
  outerMoves_0 ++ outerMoves_1 ++ outerMoves_2

private def sameMembers {α : Type} [DecidableEq α]
    (xs ys : List α) : Bool :=
  xs.all (fun x => decide (x ∈ ys)) &&
    ys.all (fun y => decide (y ∈ xs))

private theorem sameMembers_iff {α : Type} [DecidableEq α]
    (xs ys : List α) :
    sameMembers xs ys = true ↔ ∀ z, z ∈ xs ↔ z ∈ ys := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hxy, hyx⟩ z
    exact ⟨hxy z, hyx z⟩
  · intro h
    exact ⟨fun z hz => (h z).mp hz, fun z hz => (h z).mpr hz⟩

private def mapParent {B P Q : Nat} (f : Fin P → Fin Q) :
    Node B P → Node B Q
  | .echo a => .echo a
  | .live a s => .live (f a) s
  | .done a c => .done (f a) c

private theorem edge_map {B P Q : Nat}
    (A : DFA B) (M : DFA P) (J : DFA Q)
    (f : Fin P → Fin Q) (u : List (Node B P)) (o : Nat)
    (hstep : ∀ a s q t, Node.live a s ∈ u →
      Transition s.decode q t.decode →
      o = emit s.decode q t.decode.high →
      J.step (f a) q = f (M.step a q))
    {s t : Node B P} (hs : s ∈ u)
    (he : (machine A M).step s o t) :
    (machine A J).step (mapParent f s) o (mapParent f t) := by
  cases s with
  | echo a =>
    cases t with
    | echo b => exact he
    | live b t => exact False.elim he
    | done b c => exact False.elim he
  | live a s =>
    cases t with
    | echo b => exact False.elim he
    | live b t =>
      obtain ⟨q, hq, ho, hb⟩ := he
      refine ⟨q, hq, ho, ?_⟩
      change f b = J.step (f a) q
      rw [hb, hstep a s q t hs hq ho]
    | done b c =>
      obtain ⟨hb, ht, hx⟩ := he
      exact ⟨congrArg f hb, ht, hx⟩
  | done a c =>
    cases t <;> exact False.elim he

private theorem edge_unmap {B P Q : Nat}
    (A : DFA B) (M : DFA P) (J : DFA Q)
    (f : Fin P → Fin Q) (u : List (Node B P)) (o : Nat)
    (hstep : ∀ a s q t, Node.live a s ∈ u →
      Transition s.decode q t.decode →
      o = emit s.decode q t.decode.high →
      J.step (f a) q = f (M.step a q))
    {s : Node B P} (hs : s ∈ u) {t : Node B Q}
    (he : (machine A J).step (mapParent f s) o t) :
    ∃ v : Node B P, (machine A M).step s o v ∧ mapParent f v = t := by
  cases s with
  | echo a =>
    cases t with
    | echo b => exact ⟨.echo b, he, rfl⟩
    | live b t => exact False.elim he
    | done b c => exact False.elim he
  | live a s =>
    cases t with
    | echo b => exact False.elim he
    | live b t =>
      obtain ⟨q, hq, ho, hb⟩ := he
      refine ⟨.live (M.step a q) t, ⟨q, hq, ho, rfl⟩, ?_⟩
      change Node.live (f (M.step a q)) t = Node.live b t
      exact congrArg (fun z => Node.live z t)
        ((hstep a s q t hs hq ho).symm.trans hb.symm)
    | done b c =>
      obtain ⟨hb, ht, hx⟩ := he
      refine ⟨.done a c, ⟨rfl, ht, hx⟩, ?_⟩
      exact congrArg (fun z => Node.done z c) hb.symm
  | done a c =>
    cases t <;> exact False.elim he

private theorem layerStep_map {B P Q : Nat}
    (A : DFA B) (M : DFA P) (J : DFA Q)
    (f : Fin P → Fin Q) (u v : List (Node B P)) (o : Nat)
    (hm : LayerStep A M u o v)
    (hstep : ∀ a s q t, Node.live a s ∈ u →
      Transition s.decode q t.decode →
      o = emit s.decode q t.decode.high →
      J.step (f a) q = f (M.step a q)) :
    LayerStep A J (u.map (mapParent f)) o (v.map (mapParent f)) := by
  intro t
  constructor
  · intro ht
    obtain ⟨b, hb, hbt⟩ := List.mem_map.mp ht
    obtain ⟨a, ha, hab⟩ := (hm b).mp hb
    refine ⟨mapParent f a, List.mem_map.mpr ⟨a, ha, rfl⟩, ?_⟩
    rw [← hbt]
    exact edge_map A M J f u o hstep ha hab
  · rintro ⟨a, ha, hat⟩
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
    rw [← hba] at hat
    obtain ⟨c, hbc, hct⟩ := edge_unmap A M J f u o hstep hb hat
    exact List.mem_map.mpr ⟨c, (hm c).mpr ⟨b, hb, hbc⟩, hct⟩

private def WalkCheck (moves : List (Nat × Nat × Nat))
    (i : Nat) (xs js : List Nat) (last : Nat) : Bool :=
  match xs, js with
  | [], [] => decide (i = last)
  | a :: xs, j :: js =>
      decide ((i, a, j) ∈ moves) && WalkCheck moves j xs js last
  | _, _ => false

private theorem walk_sound {B P : Nat} (A : DFA B) (M : DFA P)
    (layers : Nat → List (Node B P))
    (moves : List (Nat × Nat × Nat))
    (hmove : ∀ e ∈ moves,
      LayerStep A M (layers e.1) e.2.1 (layers e.2.2))
    (xs : List Nat) (i : Nat) (js : List Nat) (last : Nat)
    (h : WalkCheck moves i xs js last = true) :
    LayerRun A M (layers i) xs (layers last) := by
  induction xs generalizing i js with
  | nil =>
    cases js with
    | nil =>
      change decide (i = last) = true at h
      have hi : i = last := of_decide_eq_true h
      subst i
      exact LayerRun.nil _
    | cons j js => cases h
  | cons a xs ih =>
    cases js with
    | nil => cases h
    | cons j js =>
      change decide ((i, a, j) ∈ moves) &&
        WalkCheck moves j xs js last = true at h
      obtain ⟨hm, ht⟩ := (Bool.and_eq_true _ _).mp h
      exact LayerRun.cons (hmove (i, a, j) (of_decide_eq_true hm))
        (ih j js ht)

private structure WordTrace where
  word : Word
  last : Nat
  path : List Nat

private theorem prefix_reached {B P : Nat}
    (A : DFA B) (M : DFA P) (w : Word)
    (u : List (Node B P))
    (h : PrefixCertificate A M w.pairs u) (s : Node B P) :
    s ∈ u ↔ reached A M w s :=
  (prefixCertificate_path A M w u h s).trans (reached_iff_path A M w s).symm

private def innerCheck (e : Nat × Nat × Nat) : Bool :=
  decide (e.2.2 ≠ 0) &&
    sameMembers (innerLayer e.2.2)
      (advance fullBase fullBase (innerLayer e.1) e.2.1)

private theorem inner_moves_checked_0 :
    innerMoves_0.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_1 :
    innerMoves_1.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_2 :
    innerMoves_2.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_3 :
    innerMoves_3.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_4 :
    innerMoves_4.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_5 :
    innerMoves_5.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_6 :
    innerMoves_6.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_7 :
    innerMoves_7.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_8 :
    innerMoves_8.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_9 :
    innerMoves_9.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_10 :
    innerMoves_10.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_11 :
    innerMoves_11.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_12 :
    innerMoves_12.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_13 :
    innerMoves_13.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_14 :
    innerMoves_14.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_15 :
    innerMoves_15.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_16 :
    innerMoves_16.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked_17 :
    innerMoves_17.all (innerCheck) = true := by
  decide +kernel

private theorem inner_moves_checked :
    innerMoves.all (innerCheck) = true := by
  simp only [innerMoves, List.all_append, inner_moves_checked_0, inner_moves_checked_1, inner_moves_checked_2, inner_moves_checked_3, inner_moves_checked_4, inner_moves_checked_5, inner_moves_checked_6, inner_moves_checked_7, inner_moves_checked_8, inner_moves_checked_9, inner_moves_checked_10, inner_moves_checked_11, inner_moves_checked_12, inner_moves_checked_13, inner_moves_checked_14, inner_moves_checked_15, inner_moves_checked_16, inner_moves_checked_17, Bool.true_and]

private theorem inner_step (e : Nat × Nat × Nat) (he : e ∈ innerMoves) :
    LayerStep fullBase fullBase (innerLayer e.1) e.2.1 (innerLayer e.2.2) := by
  have hc := (List.all_eq_true.mp inner_moves_checked) e he
  have hm := ((Bool.and_eq_true _ _).mp hc).2
  exact advance_exact fullBase fullBase _ _ _ ((sameMembers_iff _ _).mp hm)

private theorem inner_destination_nonzero (e : Nat × Nat × Nat)
    (he : e ∈ innerMoves) : e.2.2 ≠ 0 := by
  have hc := (List.all_eq_true.mp inner_moves_checked) e he
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hc).1

private abbrev InnerSize := (machine fullBase fullBase).maskStates.length

private noncomputable def child (i : Nat) : Fin InnerSize :=
  if i = 0 then (observer fullBase fullBase).start
  else (machine fullBase fullBase).encodeMask
    (layerMask fullBase fullBase (innerLayer i))

private theorem child_decoded (i : Nat) :
    (machine fullBase fullBase).decodeMask (child i) =
      layerMask fullBase fullBase (innerLayer i) := by
  by_cases hi : i = 0
  · subst i
    rw [child, if_pos rfl]
    exact initial_mask fullBase fullBase
  · rw [child, if_neg hi]
    exact (machine fullBase fullBase).decode_encodeMask _

private theorem child_step (i q j : Nat) (he : (i,q,j) ∈ innerMoves) :
    (observer fullBase fullBase).step (child i) q = child j := by
  have hj := inner_destination_nonzero (i,q,j) he
  have hs := observer_step_of_layer fullBase fullBase (child i)
    (innerLayer i) (innerLayer j) q (child_decoded i) (inner_step (i,q,j) he)
  simpa only [child, if_neg hj] using hs

private def compatibility (u : List (Node BaseSize 65)) (o : Nat) : Bool :=
  u.all (fun n =>
    match n with
    | .live a s =>
      (List.finRange 19).all (fun q =>
        (List.finRange 2).all (fun b =>
          if Transition s.decode q.val (nextSmall s q b).decode ∧
              o = emit s.decode q.val b.val
          then decide ((a.val, q.val, (cached.step a q.val).val) ∈ innerMoves)
          else true))
    | _ => true)

private theorem compatibility_sound
    (u : List (Node BaseSize 65)) (o : Nat)
    (hc : compatibility u o = true)
    (a : Fin 65) (s : SmallState) (q : Nat) (t : SmallState)
    (hs : Node.live a s ∈ u)
    (ht : Transition s.decode q t.decode)
    (ho : o = emit s.decode q t.decode.high) :
    (observer fullBase fullBase).step (child a.val) q =
      child (cached.step a q).val := by
  let qf : Fin 19 := ⟨q, by have hq := ht.1; omega⟩
  have hn : nextSmall s qf t.high = t := by
    apply smallState_decode_injective
    exact (nextSmall_decode s qf t.high).trans ht.2.2.2.2.symm
  have hu := (List.all_eq_true.mp hc) (.live a s) hs
  have hq := (List.all_eq_true.mp hu) qf (List.mem_ofFn.mpr ⟨qf, rfl⟩)
  have hb := (List.all_eq_true.mp hq) t.high
    (List.mem_ofFn.mpr ⟨t.high, rfl⟩)
  have htest : Transition s.decode qf.val (nextSmall s qf t.high).decode ∧
      o = emit s.decode qf.val t.high.val := by
    constructor
    · simpa only [hn] using ht
    · exact ho
  rw [if_pos htest] at hb
  exact child_step a.val q (cached.step a q).val (of_decide_eq_true hb)

private def outerCheck (e : Nat × Nat × Nat) : Bool :=
  sameMembers (outerLayer e.2.2)
      (advance fullBase cached (outerLayer e.1) e.2.1) &&
    compatibility (outerLayer e.1) e.2.1

private theorem outer_moves_checked_0 :
    outerMoves_0.all (outerCheck) = true := by
  decide +kernel

private theorem outer_moves_checked_1 :
    outerMoves_1.all (outerCheck) = true := by
  decide +kernel

private theorem outer_moves_checked_2 :
    outerMoves_2.all (outerCheck) = true := by
  decide +kernel

private theorem outer_moves_checked :
    outerMoves.all (outerCheck) = true := by
  simp only [outerMoves, List.all_append, outer_moves_checked_0, outer_moves_checked_1, outer_moves_checked_2, Bool.true_and]

private noncomputable def liftedLayer (i : Nat) : List (Node BaseSize InnerSize) :=
  (outerLayer i).map (mapParent (fun a => child a.val))

private theorem outer_step (e : Nat × Nat × Nat) (he : e ∈ outerMoves) :
    LayerStep fullBase (observer fullBase fullBase)
      (liftedLayer e.1) e.2.1 (liftedLayer e.2.2) := by
  have hc := (List.all_eq_true.mp outer_moves_checked) e he
  obtain ⟨hm, hs⟩ := (Bool.and_eq_true _ _).mp hc
  apply layerStep_map fullBase cached (observer fullBase fullBase)
    (fun a => child a.val) (outerLayer e.1) (outerLayer e.2.2) e.2.1
  · exact advance_exact fullBase cached _ _ _ ((sameMembers_iff _ _).mp hm)
  · exact compatibility_sound (outerLayer e.1) e.2.1 hs

private theorem initial_inner : InitialLayer fullBase fullBase (innerLayer 0) := by
  exact initialLayer_exact fullBase fullBase

private theorem initial_outer :
    InitialLayer fullBase (observer fullBase fullBase) (liftedLayer 0) := by
  exact initialLayer_exact fullBase (observer fullBase fullBase)

private theorem inner_certificate (r : WordTrace)
    (hc : WalkCheck innerMoves 0 r.word.pairs r.path r.last = true) :
    PrefixCertificate fullBase fullBase r.word.pairs (innerLayer r.last) :=
  ⟨innerLayer 0, initial_inner,
    walk_sound fullBase fullBase innerLayer innerMoves inner_step
      r.word.pairs 0 r.path r.last hc⟩

private theorem outer_certificate (r : WordTrace)
    (hc : WalkCheck outerMoves 0 r.word.pairs r.path r.last = true) :
    PrefixCertificate fullBase (observer fullBase fullBase)
      r.word.pairs (liftedLayer r.last) :=
  ⟨liftedLayer 0, initial_outer,
    walk_sound fullBase (observer fullBase fullBase) liftedLayer
      outerMoves outer_step r.word.pairs 0 r.path r.last hc⟩

private theorem decoded_child (i : Nat) :
    decodedLayer fullBase fullBase (child i) =
      (fun s => s ∈ innerLayer i) := by
  classical
  funext s
  apply propext
  constructor
  · rintro ⟨j, hj, hm⟩
    rw [child_decoded i] at hm
    have hs : (machine fullBase fullBase).stateAt j ∈ innerLayer i := by
      simpa only [layerMask, decide_eq_true_eq] using hm
    simpa only [hj] using hs
  · intro hs
    obtain ⟨j, hj⟩ := (machine fullBase fullBase).stateAt_surjective s
    refine ⟨j, hj, ?_⟩
    rw [child_decoded i]
    simpa only [layerMask, decide_eq_true_eq, hj] using hs

private theorem decoded_child_eq (i j : Nat) :
    decodedLayer fullBase fullBase (child i) =
        decodedLayer fullBase fullBase (child j) ↔
      sameMembers (innerLayer i) (innerLayer j) = true := by
  rw [decoded_child i, decoded_child j, sameMembers_iff]
  constructor
  · intro h s
    exact Iff.of_eq (congrFun h s)
  · intro h
    funext s
    exact propext (h s)

private def CodeEq : Node BaseSize 65 → Node BaseSize 65 → Prop
  | .echo a, .echo b => a = b
  | .live a s, .live b t =>
      s = t ∧ sameMembers (innerLayer a.val) (innerLayer b.val) = true
  | .done a c, .done b d =>
      c = d ∧ sameMembers (innerLayer a.val) (innerLayer b.val) = true
  | _, _ => False

private instance codeEqDecidable (a b : Node BaseSize 65) :
    Decidable (CodeEq a b) := by
  cases a <;> cases b <;> unfold CodeEq <;> infer_instance

private theorem key_eq_code (a b : Node BaseSize 65) :
    nodeKey (decodedLayer fullBase fullBase)
        (mapParent (fun j => child j.val) a) =
      nodeKey (decodedLayer fullBase fullBase)
        (mapParent (fun j => child j.val) b) ↔ CodeEq a b := by
  cases a <;> cases b <;>
    simp only [mapParent, nodeKey, CodeEq, KeyNode.echo.injEq,
      KeyNode.live.injEq, KeyNode.done.injEq, decoded_child_eq,
      and_comm, reduceCtorEq]

private def OuterSame (u v : List (Node BaseSize 65)) : Bool :=
  (u.all (fun a => v.any (fun b => decide (CodeEq a b)))) &&
    (v.all (fun b => u.any (fun a => decide (CodeEq b a))))

private theorem outerSame_of_keyed
    (v w : Word) (i j : Nat)
    (hv : PrefixCertificate fullBase (observer fullBase fullBase)
      v.pairs (liftedLayer i))
    (hw : PrefixCertificate fullBase (observer fullBase fullBase)
      w.pairs (liftedLayer j))
    (he : keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) v =
      keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) w) :
    OuterSame (outerLayer i) (outerLayer j) = true := by
  have hh := congrArg Prod.fst he
  have hsub : ∀ (x y : Word) (m n : Nat),
      PrefixCertificate fullBase (observer fullBase fullBase)
        x.pairs (liftedLayer m) →
      PrefixCertificate fullBase (observer fullBase fullBase)
        y.pairs (liftedLayer n) →
      (keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) x).1 =
      (keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) y).1 →
      (outerLayer m).all (fun a =>
        (outerLayer n).any (fun b => decide (CodeEq a b))) = true := by
    intro x y m n hx hy hxy
    apply List.all_eq_true.mpr
    intro a ha
    let sa := mapParent (fun z => child z.val) a
    have hsa : sa ∈ liftedLayer m :=
      List.mem_map.mpr ⟨a, ha, rfl⟩
    have hreach := (prefix_reached fullBase (observer fullBase fullBase)
      x (liftedLayer m) hx sa).mp hsa
    let k := nodeKey (decodedLayer fullBase fullBase) sa
    have hkx : (keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) x).1 k :=
      ⟨sa, hreach, rfl⟩
    have hky : (keyedPrefixObservation fullBase (observer fullBase fullBase)
        (decodedLayer fullBase fullBase) y).1 k :=
      Eq.mp (congrFun hxy k) hkx
    obtain ⟨sb, hrb, hkb⟩ := hky
    have hbmem := (prefix_reached fullBase (observer fullBase fullBase)
      y (liftedLayer n) hy sb).mpr hrb
    obtain ⟨b, hb, hbs⟩ := List.mem_map.mp hbmem
    apply List.any_eq_true.mpr
    refine ⟨b, hb, ?_⟩
    apply decide_eq_true
    apply (key_eq_code a b).mp
    change k = nodeKey (decodedLayer fullBase fullBase)
      (mapParent (fun z => child z.val) b)
    rw [hbs]
    exact hkb.symm
  exact (Bool.and_eq_true _ _).mpr
    ⟨hsub v w i j hv hw hh, hsub w v j i hw hv hh.symm⟩
private theorem sameMembers_of_prefix
    (v w : Word) (i j : Nat)
    (hv : PrefixCertificate fullBase fullBase v.pairs (innerLayer i))
    (hw : PrefixCertificate fullBase fullBase w.pairs (innerLayer j))
    (he : prefixObservation fullBase fullBase v =
      prefixObservation fullBase fullBase w) :
    sameMembers (innerLayer i) (innerLayer j) = true := by
  apply (sameMembers_iff _ _).mpr
  have hh := congrArg Prod.fst he
  intro s
  exact (prefixCertificate_path fullBase fullBase v (innerLayer i) hv s).trans
    ((Iff.of_eq (congrFun hh s)).trans
      (prefixCertificate_path fullBase fullBase w (innerLayer j) hw s).symm)

private def alias1 : Word := ⟨[4,4,5,7,2,0], some 0⟩
private def alias2 : Word := ⟨[4,4,3,7,4,0], some 0⟩
private def alias3 : Word := ⟨[4,4,1,7,6,0], some 0⟩

private theorem hitTarget_inner_certificate :
    PrefixCertificate fullBase fullBase hitTarget.pairs (innerLayer 42) := by
  exact inner_certificate ⟨hitTarget,42,[37,38,39,40,41,42]⟩ (by decide +kernel)

private theorem alias1_inner_certificate :
    PrefixCertificate fullBase fullBase alias1.pairs (innerLayer 42) := by
  exact inner_certificate ⟨alias1,42,[1,3,43,44,41,42]⟩ (by decide +kernel)

private theorem alias2_inner_certificate :
    PrefixCertificate fullBase fullBase alias2.pairs (innerLayer 60) := by
  exact inner_certificate ⟨alias2,60,[1,3,57,58,59,60]⟩ (by decide +kernel)

private theorem alias3_inner_certificate :
    PrefixCertificate fullBase fullBase alias3.pairs (innerLayer 64) := by
  exact inner_certificate ⟨alias3,64,[1,3,61,62,63,64]⟩ (by decide +kernel)

private theorem hitTarget_outer_certificate :
    PrefixCertificate fullBase (observer fullBase fullBase)
      hitTarget.pairs (liftedLayer 6) := by
  exact outer_certificate ⟨hitTarget,6,[1,2,3,4,5,6]⟩ (by decide +kernel)

private theorem alias1_outer_certificate :
    PrefixCertificate fullBase (observer fullBase fullBase)
      alias1.pairs (liftedLayer 12) := by
  exact outer_certificate ⟨alias1,12,[7,8,9,10,11,12]⟩ (by decide +kernel)

private theorem alias2_different : fullRawSignature alias2 ≠ fullRawSignature hitTarget := by
  intro he
  have hp : prefixObservation fullBase fullBase alias2 =
      prefixObservation fullBase fullBase hitTarget :=
    congrArg (fun z => z.2.2) (counted_carry_depth_one_projection alias2 hitTarget he)
  have hs := sameMembers_of_prefix alias2 hitTarget 60 42
    alias2_inner_certificate hitTarget_inner_certificate hp
  have hn : sameMembers (innerLayer 60) (innerLayer 42) ≠ true := by decide +kernel
  exact hn hs

private theorem alias3_different : fullRawSignature alias3 ≠ fullRawSignature hitTarget := by
  intro he
  have hp : prefixObservation fullBase fullBase alias3 =
      prefixObservation fullBase fullBase hitTarget :=
    congrArg (fun z => z.2.2) (counted_carry_depth_one_projection alias3 hitTarget he)
  have hs := sameMembers_of_prefix alias3 hitTarget 64 42
    alias3_inner_certificate hitTarget_inner_certificate hp
  have hn : sameMembers (innerLayer 64) (innerLayer 42) ≠ true := by decide +kernel
  exact hn hs

private theorem alias1_different : fullRawSignature alias1 ≠ fullRawSignature hitTarget := by
  intro he
  have hp : keyedPrefixObservation fullBase (observer fullBase fullBase)
      (decodedLayer fullBase fullBase) alias1 =
    keyedPrefixObservation fullBase (observer fullBase fullBase)
      (decodedLayer fullBase fullBase) hitTarget := congrArg (fun z => z.2.2) he
  have hs := outerSame_of_keyed alias1 hitTarget 12 6
    alias1_outer_certificate hitTarget_outer_certificate hp
  have hn : OuterSame (outerLayer 12) (outerLayer 6) ≠ true := by decide +kernel
  exact hn hs

theorem four_word_filter (w : Word) (hw : w ∈ weakWords)
    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget := by
  have hc : w = hitTarget ∨ w = alias1 ∨ w = alias2 ∨ w = alias3 := by
    simpa only [weakWords, alias1, alias2, alias3, List.mem_cons,
      List.not_mem_nil, or_false] using hw
  rcases hc with rfl | rfl | rfl | rfl
  · rfl
  · exact False.elim (alias1_different he)
  · exact False.elim (alias2_different he)
  · exact False.elim (alias3_different he)

theorem hit_target_full_fibre_singleton (w : Word)
    (hw : Agent104.DFASafety.FinitePrefixCertificate.Ready w)
    (he : fullRawSignature w = fullRawSignature hitTarget) : w = hitTarget :=
  four_word_filter w (full_signature_implies_four w hw he) he

#print axioms four_word_filter
#print axioms hit_target_full_fibre_singleton

end P196.OriginalCountObserver.FirstHit89FibreSeparation

/-!
A first-hit counterexample for an arbitrary seed, namely 89.
The endpoint is original Bad, has a genuine shared ten-step history and
five non-Bad predecessors, and has a singleton complete signature fibre.
No statement about the orbit of 196 is made.
-/
namespace P196.OriginalCountObserver.FirstHit89SingletonObstruction

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry (SafePredecessors)
open P196.OriginalCountObserver.FixedDepthTwoImageProjection
open P196.OriginalCountObserver.FirstHit89
open P196.OriginalCountObserver.FirstHit89FibreSeparation

set_option autoImplicit false
set_option Elab.async false

theorem first_hit_counterexample :
    Lychrel196.Palindrome (Lychrel196.orbit 89 24) ∧
    (∀ k : Nat, k < 24 → ¬ Lychrel196.Palindrome (Lychrel196.orbit 89 k)) ∧
    ModElevenHistory 10 hitTarget ∧ SafePredecessors 5 hitTarget ∧
    BadWord (width hitTarget) (columns hitTarget) ∧
    hitTarget.pairs.length = 6 ∧ hitTarget.center = some 0 ∧
    ∀ v : Word, Ready v →
      fullRawSignature v = fullRawSignature hitTarget → v = hitTarget := by
  exact ⟨first_palindrome_at_24.1, first_palindrome_at_24.2,
    hit_target_H10, hit_target_safe5, hit_target_bad,
    hit_target_shape.1, hit_target_shape.2.1,
    fun v hv he => hit_target_full_fibre_singleton v hv he⟩

/-- The very same endpoint, for every canonical representation of seed89. -/
theorem canonical_first_hit_counterexample
    (d q : Nat → Nat) (L : Nat)
    (hCan : Canonical 89 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) :
    let w := foldPrefix (iterPairs q L 23).1 (iterPairs q L 23).2
    ModElevenHistory 10 w ∧ SafePredecessors 5 w ∧
      BadWord (width w) (columns w) ∧
      ∀ v : Word, Ready v → fullRawSignature v = fullRawSignature w → v = w := by
  dsimp only
  rw [canonical_hit_target d q L hCan hRep]
  exact ⟨hit_target_H10, hit_target_safe5, hit_target_bad,
    fun v hv he => hit_target_full_fibre_singleton v hv he⟩

/-- H10 plus five safe predecessors and an H10-relative singleton fibre
does not imply safety for every original-ready word. -/
theorem not_safe_history_singleton_safety :
    ¬ (∀ w : Word, ModElevenHistory 10 w → SafePredecessors 5 w →
      (∀ v : Word, ModElevenHistory 10 v →
        fullRawSignature v = fullRawSignature w → v = w) →
      ¬ BadWord (width w) (columns w)) := by
  intro h
  apply h hitTarget hit_target_H10 hit_target_safe5
  · intro v hv he
    exact hit_target_full_fibre_singleton v (history_ready 10 v hv).1 he
  · exact hit_target_bad

#print axioms first_hit_counterexample
#print axioms canonical_first_hit_counterexample
#print axioms not_safe_history_singleton_safety

end P196.OriginalCountObserver.FirstHit89SingletonObstruction
