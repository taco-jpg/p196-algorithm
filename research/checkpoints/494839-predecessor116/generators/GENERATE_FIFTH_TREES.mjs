export default function generateFifthTrees(data){
 const node=xs=>{if(!xs.length)return ".empty";const i=Math.floor(xs.length/2);return `(.node ${node(xs.slice(0,i))} [${xs[i].join(",")}] ${node(xs.slice(i+1))})`;};
 let s=`import P196.W20ScalarT240.PrefixTreeMembership
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal45TwelveFourteenFifthTrees
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def targetDepth (s : Nat) : Nat := if s≤48 then 4 else if s≤52 then 3 else 2

def targetGuard (s : Nat) (q : List Nat) : Bool :=
  decide (headDigit q∈headDomain s) &&
  decide (q.take (targetDepth s)∈Terminal53.terminalDomain s) &&
  (if s=53 then decide (q.getD 2 0≠6 ∧
    (q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain) else true)

`;
 for(let phase=45;phase<=53;phase++){
  s+=`def tree${phase} (d : Fin 19) : PrefixTree :=\n  match d.val with\n`;
  for(let X=0;X<19;X++){const r=data.records.find(r=>r.X===X&&r.phase===phase);s+=`  | ${X} => ${node(r.rows)}\n`;}
  s+=`  | _ => .empty\ndef at${phase} (d : Fin 19) : List (List Nat) := members (tree${phase} d)\n\n`;
 }
 s+=`theorem seedCover : ∀ d : Fin 19,
    contains [4,5,12,14,d.val] (tree45 d)=true := by
  decide +kernel

`;
 for(let phase=45;phase<53;phase++)s+=`theorem step${phase} : ∀ d : Fin 19,
    treeStepClaim ${phase} (at${phase} d) (tree${phase+1} d) (targetGuard ${phase+1}) := by
  unfold treeStepClaim
  decide +kernel

`;
 s+=`theorem finalProfile : ∀ d : Fin 19,
    (at53 d).all (fun q => decide (
      9≤d.val ∧ d.val≤18 ∧
      (q.getD 1 0=14 ↔ d.val=13 ∨ d.val=18) ∧
      (q.getD 1 0,q.getD 2 0)∈
        [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)] ∧
      (d.val=9 → q.getD 2 0∈[2,4,5]) ∧
      (d.val=15 → q.getD 2 0∈[2,5,7])))=true := by
  decide +kernel

#print axioms seedCover
`;
 for(let phase=45;phase<53;phase++)s+=`#print axioms step${phase}\n`;
 return s+`#print axioms finalProfile\nend W20ScalarT240.Terminal45TwelveFourteenFifthTrees\n`;
};
