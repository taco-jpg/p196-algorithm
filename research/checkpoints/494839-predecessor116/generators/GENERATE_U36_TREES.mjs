export default function(data){const original=function(data){
  const labels=[7,8,9,10,17,18];
  const list=q=>"["+q.join(",")+"]";
  const tree=qs=>{if(qs.length===0)return ".empty";const m=Math.floor(qs.length/2);return `(.node ${tree(qs.slice(0,m))} ${list(qs[m])} ${tree(qs.slice(m+1))})`;};
  let text=`import P196.W20ScalarT240.Terminal31N12GoodLateTrees
import P196.W20ScalarT240.Terminal53CarryDomain

namespace W20ScalarT240.Terminal36N12ZeroEighthTrees
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

def label (d : Fin 6) : Nat := [7,8,9,10,17,18].getD d.val 0

def targetDepth (s : Nat) : Nat :=
  if s≤48 then 4 else if s≤52 then 3 else 2

def targetGuard (s : Nat) (q : List Nat) : Bool :=
  decide (headDigit q∈headDomain s) &&
  (if s<45 then true else decide (q.take (targetDepth s)∈Terminal53.terminalDomain s)) &&
  (if s=45 then decide (q.take 4=[4,5,12,14]) else true) &&
  (if s=53 then decide (q.getD 2 0≠6) else true)

`;
  for(let s=36;s<=53;s++){
    text+=`def tree${s} (d : Fin 6) : PrefixTree :=\n  match d.val with\n`;
    for(let i=0;i<labels.length;i++)text+=`  | ${i} => ${tree(data.records.find(r=>r.U===labels[i]&&r.phase===s).rows)}\n`;
    text+=`  | _ => .empty\ndef at${s} (d : Fin 6) : List (List Nat) := members (tree${s} d)\n\n`;
  }
  text+=`theorem savedSourceCover :
    Terminal31N12GoodLateTrees.at36.all (fun q => decide (
      q.getD 5 0=15 → q.getD 6 0=0 →
      ∃ d : Fin 6, q=[13,17,3,1,15,15,0,label d]))=true := by
  decide +kernel

theorem seedCover : ∀ d : Fin 6,
    contains [13,17,3,1,15,15,0,label d] (tree36 d)=true := by
  decide +kernel

`;
  for(let s=36;s<53;s++)text+=`theorem step${s} : ∀ d : Fin 6,
    treeStepClaim ${s} (at${s} d) (tree${s+1} d) (targetGuard ${s+1}) := by
  decide +kernel

`;
  text+=`theorem finalProfile : ∀ d : Fin 6,
    (at53 d).all (fun q => decide (
      label d∈[7,8,17] ∧
      (label d=7 → q.getD 1 0=10) ∧
      ((q.getD 1 0,q.getD 2 0)∈Terminal53CarryDomain.pairDomain →
        (q.getD 1 0,q.getD 2 0)∈
          [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)])))=true := by
  decide +kernel

#print axioms savedSourceCover
#print axioms seedCover
`;
  for(let s=36;s<53;s++)text+=`#print axioms step${s}\n`;
  text+=`#print axioms finalProfile\nend W20ScalarT240.Terminal36N12ZeroEighthTrees\n`;return text;
};return original(data).replace(/(theorem step\d+ :[\s\S]*?:= by\n)/g,"$1  unfold treeStepClaim\n");};
