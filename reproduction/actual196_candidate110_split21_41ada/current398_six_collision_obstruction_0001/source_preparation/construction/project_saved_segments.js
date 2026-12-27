function buildSixCollisionSource(segments){
 const word=w=>"⟨["+w.pairs.join(", ")+"], "+(w.center===null?"none":"some "+w.center)+"⟩";
 const choices=(name,values,type)=>"def "+name+" (i : Fin 6) : "+type+" :=\n  match i.val with\n"+values.map((v,i)=>"  | "+(i===5?"_":i)+" => "+v).join("\n")+"\n";
 const state=(side,i)=>"M.run M.start ("+side+"Word "+i+").pairs";
 const eq=i=>state("accepted",i)+" = "+state("incoming",i);
 const neq=i=>state("accepted",i)+" ≠ "+state("incoming",i);
 const disj=Array.from({length:6},(_,i)=>neq(i)).join(" ∨\n      ");
 const orTerm=i=>{let t="h"+i;if(i<5)t="Or.inl "+t;for(let n=0;n<i;n++)t="Or.inr ("+t+")";return t;};
 const lastTerm=()=>{let t="LengthFive398Refinement0001.necessary_separation M hc hs\n"+ "              (final_accepted_side M hc hroot h0 h1 h2 h3 h4)";for(let n=0;n<5;n++)t="Or.inr ("+t+")";return t;};
 function split(i,indent){
  if(i===5)return indent+lastTerm();
  return indent+"if h"+i+" : "+eq(i)+" then\n"+split(i+1,indent+"  ")+"\n"+indent+"else "+orTerm(i);
 }
 const tails=segments.map(s=>"[\n"+s.tail.map(v=>"      "+word(v)).join(",\n")+"\n    ]");
 const header=`import P196.FoldedDFAMonitor.NativeRefinements.LengthFive398Refinement0001

/-!
# Six exact collision cuts for the rejected current398 batch9 witness

The literal words come from saved batch9 44511ab1, with 163 implication rows.
The six alias boundaries are not physical transitions. The new finite checks
below verify the six contiguous forward segments, totalling 157 rows, through
the existing canonical Core checkForwardChain predicate.

The final six-step negative certificate and last-pair separation theorem are
reused from LengthFive398Refinement0001, not copied or recomputed here.
That supplier and this source remain uncompiled; no accepted object is assumed.

Acceptance of rootWord is an explicit premise. The separate existing
TwentyStateLowerBound positive supplier can connect the original seed to this
word once its exact accepted object custody is available. This module does not
re-prove that seed chain and does not import its unavailable object.

The conclusion is a necessary disjunction for arbitrary Closed, Safe DFAs.
It asserts neither a successful invariant nor the impossibility of all DFAs.
-/
namespace Agent104.DFASafety.NativeRefinements.Current398SixCollisionObstruction0001
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def rootWord : Word := ${word(segments[0].start)}

`;
 const data=choices("acceptedWord",segments.map(s=>word(s.accepted)),"Word")+"\n"+
 choices("incomingWord",segments.map(s=>word(s.incoming)),"Word")+"\n"+
 choices("segmentStart",["rootWord",...Array.from({length:5},(_,i)=>"incomingWord "+i)],"Word")+"\n"+
 choices("segmentTail",tails,"List Word")+"\n";
 const proof=`/-- New canonical checks of the 157 physical rows before the last alias. -/
theorem forward_segments_checked :
    ∀ i : Fin 6, checkForwardChain (segmentStart i) (segmentTail i) = true := by
  decide +kernel

/-- Alias transfer preserves the optional center, and every segment ends at
the exact corresponding accepted side of the next collision. -/
theorem splice_layout_checked :
    (∀ i : Fin 6, (acceptedWord i).center = (incomingWord i).center) ∧
    (∀ i : Fin 6, acceptedWord i ∈ segmentStart i :: segmentTail i) := by
  constructor <;> decide +kernel

private theorem segment_accepted {N : Nat} (M : DFA N) (hc : Closed M)
    (i : Fin 6) (ha : M.accepts (segmentStart i)) :
    M.accepts (acceptedWord i) :=
  forwardChain_accepted M hc (segmentStart i) (segmentTail i)
    (forward_segments_checked i) ha (acceptedWord i) (splice_layout_checked.2 i)

private theorem alias_accepted {N : Nat} (M : DFA N) (i : Fin 6)
    (he : M.run M.start (acceptedWord i).pairs =
      M.run M.start (incomingWord i).pairs)
    (ha : M.accepts (acceptedWord i)) : M.accepts (incomingWord i) := by
  change M.final (M.run M.start (acceptedWord i).pairs) (acceptedWord i).center = true at ha
  change M.final (M.run M.start (incomingWord i).pairs) (incomingWord i).center = true
  rw [← he, ← (splice_layout_checked.1 i)]
  exact ha

private theorem final_accepted_side {N : Nat} (M : DFA N)
    (hc : Closed M) (hroot : M.accepts rootWord)
${Array.from({length:5},(_,i)=>"    (h"+i+" : "+eq(i)+")").join("\n")} :
    M.accepts (acceptedWord 5) := by
${Array.from({length:5},(_,i)=>"  have ha"+i+" := segment_accepted M hc "+i+" "+(i===0?"hroot":"hb"+(i-1))+"\n  have hb"+i+" := alias_accepted M "+i+" h"+i+" ha"+i).join("\n")}
  exact segment_accepted M hc 5 hb4

/-- Every closed safe DFA accepting the supplied positive root must separate
at least one exact pair from the six saved collision boundaries. -/
theorem root_word_requires_separation {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hroot : M.accepts rootWord) :
    ${disj} :=
${split(0,"  ")}

#print axioms forward_segments_checked
#print axioms splice_layout_checked
#print axioms root_word_requires_separation
end Agent104.DFASafety.NativeRefinements.Current398SixCollisionObstruction0001
`;
 return header+data+proof;
}
