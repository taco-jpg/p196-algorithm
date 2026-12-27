function buildFourNG(P,I){
 const parent=P.declaration(I.parent_source,"theorem actual196_older_third_nongrowing_predecessor");
 const parentAudit=P.declaration(I.parent_audit,"example");
 const originalTail=P.firstConj(parent.result).tail;
 const wMarker="                Canonical (orbit 196 (t-11)) w Q";
 const start=originalTail.lastIndexOf(wMarker);
 if(start<0||!originalTail.endsWith("fiveQuadruples)"))throw Error("W tail boundary");
 const oldW=originalTail.slice(start,-1).trim();
 const nextResult=`columnSum m N 1 = 11 →
                ∃ (x : Nat → Nat) (T : Nat),
                  Canonical (orbit 196 (t-12)) x T ∧ 12 ≤ T ∧
                  (∀ i, i < Q → nextColumns (columnSum x T) T i = columnSum w Q i) ∧
                  wordPrefix (columnSum x T) 6 ∈
                    SevenColumn.prefixPredecessors (wordPrefix (columnSum w Q) 6) ∧
                  wordPrefix (columnSum x T) 6 ∉
                    OlderThirdFourNongrowthHistoryCuts.sixCutRoots ∧
                  wordPrefix (columnSum x T) 5 ∉
                    OlderThirdFourNongrowthHistoryCuts.fiveCutRoots ∧
                  (wordPrefix (columnSum w Q) 6, wordPrefix (columnSum x T) 6) ∈
                    remainingPairs ∧
                  carry (columnSum x T) T = 1 ∧ Q = T+1 ∧
                  [carry (columnSum x T) T, carry (columnSum w Q) Q,
                    carry (columnSum v R) R, carry (columnSum s P) P,
                    carry (columnSum m N) N] = [1,0,0,0,1] ∧
                  N = T+1 ∧ L = T+5`;
 const tail=originalTail.slice(0,start)+"                ("+oldW+") ∧\n                ("+nextResult+"))";
 const pairs=I.rows.flatMap(r=>r.remaining_after_both.map(x=>[r.W,x]));
 const word=w=>"["+w.join(",")+"]";
 const pairText="["+pairs.map(p=>"("+word(p[0])+","+word(p[1])+")").join(",")+"]";
 const prelude=`import P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor
import P196.Direct196Nongrowth.OlderThirdFourNongrowthHistoryCuts

/-!
SOURCE_ONLY_UNCOMPILED.
The entire actual24 W-predecessor parent and SAME J/K/M/S/V/W records are retained.
For the four M1=11 histories, the actual t-12 predecessor has one of28 correlated
W/X six-prefix pairs. It grows into SAME W; the five clocks X/W/V/S/M are10001.
Complete six- and five-prefix rank suppliers are reused without additional
public hypotheses. No claim of realizability or persistent cycling is made.
-/
namespace P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
open P196.Direct196Nongrowth
open P196.Direct196Nongrowth.ActualElevenOlderThirdSixPrefixHistory
open P196.Direct196Nongrowth.ActualElevenOlderThirdNineTail
open P196.Direct196Nongrowth.ActualElevenOlderThirdNongrowingPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def remainingPairs : List (Word × Word) := `+pairText+`

private theorem remaining_predecessors :
    fiveQuadruples.all (fun p =>
      (SevenColumn.prefixPredecessors p.2.2.2).all (fun x => decide
        (p.1[1]! = 11 →
          x ∉ OlderThirdFourNongrowthHistoryCuts.sixCutRoots →
          x.take 5 ∉ OlderThirdFourNongrowthHistoryCuts.fiveCutRoots →
          (p.2.2.2,x) ∈ remainingPairs))) = true := by
  decide

private theorem remaining_outer_ten :
    remainingPairs.all (fun p => decide (p.2[0]! = 10)) = true := by
  decide

`;
 const name="actual196_older_third_four_nongrowing_history";
 const groups=parent.groups.map(g=>"    "+g).join("\n");
 const result="("+parent.result+") "+tail;
 const source=prelude+"theorem "+name+"\n"+groups+" :\n    "+result+" := by\n"+I.proof+
 "\n#print axioms "+name+"\nend P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\n";
 function definitionText(s,n){const at=s.indexOf("def "+n+" "),q=s.indexOf(":=",at),a=s.indexOf("[",q);if(at<0||a<0)throw Error("definition "+n);let depth=0,b=a;for(;b<s.length;b++){if(s[b]==="[")depth++;if(s[b]==="]"&&!--depth){b++;break;}}return s.slice(a,b);}
 const parentAuditTail=P.firstConj(parentAudit.result).tail;
 const auditStart=parentAuditTail.lastIndexOf(wMarker);
 if(auditStart<0||!parentAuditTail.endsWith(")"))throw Error("Expanded W audit boundary");
 const oldAuditW=parentAuditTail.slice(auditStart,-1).trim();
 const auditNext=nextResult
   .replaceAll("OlderThirdFourNongrowthHistoryCuts.sixCutRoots",definitionText(I.dual_source,"sixCutRoots"))
   .replaceAll("OlderThirdFourNongrowthHistoryCuts.fiveCutRoots",definitionText(I.dual_source,"fiveCutRoots"))
   .replaceAll("remainingPairs",pairText);
 const auditTail=parentAuditTail.slice(0,auditStart)+"                ("+oldAuditW+") ∧\n                ("+auditNext+"))";
 const auditResult="("+parentAudit.result+") "+auditTail;
 const auditPrelude=prelude.slice(0,prelude.indexOf("def remainingPairs"));
 const audit="import P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\n"+
 auditPrelude.slice(auditPrelude.indexOf("open DecimalDigits"))+
 "open P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory\n\n"+
 "#check @P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory."+name+"\n"+
 "#print P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory."+name+"\n"+
 "#print axioms P196.Direct196Nongrowth.ActualElevenOlderThirdFourNongrowingHistory."+name+"\n\n"+
 "example\n"+groups+" :\n    "+auditResult+" := by\n  exact "+name+" "+parent.args.join(" ")+"\n";
 return {source,audit,pairs,oldW,oldAuditW,nextResult,auditNext,tail,auditTail,auditResult,parent_signature:parent,parent_audit_signature:parentAudit};
}