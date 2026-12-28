"use strict";
function reviewNonGrowingEvenMiddleSeventeen436(P,U) {
 const o=[],add=(id,ok,evidence)=>o.push({id,status:ok?"PASS":"FAIL",evidence});
 const hash=s=>U.rawIdentity(U.utf8Encode(s,33554432));
 const eq=(x,y)=>x.bytes===y.bytes&&x.computed_git_blob===y.computed_git_blob&&x.sha256===y.sha256;
 try {
  const I=JSON.parse(P.author_packet.input.body),b=r=>I.pool[I.roles[r]].body;
  const s=b("source"),a=b("audit"),f=b("foundation"),v=JSON.parse(b("inverse"));
  add("01-author-packet-custody",Object.values(P.author_packet).every(w=>eq(hash(w.body),w.record))&&Object.entries(I.pool).every(([k,w])=>k===w.record.computed_git_blob&&eq(hash(w.body),w.record)),"Complete author packet and all six retained bodies.");
  add("02-exact-selection",I.roles.source==="cd882bd3c705ab39f5d9afc4b1695e6a5029b589"&&I.roles.audit==="fad24b0a7fb8fbddea77ec9d18a742d9c1ed4fa6","Whole-read exact selected pair.");
  add("03-foundation-only",JSON.stringify(s.split("\n").filter(x=>x.startsWith("import ")))===JSON.stringify(["import P196.Direct196Nongrowth.Foundation"])&&I.roles.foundation==="8a865176625283648a8a20dd2411ed77670eb0a2","One exact Foundation dependency.");
  const n="nongrowing_even_middle_seventeen",at=s.indexOf("theorem "+n),c=s.indexOf(" :\n",at),e=s.indexOf(" := by",c),ax=s.indexOf("\n#print axioms ",e);
  if(at<0||c<at||e<c||ax<e)throw Error("Public declaration boundaries");
  const args=s.slice(at+("theorem "+n).length,c),result=s.slice(c+3,e),proof=s.slice(e+7,ax);
  const expectedArgs="\n    (q : Nat→Nat) (N j : Nat)\n    (hq : Admissible N q) (hWidth : N=2*j+2)\n    (hZero : carry q N=0)\n    (hTarget : nextColumns q N j=17)";
  const expectedResult="    (q j=8 ∧ carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨\n    (q j=18 ∧ carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)";
  add("04-literal-full-seven",args===expectedArgs,"Seven ordered dependent inputs, no positive-j binder.");
  add("05-entire-two-row-result",result===expectedResult,"All coefficient and carry correlations in both rows.");
  add("06-index-helper",s.includes("private theorem middle_indices (N j : Nat) (hWidth : N=2*j+2) :\n    j<N ∧ N-j=j+2 ∧ N-1-j=j+1"),"Exact three index relations includej=0.");
  add("07-four-nat-scalar",s.includes("private theorem middle_seventeen_scalar (x c0 c1 c2 : Nat)")&&(s.match(/^private theorem /gm)||[]).length===2,"Two private helpers; scalar has exactly four Nat values.");
  add("08-scalar-recurrences",s.includes("(h1 : c1=(x+c0)/10) (h2 : c2=(x+c1)/10)")&&s.includes("(he : 17+10*(c1+c2)=2*x+c0+c1)"),"Actual two carry equations and normalized balance.");
  add("09-scalar-conclusions",s.includes("(x=8 ∧ c0=1 ∧ c1=0 ∧ c2=0) ∨\n    (x=18 ∧ c0=0 ∧ c1=1 ∧ c2=1)"),"Both complete four-value scalar cases.");
  add("10-symmetry-orientation",proof.includes("have hs := hq.2.2.2.1 j hj\n    rw [hMirror] at hs\n    exact hs.symm"),"q(j+1)=qj derived from the same admissible row.");
  add("11-carry-definition",f.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10")&&proof.includes("have hC1 : carry q (j+1)=(q j+carry q j)/10 := rfl"),"Literal first forward recurrence.");
  add("12-second-carry",proof.includes("change (q (j+1)+carry q (j+1))/10=_\n    rw [hSym]"),"The second recurrence uses the SAME symmetric coefficient.");
  const contract="theorem next_column_no_overflow (q : Nat → Nat) (L i : Nat)\n    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))\n    (hc : carry q L = 0)";
  add("13-foundation-equation-contract",f.includes(contract),"No positive-index requirement in the imported nongrowing equation.");
  add("14-exact-equation-call",proof.includes("next_column_no_overflow q N j hj hq.2.2.2.1 hZero"),"Ordered original Foundation operands.");
  add("15-exact-reflected-rewrite",proof.includes("rw [hTarget,hHigh,hMirror] at he"),"17 target withN-j=j+2 andN-1-j=j+1.");
  add("16-coefficient-bound",proof.includes("(hq.2.2.1 j hj)"),"x≤18 is supplied at the actual middle index.");
  add("17-carry-bound",proof.includes("(carry_bounded q N hq.2.2.1 j (Nat.le_of_lt hj))"),"c0≤1 uses the exact admissible range.");
  add("18-four-ordered-values",proof.includes("middle_seventeen_scalar (q j) (carry q j)\n    (carry q (j+1)) (carry q (j+2))")&&proof.includes("hC1 hC2 he"),"Actual four values and all scalar premises supplied.");
  add("19-public-assembly",!(/\bomega\b|\bunfold\b|\bsorry\b|\badmit\b/.test(proof)),"Public proof assembles the existing equation and small helper.");
  add("20-zero-boundary",!args.includes("1≤j")&&!args.includes("0<j")&&!proof.includes("odd_center"),"j=0 retained; no odd-center parity or extra guard.");
  const ex=a.indexOf("\nexample\n"),ac=a.indexOf(" :\n",ex),ae=a.indexOf(" :=\n",ac);
  if(ex<0||ac<ex||ae<ac)throw Error("Audit declaration boundaries");
  const auditArgs=a.slice(ex+"\nexample".length,ac),auditResult=a.slice(ac+3,ae);
  add("21-full-audit-type",auditArgs===args&&auditResult===result&&auditResult.startsWith("    (q j=8"),"Independent source/audit parser compares the complete nonempty full7 result.");
  add("22-audit-import-call",a.startsWith("import P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen\n")&&a.includes("nongrowing_even_middle_seventeen q N j hq hWidth hZero hTarget")&&(a.match(/^example/gm)||[]).length===1,"One full imported example, exact ordered seven arguments.");
  add("23-public-query",a.includes("#print axioms P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen.nongrowing_even_middle_seventeen")&&!/\bsorry\b|\badmit\b|\bnative_decide\b/.test(s),"Exact public axiom query, no admission syntax.");
  add("24-forward-inverse",v.pairs.length===2&&v.pairs.every(x=>{if(x.stages.length!==1)return false;const z=x.stages[0];return z.offset===0&&v.pool[x.before].body===""&&v.pool[z.remove].body===""&&v.pool[z.insert].body===v.pool[x.after].body&&eq(hash(v.pool[x.after].body),v.pool[x.after].record);}),"Both complete UTF8 creation stages insert the exact target at offset0.");
  add("25-reverse-inverse",v.pairs.every(x=>{const z=x.stages[0];return v.pool[x.after].body===v.pool[z.insert].body&&v.pool[z.remove].body===v.pool[x.before].body&&v.pool[x.before].body==="";}),"Removing each full inserted target recovers the exact empty before body.");
  add("26-author-history-retained",JSON.parse(P.author_packet.review.body).comparison.total===28&&I.preparation_history.length===2&&I.preparation_history.every(x=>x.status==="ABORTED_BEFORE_DISPATCH"),"Author28 and both pre-dispatch histories retained, never invoked.");
  add("27-independent-manual-boundary",P.manual_topics.length===13&&P.prior_independent_comparisons===0&&P.native===0&&P.author_comparison_replays===0,"Thirteen independent manual topics, no author/native replay.");
  return{schema:"p196-nongrowing-even-middle-seventeen-independent-result436-v1",status:o.every(x=>x.status==="PASS")?"PASS_INDEPENDENT_SOURCE_REVIEW_ONLY":"FAIL_INDEPENDENT_SOURCE_COMPARISON",observations:o,pass:o.filter(x=>x.status==="PASS").length,fail:o.filter(x=>x.status==="FAIL").length,complete:true,selected:P.selected,qualification:"Bounded source/API comparison with separate mathematical review; uncompiled."};
 }catch(e){return{schema:"p196-nongrowing-even-middle-seventeen-independent-result436-v1",status:"ERROR",observations:o,pass:o.filter(x=>x.status==="PASS").length,fail:o.filter(x=>x.status==="FAIL").length,complete:false,error:String(e?.stack||e),selected:P.selected};}
}
