export function verifySixAncestorWitness(inputs) {
  const {source:s,audit:a,exact,template:t,foundation:f}=inputs;
  const checks=[];
  const check=(category,id,pass,detail)=>{checks.push({category,id,pass:!!pass,...(detail===undefined?{}:{detail})});};
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
  const ns="P196.Actual196NongrowthAdjacency.SixAncestorSeventeenTerminatingWitness";
  const names=["explicit_ancestor_numeral_realizes_columns","explicit_six_predecessor_nine_step_window","explicit_numeric_first_palindrome_at_sixteen","six_predecessors_do_not_exclude_seventeen_forward_terminal"];
  function block(src,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m");
    const m=re.exec(src); if(!m)throw Error("declaration absent: "+name);
    const tail=src.slice(m.index);const n=/\n(?=(?:private )?(?:theorem|def) |#print axioms |end |\s*\/--)/.exec(tail);
    return n?tail.slice(0,n.index):tail;
  }
  function type(src,name) {
    const m=new RegExp("^theorem "+name+"\\b","m").exec(src);
    const start=m.index+m[0].length,end=src.indexOf(":= by",start);
    return src.slice(start,end);
  }
  check("static","foundation-only-import",eq([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  check("static","audit-module-import",a.startsWith("import "+ns+"\n"));
  check("static","namespace",s.includes("namespace "+ns+"\n")&&s.endsWith("end "+ns+"\n"));
  check("static","ordered-four-publics",eq([...s.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),names));
  check("static","no-proof-shortcuts",!/\b(?:sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(s));
  check("static","resource-options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(o=>s.includes("set_option "+o)&&a.includes("set_option "+o)));
  const prints=[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  const auditPrints=[...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("static","source-axiom-print-order",eq(prints,names.map(n=>ns+"."+n)));
  check("static","audit-axiom-print-order",eq(auditPrints,prints));
  const examples=[...a.matchAll(/^example([\s\S]*?)(?=^#print axioms )/gm)].map(m=>m[1]);
  check("static","four-expanded-examples",examples.length===4);
  const rawPublic={},rawAudit={},fullPublic={},fullAudit={},typeLengths={};
  names.forEach((n,i)=>{
    const fqn=ns+"."+n;const st=type(s,n);const at=examples[i].slice(0,examples[i].lastIndexOf(":= by"));
    rawPublic[fqn]=st;rawAudit[fqn]=at;fullPublic[fqn]=st.trim();fullAudit[fqn]=at.trim();
    check("static","full-type-"+n,st===at);
    check("static","zero-argument-audit-"+n,examples[i].slice(examples[i].lastIndexOf(":= by")).trim()===":= by\n  exact "+fqn);
  });
  const reused=["next_state_congr","advance","carry_of_state"];
  reused.forEach(n=>check("static","unchanged-helper-"+n,block(s,n)===block(t,n)));
  check("static","foundation-carry-definition",f.includes("def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10"));
  check("static","foundation-nextWidth-definition",f.includes("def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1"));
  check("static","foundation-step-definition",f.includes("def step (n : Nat) : Nat := n + reverse10 n"));
  check("static","foundation-palindrome-definition",f.includes("def Palindrome (n : Nat) : Prop := reverse10 n = n"));
  for(const n of ["carry_congr_upto","output_congr_upto","extended_congr_upto"])check("static","foundation-api-"+n,new RegExp("theorem "+n+"\\b").test(f));
  const rows=[...s.matchAll(/^private def row(\d+) : List Nat := (\[[^\n]+\])$/gm)].map(m=>({index:Number(m[1]),values:JSON.parse(m[2])}));
  check("static","sixteen-ordered-row-literals",eq(rows.map(r=>r.index),Array.from({length:16},(_,i)=>i)));
  const rr=rows.map(r=>r.values);check("static","json-row-identity",eq(rr,exact.rows));
  const digits=JSON.parse(/def initialDigits : Nat → Nat :=\n  asColumns (\[[^\n]+\])/.exec(s)[1]);
  check("static","json-digits-identity",eq(digits,exact.initialDigits));
  check("static","asColumns-default-zero",s.includes("fun i => xs.getD i 0"));
  check("static","initialColumns-row0",s.includes("def initialColumns : Nat → Nat := asColumns row0"));
  check("static","numeric-row-count",exact.numericRows.length===17);
  check("static","no-original196-attachment",exact.original196_attachment===false&&!/\borbit196\b/.test(s));
  const carry=q=>{const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;};
  const fold=q=>{const c=carry(q),out=q.map((x,i)=>(x+c[i])%10);if(c[q.length]!==0)out.push(c[q.length]);return out.map((x,i)=>x+out[out.length-1-i]);};
  const digitRow=n=>String(n).split("").reverse().map(Number);
  const folded=n=>{const d=digitRow(n);return d.map((x,i)=>x+d[d.length-1-i]);};
  const reverse=n=>BigInt(String(n).split("").reverse().join(""));
  const numbers=exact.numericRows.map(BigInt);
  check("finite","canonical-width",digits.length===27);
  check("finite","canonical-positive-leading-digit",digits[26]>0);
  check("finite","canonical-all-digits",digits.every(d=>0<=d&&d<=9));
  check("finite","canonical-value",digits.reduce((sum,x,i)=>sum+BigInt(x)*10n**BigInt(i),0n)===numbers[0]);
  check("finite","initial-folded-columns",eq(folded(numbers[0]),rr[0]));
  const widths=rr.map(r=>r.length);
  check("finite","exact-widths",eq(widths,[27,27,28,28,28,29,29,29,30,30,31,31,31,32,32,32]));
  rr.forEach((row,k)=>{
    check("finite","admissible-positive-"+k,row.length>0&&row[0]>0);
    row.forEach((x,i)=>check("finite","admissible-column-"+k+"-"+i,x<=18&&x===row[row.length-1-i]&&(i!==row.length-1-i||x%2===0)));
    check("finite","numeric-fold-"+k,eq(folded(numbers[k]),row));
    if(k<15){const actual=fold(row);check("finite","transition-width-"+k,actual.length===rr[k+1].length);check("finite","transition-all-coefficients-"+k,eq(actual,rr[k+1]));}
  });
  const clock=rr.slice(0,15).map(r=>carry(r)[r.length]);
  check("finite","complete-clock",eq(clock,[0,1,0,0,1,0,0,1,0,1,0,0,1,0,0])&&eq(clock,exact.clock));
  check("finite","incoming-six-clock",eq(clock.slice(0,6),[0,1,0,0,1,0]));
  check("finite","future-clock-010100100",eq(clock.slice(6),[0,1,0,1,0,0,1,0,0])&&eq(clock.slice(6),exact.future_clock));
  const heads=rr.slice(6,13).map(r=>r.slice(0,2));
  check("finite","seven-head-pairs",eq(heads,[[7,4],[14,8],[5,13],[11,7],[2,9],[5,9],[11,9]])&&eq(heads,exact.future_heads));
  check("finite","first-eleven-prefix",eq(rr[6].slice(0,11),[7,4,9,9,9,1,9,9,9,17,9])&&eq(rr[6].slice(0,11),exact.current_prefix));
  check("finite","same-row-six-width",rr[6].length===29&&exact.current_time===6&&exact.current_width===29);
  check("finite","terminal-width",rr[15].length===32&&exact.terminal_width===32&&exact.terminal_time===15);
  check("finite","terminal-all-low",rr[15].every(x=>x<=9)&&exact.terminal_all_low===true);
  check("finite","row-six-upper-sixth",carry(rr[6])[29-6]===1);
  check("finite","incoming-necessary-pair",rr[6][9]===17&&rr[6][10]===9);
  check("finite","numeric-ancestor",numbers[0]===609904499929090302480001000n&&exact.initialNumber===String(numbers[0]));
  check("finite","numeric-same-row-six",numbers[6]===42999050589417970409494100023n);
  check("static","no-global-search-completeness",exact.computational_search.spatial_state_limit_observation.global_completeness===false);
  exact.numericFoldChecks.forEach((r,k)=>check("finite","documented-fold-"+k,r.step===k&&r.fold_exact===true&&r.width===rr[k].length));
  numbers.forEach((n,k)=>{
    if(k<16)check("finite","numeric-reverse-add-"+k,n+reverse(n)===numbers[k+1]);
    check("finite","exact-first-palindrome-"+k,(reverse(n)===n)===(k===16));
    if(k<16)check("static","numeric-step-statement-"+k,s.includes("private theorem numeric_step"+k+" :\n    Lychrel196.step "+n+" = "+numbers[k+1]+" := by decide"));
    if(k===0)check("static","numeric-orbit-zero",s.includes("private theorem numeric_orbit0 : Lychrel196.orbit "+n+" 0 = "+n+" := rfl"));
    else {
      check("static","numeric-orbit-chain-"+k,s.includes("private theorem numeric_orbit"+k+" :\n    Lychrel196.orbit "+numbers[0]+" "+k+" = "+n+" := by\n  change Lychrel196.step (Lychrel196.orbit "+numbers[0]+" "+(k-1)+") = "+n+"\n  rw [numeric_orbit"+(k-1)+"]\n  exact numeric_step"+(k-1)));
    }
  });
  check("finite","first-palindrome-documentary",exact.firstPalindrome===16&&numbers[16]===88039903593259377395239530993088n);
  for(let k=0;k<15;k++){
    check("static","one-step-certificate-"+k,s.includes("private theorem step"+k+" :\n    nextWidth (asColumns row"+k+") row"+k+".length = row"+(k+1)+".length ∧\n      (∀ i : Fin row"+(k+1)+".length,\n        nextColumns (asColumns row"+k+") row"+k+".length i.val =\n          asColumns row"+(k+1)+" i.val) := by decide"));
    check("static","symbolic-advance-"+k,s.includes("have h"+(k+1)+" := advance initialColumns 27 "+k+" row"+k+" row"+(k+1)+" h"+k+" step"+k));
    check("static","full-width-carry-link-"+k,s.includes("(carry_of_state initialColumns 27 "+k+" row"+k+" h"+k+").trans (by decide)"));
  }
  check("static","counterexample-supplies-retained-hypotheses",s.includes("exact hall initialColumns 27 ha hprefix hupper hclock hheads hterminal"));
  check("static","counterexample-negates-no-terminal-claim",s.includes("¬ (∀ i, i < (iterPairs f L 15).1 → (iterPairs f L 15).2 i ≤ 9)) := by"));
  return {checks,static_checks:checks.filter(c=>c.category==="static").length,finite_diagnostic_checks:checks.filter(c=>c.category==="finite").length,checks_failed:checks.filter(c=>!c.pass),rawPublic,rawAudit,fullPublic,fullAudit,reused,rows:rr,widths,clock,heads,numericRows:exact.numericRows};
}
