return (() => {
  const seed = 9900093n;
  const reverse = n => BigInt(n.toString().split("").reverse().join(""));
  const digits = n => n.toString().split("").reverse().map(Number);
  const columns = ds => ds.map((v,i)=>v+ds[ds.length-1-i]);
  const carries = q => { const c=[0]; for(const a of q)c.push(Math.floor((a+c[c.length-1])/10)); return c; };
  const low = x => x<=4 || (9<=x && x<=14);
  const weight = x => x%10+Math.floor(x/10);
  const ninePartner = x => x<=5 || (9<=x && x<=14) || x===18;
  const pair = (x,y) => (x===9&&ninePartner(y))||(y===9&&ninePartner(x))||
    (x!==9&&y!==9&&low(weight(x)+weight(y)));
  const guard = (a,l,h) => (a===9&&1<=l+h)||(a!==9&&2*(a%10)+l+h<=9);
  const values=[seed];
  for(let i=0;i<3;i++)values.push(values[i]+reverse(values[i]));
  const rows=values.map(n=>{const ds=digits(n),q=columns(ds),c=carries(q);
    return {value:n.toString(),digits_lsf:ds,width:ds.length,columns:q,carries:c,palindrome:reverse(n)===n};});
  const q=rows[0].columns,W=q.length,cq=rows[0].carries,r=rows[1].columns,cr=rows[1].carries;
  const sourceCoefficients=Array.from({length:W+1},(_,i)=>
    i===0||i===W?q[0]%10+1:
    (q[i]+Math.floor((q[i-1]+cq[i-1])/10))%10+
    (q[i-1]+Math.floor((q[i]+cq[W-1-i])/10))%10);
  const guards=sourceCoefficients.map((a,i)=>({i,a,left:cr[i],right:cr[W-i],holds:guard(a,cr[i],cr[W-i])}));
  const pairs=q.slice(1).map((y,k)=>({i:k+1,x:q[k],y,holds:pair(q[k],y)}));
  return {
    schema:"single-word-generic-weakening-test-v1",
    scope:"One deterministic arbitrary-seed computation; not a search, not an actual196 orbit attachment, and not a Lean result.",
    tested_false_generic_claim:"Every canonical arbitrary seed with carry clock1/0/0 and complete SourceGuard is impossible.",
    actual196_assumption_removed:true,
    rows,sourceCoefficients,guards,pairs,
    checks:{
      exact_prefix:q[0]===12&&q[1]===18&&q[2]===0,
      sourceCoefficient_matches_actual_overflow:sourceCoefficients.every((x,i)=>x===r[i]),
      full_SourceGuard:guards.every(x=>x.holds),
      full_AllowedPair:pairs.every(x=>x.holds),
      head10to13:10<=q[0]&&q[0]<=13,
      carry_clock100:rows.slice(0,3).map(x=>x.carries[x.width]).join(",")==="1,0,0",
      first_relative_palindrome_at3:rows.slice(0,3).every(x=>!x.palindrome)&&rows[3].palindrome,
      final_pre_palindrome_word_all_low:rows[2].columns.every(x=>x<=9)
    },
    qualification:"The accepted actual [12,18,v<2] theorem is precisely what forbids embedding this selected prefix into orbit196. No original196 first-hit counterexample is asserted."
  };
})();