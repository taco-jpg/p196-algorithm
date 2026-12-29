function examineCoefficients(coefficients, steps = 11) {
  const K = coefficients.length;
  if (K < 1 || coefficients.some(x => !Number.isInteger(x) || x < 0 || x > 18)) throw Error("Invalid coefficients");
  for (let i = 0; i < K; i++) if (coefficients[i] !== coefficients[K-1-i]) throw Error("Not symmetric");
  const digits = Array(K).fill(0);
  for (let i = 0; i < Math.floor(K/2); i++) {
    const c = coefficients[i], high = i === 0 ? Math.max(1,c-9) : Math.max(0,c-9);
    const low = c-high;
    if (high > 9 || low < 0 || low > 9) throw Error("No selected canonical digit pair");
    digits[i] = low; digits[K-1-i] = high;
  }
  if (K % 2) { const c=coefficients[Math.floor(K/2)]; if(c%2) throw Error("Odd central coefficient"); digits[Math.floor(K/2)] = c/2; }
  if(digits[K-1]===0) throw Error("Leading zero");
  let n=0n, place=1n; for(const d of digits){n+=BigInt(d)*place;place*=10n;}
  const digitPairs=x=>{const ds=x.toString().split("").reverse().map(Number);return ds.map((d,i)=>d+ds[ds.length-1-i]);};
  const arithmeticStep=q=>{let c=0;const carry=[0], ds=[];for(const x of q){const s=x+c;ds.push(s%10);c=Math.floor(s/10);carry.push(c);}if(c)ds.push(c);return{row:ds.map((d,i)=>d+ds[ds.length-1-i]),carry,overflow:c};};
  const first=digitPairs(n);if(JSON.stringify(first)!==JSON.stringify(coefficients))throw Error("Construction mismatch");
  const rows=[],numbers=[],palindromes=[],transitions=[];
  let q=coefficients.slice();
  for(let t=0;t<=steps;t++){
    const s=n.toString();rows.push(q);numbers.push(s);palindromes.push(s===s.split("").reverse().join(""));
    if(t===steps)break;
    const ar=arithmeticStep(q);n+=BigInt(s.split("").reverse().join(""));
    const next=digitPairs(n);if(JSON.stringify(ar.row)!==JSON.stringify(next))throw Error("Independent row mismatch at "+t);
    transitions.push({index:t,width:q.length,next_width:next.length,overflow:ar.overflow,carry:ar.carry});
    q=next;
  }
  return {K,initial_integer:numbers[0],initial_digits_little_endian:digits,rows,numbers,palindromes,transitions,all_arithmetic_transitions_match_decimal_reverse_add:true};
}
