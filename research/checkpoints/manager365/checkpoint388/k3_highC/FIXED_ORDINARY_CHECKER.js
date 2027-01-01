(function verifyFixedOrdinaryWindow(input){
  const checks=[],rows=[];const check=(name,ok)=>{checks.push({name,ok});if(!ok)throw Error("Fixed ordinary check failed: "+name);};
  const digits=n=>n.toString().split("").reverse().map(Number);
  const rev=n=>BigInt(n.toString().split("").reverse().join(""));
  const pal=n=>n.toString()===n.toString().split("").reverse().join("");
  for(let j=0;j<input.values.length;j++){
    const n=BigInt(input.values[j]),ds=digits(n);
    check("row"+j+":positive",n>0n);
    check("row"+j+":canonical_width",ds.length===input.widths[j]&&ds.at(-1)!==0&&ds.every(x=>0<=x&&x<=9));
    check("row"+j+":local_palindrome_status",pal(n)===(j===7));
    const row={index:j,value:n.toString(),width:ds.length,palindrome:pal(n)};
    if(j<7){
      const next=n+rev(n),q=ds.map((d,i)=>d+ds[ds.length-1-i]),expected=input.rows[j].coefficients;
      check("row"+j+":ordinary_next",next===BigInt(input.values[j+1]));
      check("row"+j+":complete_folded_coefficients",JSON.stringify(q)===JSON.stringify(expected));
      let v=0n,p=1n;for(const x of q){v+=BigInt(x)*p;p*=10n;}
      check("row"+j+":full_coefficient_value",v===next);
      let c=0;const carries=[0];for(const x of q){c=Math.floor((x+c)/10);carries.push(c);}
      check("row"+j+":terminal_carry",c===input.terminal_carries[j]);
      row.coefficients=q;row.carries=carries;row.next=next.toString();
    }
    rows.push(row);
  }
  check("B_high",input.rows[4].coefficients[2]===11);
  check("C_high",input.rows[5].coefficients[5]===11);
  check("D_entirely_low",input.rows[6].coefficients.every(x=>x<=9));
  return{schema:"MANAGER390_FIXED_ORDINARY_REPLAY_V1",status:"DATA_ONLY_NO_LEAN",source:input.source,total:checks.length,passed:checks.filter(x=>x.ok).length,checks,rows,scope:"One frozen eight-integer window; exact ordinary reverse-and-add, all seven complete coefficient words, canonical widths, terminal carries, high B/C and low D, and local first palindrome. No search, all-ReturnRows verdict, seed196 occurrence, Lean compilation or native admission."};
})
