function fixedNongrowingProfile(cfg){
 const {name,target,source,lows,fars}=cfg;
 const lines=[];
 const outList="["+target.join(",")+"]", srcList="["+source.join(",")+"]";
 lines.push(`private theorem ${name}\n    (q : Nat → Nat) (K u : Nat) (ad : Admissible K q)\n    (room : 5≤K) (ubit : u<2) (zero : carry q K=0)\n    (head : wordPrefix (nextColumns q K) 5=${outList}) :\n    wordPrefix q 5=${srcList} ∧`);
 for(let i=0;i<5;i++)lines.push(`    carry q ${i+1}=${lows[i]} ∧ carry q (K-${i+1})=${fars[i]} ∧`);
 lines.push(`    NoOverflow ${outList} (wordPrefix q 5) 0 0 := by`);
 function inverse(i,value,lo,hi,cell,indent){
  let r=[];
  const boundArgs=`(q ${i}) ${lo} ${hi} ${value}\n${indent}  (carry q ${i+1}) (carry q (K-${i+1})) ${cell}`;
  if(value===0&&lo===0&&hi===1){
   r.push(`${indent}exact reuseWTwoTen[ng_zero_one_zero] (q ${i})\n${indent}  (carry q ${i+1}) (carry q (K-${i+1})) ${cell}`);
  }else if(value===18&&lo===0&&hi===0){
   r.push(`${indent}exact reuseWTwoTen[ng_zero_zero_eighteen] (q ${i})\n${indent}  (carry q ${i+1}) (carry q (K-${i+1})) ${cell}`);
  }else if(value===9&&lo===0&&hi===0){
   r.push(`${indent}have result := reuseWTwoTen[ng_zero_zero_nine_bit] (q ${i})\n${indent}  (carry q ${i+1}) (carry q (K-${i+1})) 1 (by decide) ${cell}`);
   r.push(`${indent}simpa using result`);
  }else if(value===0&&lo===0&&hi===0){
   r.push(`${indent}exact reuseWTwoTen[ng_zero_zero_zero] (q ${i})\n${indent}  (carry q ${i+1}) (carry q (K-${i+1})) ${cell}`);
  }else{
   r.push(`${indent}have inv := reuseWTwoTen[ng_old_inverse] ${boundArgs}\n${indent}  (by decide) (by decide) (by decide) (by decide)`);
   r.push(`${indent}exact ⟨by have value:=inv.1; omega,\n${indent}  inv.2.2,by have value:=inv.2.1; omega⟩`);
  }return r.join("\n");
 }
 for(let i=0;i<5;i++){
  const lo=i===0?0:lows[i-1],hi=i===0?0:fars[i-1];
  lines.push(`  have out${i} : nextColumns q K ${i}=${target[i]} :=\n    congrArg (fun xs : List Nat => xs.getD ${i} 0) head`);
  lines.push(`  have cell${i} := reuseWTwoTen[ng_cell] q K ${i} ${lo} ${hi} (${target[i]}) ad\n    (by omega) zero ${i===0?"rfl zero":`low${i} far${i}`} out${i}`);
  lines.push(`  obtain ⟨q${i},low${i+1},far${i+1}⟩ :\n      q ${i}=${source[i]} ∧ carry q ${i+1}=${lows[i]} ∧ carry q (K-${i+1})=${fars[i]} := by`);
  if(String(target[i]).includes("u")){
   lines.push(`    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl`);
   for(let u=0;u<2;u++){
    const value=Number(String(target[i]).replace("u",u).split("+").reduce((a,x)=>a+Number(x),0));
    lines.push(`    · have adjusted : reuseWTwoTen[NgCell] (q ${i}) ${lo} ${hi} ${value}\n          (carry q ${i+1}) (carry q (K-${i+1})) := by simpa using cell${i}`);
    lines.push(inverse(i,value,lo,hi,"adjusted","      "));
   }
  }else{
   lines.push(inverse(i,Number(target[i]),lo,hi,"cell"+i,"    "));
  }
 }
 lines.push(`  have source : wordPrefix q 5=${srcList} := by\n    change [q 0,q 1,q 2,q 3,q 4]=${srcList}\n    rw [q0,q1,q2,q3,q4]`);
 lines.push(`  exact ⟨source,${[1,2,3,4,5].map(i=>`low${i},far${i}`).join(",")},\n    nongrowing_prefix q K 5 _ ad room zero head⟩\n`);
 return lines.join("\n")+"\n";
}