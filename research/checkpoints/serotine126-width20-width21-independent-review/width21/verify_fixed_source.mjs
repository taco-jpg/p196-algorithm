export function verifyWidth21(source,record) {
 const checks=[];function ck(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function carry(q){const c=[0];for(let i=0;i<q.length;i++)c.push(Math.floor((q[i]+c[i])/10));return c;}
 function next(q){const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c.at(-1))d.push(c.at(-1));return d.map((x,i)=>x+d[d.length-1-i]);}
 const rows=Array.from({length:10},(_,k)=>JSON.parse(source.match(new RegExp("private def row"+k+" : List Nat := (\\[[^\\n]+\\])"))[1]));
 for(let k=0;k<10;k++){const q=rows[k];ck("row admissibility "+k,q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&(2*i!==q.length-1||x%2===0)));if(k<9)ck("folded transition "+k,eq(next(q),rows[k+1]));}
 ck("clock010100100",eq(rows.slice(0,9).map(q=>carry(q).at(-1)),[0,1,0,1,0,0,1,0,0]));
 ck("seven heads",eq(rows.slice(0,7).map(q=>q.slice(0,2)),[[7,4],[14,8],[5,13],[11,7],[2,9],[5,9],[11,9]]));
 ck("initial prefix",eq(rows[0].slice(0,10),[7,4,9,9,9,1,9,9,9,16]));
 ck("terminal width24 and all low",rows[9].length===24&&rows[9].every(x=>x<=9));
 ck("actual K4 upper10=1",carry(rows[4])[rows[4].length-10]===1);
 const digits=JSON.parse(source.match(/def initialDigits : Nat → Nat :=\s*asColumns (\[[^\n]+\])/)[1]);
 let n=0n,p=1n;for(const d of digits){n+=BigInt(d)*p;p*=10n;}
 ck("canonical digits and value",digits.length===21&&digits.at(-1)>0&&digits.every(x=>0<=x&&x<=9)&&n===749991999917000000000n);
 ck("initial columns from digits",eq(digits.map((x,i)=>x+digits[20-i]),rows[0]));
 const steps=[...source.matchAll(/private theorem numeric_step(\d+) :\s*Lychrel196.step (\d+) = (\d+) := by decide/g)];
 ck("ten numeric step literals",steps.length===10);
 const numeric=[];
 for(let k=0;k<=10;k++){
  const s=n.toString(),r=[...s].reverse().join("");numeric.push(s);
  ck("palindrome truth "+k,(s===r)===(k===10),s);
  if(k<10){const m=steps[k];ck("literal order "+k,Number(m[1])===k&&BigInt(m[2])===n);
   const ds=[...s].reverse().map(Number);ck("numeric folded correspondence "+k,eq(ds.map((x,i)=>x+ds[ds.length-1-i]),rows[k]));
   n+=BigInt(r);ck("numeric step "+k,n===BigInt(m[3]));}
 }
 ck("exact final palindrome",n===880399010707707010993088n);
 ck("record numeric state values",eq(numeric,record.numeric.states.map(x=>x.n)));
 ck("no196 attachment",record.global196_membership===false);
 return {checks,rows:10,transitions:9,coefficients:rows.reduce((a,r)=>a+r.length,0),numeric_steps:10,first_palindrome:10,final:n.toString()};
}
