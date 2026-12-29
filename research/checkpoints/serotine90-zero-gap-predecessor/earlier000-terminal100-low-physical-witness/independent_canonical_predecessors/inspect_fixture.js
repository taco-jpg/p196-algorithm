function inspectTerminal100Fixture(source) {
 const ds=[...source.matchAll(/^abbrev d([A-Z]) : Nat → Nat := digitsOf (\d+)$/gm)];
 const qs=new Map([...source.matchAll(/^abbrev q([A-Z]) : Nat → Nat := columnSum d([A-Z]) (\d+)$/gm)].map(m=>[m[1],{digit:m[2],L:Number(m[3])}]));
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const rowOf=(label,n,L)=>{
  const digits=n.toString().split("").reverse().map(Number);
  if(digits.length!==L)throw Error("Width "+label);
  const q=digits.map((v,i)=>v+digits[L-1-i]),carry=[0],output=[];
  for(let i=0;i<L;i++){const z=q[i]+carry[i];output.push(z%10);carry.push(Math.floor(z/10));}
  const growth=carry[L];if(growth)output.push(growth);
  const next=output.map((v,i)=>v+output[output.length-1-i]);
  return {label,n:n.toString(),L,digits,q,carry,growth,output,next};
 };
 const rows=ds.map(m=>{const q=qs.get(m[1]);if(!q||q.digit!==m[1])throw Error("Row definition mismatch");return rowOf(m[1],BigInt(m[2]),q.L);});
 if(rows.map(r=>r.label).join("")!=="SQUVRGEBDP")throw Error("Unexpected row order");
 const byLabel=Object.fromEntries(rows.map(r=>[r.label,r]));
 const listChecks=[];
 for(const m of source.matchAll(/List\.ofFn \(fun i : Fin (\d+) => (carry )?q([A-Z]) i\.val\) = (\[[^\n]+?\])/g)){
  const expected=JSON.parse(m[4]),row=byLabel[m[3]],actual=m[2]?row.carry:row.q;
  if(Number(m[1])!==actual.length||JSON.stringify(expected)!==JSON.stringify(actual))throw Error("Literal list mismatch "+m[3]);
  listChecks.push({row:m[3],kind:m[2]?"carry":"pair",length:actual.length,match:true});
 }
 if(listChecks.length!==20)throw Error("Missing folded list");
 const transitions=[];
 for(let i=0;i<9;i++){const r=rows[i],s=rows[i+1];if(BigInt(r.n)+reverse(BigInt(r.n))!==BigInt(s.n)||JSON.stringify(r.next)!==JSON.stringify(s.q))throw Error("Transition "+r.label);transitions.push({from:r.label,to:s.label,numeric:true,full_active_pair_map:true,width:s.L});}
 const phases=rows.map((r,i)=>{const n=BigInt(r.n),age=108+i;let phase=196n%9n;for(let j=0;j<age;j++)phase=2n*phase%9n;if(n%9n!==phase||n%11n!==0n||!(age+11<=4*r.L&&2*r.L<=age+7))throw Error("Arithmetic "+r.label);return{row:r.label,age,mod9:Number(n%9n),mod11:Number(n%11n),mod99:Number(n%99n),both_width_inequalities:true};});
 const requested=[[ "U",3,"G"],["G",2,"B"],["G",3,"D"],["S",8,"D"],["S",9,"P"]];
 const iterated=requested.map(([from,k,to])=>{let q=byLabel[from].q.slice();for(let j=0;j<k;j++){const carry=[0],o=[];for(const a of q){const z=a+carry[carry.length-1];o.push(z%10);carry.push(Math.floor(z/10));}if(carry[q.length])o.push(carry[q.length]);q=o.map((a,i)=>a+o[o.length-1-i]);}if(JSON.stringify(q)!==JSON.stringify(byLabel[to].q))throw Error("Iterate "+from+k);return{from,steps:k,to,width:q.length,full_active_map:true};});
 const pals=rows.map(r=>BigInt(r.n)===reverse(BigInt(r.n)));
 if(pals.slice(0,9).some(Boolean)||!pals[9])throw Error("First palindrome");
 const D=byLabel.D,G=byLabel.G,U=byLabel.U;
 if(Math.max(...D.q)>6||D.q[2]!==0||G.q.slice(0,3).join(",")!=="10,9,9"||U.q.slice(0,4).join(",")!=="1,6,4,13")throw Error("Terminal fields");
 if(rows.slice(0,8).map(r=>r.growth).join("")!=="01000100"||[byLabel.E,byLabel.B,D].some(r=>r.growth!==0))throw Error("Growth pattern");
 return {status:"JAVASCRIPT_CLOSED_DATA_CHECK_NOT_LEAN_COMPILATION",rows,listChecks,transitions,phases,iterated,palindromic:pals,terminal:{all34_low:true,maximum_coefficient:Math.max(...D.q),terminal_third:0,terminal100:[G.growth,byLabel.E.growth,byLabel.B.growth],later_nongrowth:[byLabel.E.growth,byLabel.B.growth,D.growth]},native_invocations:0};
}