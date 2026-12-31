function checkTerminalPhysical(rows, expectedSteps) {
 const names=["a","r","u","v","q","h","p","g","R","S"], widths=[56,57,57,57,57,58,58,58,59,59];
 const checks=[], results={}, assert=(id,pass,details)=>{checks.push({id,pass:!!pass,...(details===undefined?{}:{details})});};
 const val=d=>d.reduceRight((n,x)=>n*10n+BigInt(x),0n);
 const ds=n=>n.toString().split("").reverse().map(Number);
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 const next=n=>n+rev(n);
 function folded(d){return d.map((x,i)=>x+d[d.length-1-i]);}
 function carries(q){let s=0n,p=1n,c=[0];for(const x of q){s+=BigInt(x)*p;p*=10n;c.push(Number(s/p));}return c;}
 for(let z=0;z<names.length;z++){
  const name=names[z],q=rows[name],L=widths[z],c=carries(q),number=val(q),digits=ds(number);
  assert(name+".width",q.length===L);
  assert(name+".outer",q[0]>0);
  for(let i=0;i<L;i++){
   assert(name+".coefficient."+i,Number.isInteger(q[i])&&q[i]>=0&&q[i]<=18);
   assert(name+".mirror."+i,q[i]===q[L-1-i]);
   if(i===L-1-i)assert(name+".true_center_even."+i,q[i]%2===0);
  }
  for(let i=0;i<=L;i++)assert(name+".carry_bit."+i,c[i]===0||c[i]===1);
  if(z<9){
   const target=rows[names[z+1]],computed=folded(digits);
   assert(name+".numeric_width",digits.length===widths[z+1]);
   assert(name+".full_numeric_map",JSON.stringify(computed)===JSON.stringify(target));
   for(let i=0;i<=L;i++)assert(name+".independent_carry."+i,c[i]===expectedSteps[name].carry[i]);
   for(let i=0;i<target.length;i++)assert(name+".numeric_column."+i,computed[i]===target[i]);
  }
  results[name]={width:L,carry:c,paired_value:number.toString(),normalized_digits:digits,own_center:L%2===0?[q[L/2-1],q[L/2]]:[q[(L-1)/2]]};
 }
 const a=rows.a,L=56,da=a.map((x,i)=>i<L-1-i?Math.max(x-9,0):L-1-i<i?Math.min(x,9):Math.floor(x/2));
 let n=val(da); const seed=n.toString(),numeric=[];
 assert("seed.canonical_width",ds(n).length===56&&n>0n);
 assert("seed.column_word",JSON.stringify(folded(ds(n)))===JSON.stringify(a));
 for(let i=0;i<names.length;i++){
  const d=ds(n),name=names[i];
  assert(name+".canonical_numeric_width",d.length===widths[i]);
  assert(name+".canonical_numeric_columns",JSON.stringify(folded(d))===JSON.stringify(rows[name]));
  numeric.push({row:name,step:i,number:n.toString(),digits:d,width:d.length});
  n=next(n);
 }
 assert("after_S.palindrome",n.toString()===n.toString().split("").reverse().join(""));
 const cG=results.g.carry,cR=results.R.carry,cP=results.p.carry,cH=results.h.carry,R=rows.R,g=rows.g,p=rows.p,h=rows.h;
 const lowGuard=(a,l,b)=>(a===9&&l+b>=1)||(a!==9&&2*(a%10)+l+b<=9);
 for(let i=0;i<59;i++){
  assert("SourceGuard."+i,lowGuard(R[i],cR[i],cR[58-i]));
  assert("final_low."+i,rows.S[i]<=9);
 }
 for(let i=3;i<8;i++){
  assert("NineBandAt."+i,g[i]===9&&R[i]===9&&cG[i+1]===1&&cG[57-i]===0&&cR[i+1]===0&&cR[58-i]===1);
 }
 assert("exit8",g[8]===0&&cG[8]===1&&cG[9]===0&&R[8]===10);
 assert("firstReturn57",8<57&&57<58&&cG[57]===0&&cG[58]===1&&g[57]>=10);
 for(let i=8;i<57;i++)assert("return_corridor."+i,cG[i+1]===0);
 assert("k5.h8_p8_g8",h[8]===9&&p[8]===9&&g[8]===0);
 assert("k5.p7",p[7]===14);
 assert("k5.p_all_four_ports",cP[8]===1&&cP[9]===1&&cP[50]===1&&cP[49]===1);
 assert("k5.h_four_ports",cH[8]===1&&cH[9]===1&&cH[50]===0&&cH[49]===0);
 const nd=Object.fromEntries(numeric.map(x=>[x.row,x.digits]));
 assert("Output349Digits",nd.h[0]===2&&nd.h[1]===2&&nd.h[2]===7&&nd.h[57]===1&&nd.h[56]===2&&nd.h[55]===2);
 assert("TwelveOneSeventeenDigits",nd.q[0]===6&&nd.q[1]===0&&nd.q[2]===8&&nd.q[56]===6&&nd.q[55]===1&&nd.q[54]===9);
 assert("SixZeroEighteenDigits",nd.v[0]===3&&nd.v[1]===0&&nd.v[2]===9&&nd.v[56]===3&&nd.v[55]===0&&nd.v[54]===9);
 return {schema:"KFiveTerminalPhysicalDataV1",status:"DATA_ONLY_NOT_LEAN",scope:"One fixed complete history, not a width search or actual196 membership",checks,passed:checks.filter(x=>x.pass).length,total:checks.length,failed:checks.filter(x=>!x.pass),rows:results,canonical_seed:seed,numeric_history:numeric,following_palindrome:n.toString()};
}
