function(){
 const ds=(A,c)=>{const out=[];for(const a of A){out.push((a+c)%10);c=Math.floor((a+c)/10);}return {digits:out,carry:c};};
 const rev=A=>[...A].reverse();
 const zip=(A,B)=>A.slice(0,Math.min(A.length,B.length)).map((a,i)=>a+B[i]);
 const aligned=(A,l,h)=>zip(ds(A,l).digits,rev(ds(rev(A),h).digits));
 const residual=B=>zip([...ds(B,1).digits,4+ds(B,1).carry],[5+ds(rev(B),1).carry,...rev(ds(rev(B),1).digits)]);
 const phase48=(d,U)=>zip([...ds(U,Math.floor(d/10)).digits,2+ds(U,Math.floor(d/10)).carry],[(d+ds(rev(U),0).carry)%10,...rev(ds(rev(U),0).digits)]);
 const S=[9,12,16],B=[0,6,14],L=[6,6,11,10],U=[12,13,3,2],T=[11,7,7,5];
 const checks=[
 ["aligned_source",aligned(S,1,1),B],
 ["full_phase46_cut",residual(B),L],
 ["aligned_middle",aligned(L,0,1),U],
 ["full_phase48_terminal_four",phase48(17,U),[...T,4]],
 ["source_forward_one",ds(S,1).carry,1],
 ["source_reverse_one",ds(rev(S),1).carry,1],
 ["middle_forward_zero",ds(L,0).carry,1],
 ["middle_reverse_one",ds(rev(L),1).carry,0],
 ["target_forward_one",ds(T,1).carry,0]
 ].map(([name,actual,expected])=>({name,actual,expected,pass:JSON.stringify(actual)===JSON.stringify(expected)}));
 return {status:"COMPUTATIONAL_DIAGNOSTIC_ONLY_NOT_LEAN_EXECUTION",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,scope:"Only the nine closed claims in the companion; no full parent, orbit or returning trace is tested or inferred."};
}