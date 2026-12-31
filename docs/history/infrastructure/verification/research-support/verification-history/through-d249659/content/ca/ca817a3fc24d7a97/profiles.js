function profiles() {
 const targets=[[10,9,0],[5,4,10],[2,12,4],[1,6,2],[14,9,0],[7,4,10],[3,12,4],[1,16,1],[1,0,10],[7,15,12]];
 const carry=(a,b)=>Math.floor((a+b)/10),digit=(a,b)=>(a+b)%10;
 const result=[];
 for(const target of targets) {
  const modes={nongrowing:[],growing:[]};
  for(let A=1;A<=18;A++)for(let B=0;B<=18;B++)for(let C=0;C<=18;C++)
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++) {
   const p=carry(A,0),q=carry(B,p);
   if(carry(A,a)===0&&carry(B,b)===a&&carry(C,c)===b&&digit(A,0)+digit(A,a)===target[0]&&digit(B,p)+digit(B,b)===target[1]&&digit(C,q)+digit(C,c)===target[2])
    modes.nongrowing.push({source:[A,B,C],upper:[a,b,c],lower:[0,p,q]});
   if(carry(A,a)===1&&carry(B,b)===a&&carry(C,c)===b&&p===1&&digit(A,0)+1===target[0]&&digit(B,p)+digit(A,a)===target[1]&&digit(C,q)+digit(B,b)===target[2])
    modes.growing.push({source:[A,B,C],upper:[a,b,c],lower:[0,p,q]});
  }
  const unique=xs=>[...new Map(xs.map(x=>[JSON.stringify(x.source),x.source])).values()];
  result.push({target,nongrowing_rows:modes.nongrowing.length,nongrowing_sources:unique(modes.nongrowing),growing_rows:modes.growing.length,growing_sources:unique(modes.growing),modes});
 }
 return {schema:"p196.low1090.local-three-column-diagnostic.v1",status:"LOCAL_FINITE_ARITHMETIC_ONLY_NOT_A_LEAN_OR_ACTUAL_ORBIT_PROOF",result,
  scope:{leading_coefficient:"1..18",other_coefficients:"0..18",three_reflected_carry_bits:"0 or 1",native_actions:0,accepted_provider_replays:0},
  qualification:"Independent column equations enumerate a necessary local superset. Palindromic coincidences, orbit entrance, source widths and actual transition witnesses are not proved by this enumeration and must be supplied by existing accepted interfaces in a future Lean proof."};
}