const cell=(x,lo,hi,y,a,b)=>x<=18&&a<=1&&b<=1&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
const queries=[[0,0,5],[0,1,7],[1,1,10],[0,0,10],[0,0,15],[0,1,0]];
const cases=queries.map(([lo,hi,y])=>{const solutions=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(cell(x,lo,hi,y,a,b))solutions.push({x,a,b});return {lo,hi,y,solutions};});
const fourth=[];for(let x=7;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let y=0;y<=37;y++)if(cell(x,1,0,y,a,b))fourth.push({x,a,b,y});
const nongrowing={schema:"p196.10150-independent-local-cell-review.v1",kind:"NEW_SOURCE_REVIEW_COMPUTATION_ONLY",cases,fourth,profile:fourth.every(r=>r.y===9||r.y>=15),native_actions:0};
const carry=(a,b)=>Math.floor((a+b)/10),low=(a,b)=>(a+b)%10,solutions=[];
for(let A=0;A<19;A++)for(let a=0;a<2;a++){
 if(carry(14,a)!==1||low(A,1)+low(14,a)!==7)continue;
 for(let B=0;B<19;B++)for(let b=0;b<2;b++){
  if(carry(A,b)!==a||low(B,carry(A,1))+low(A,b)!==10)continue;
  for(let C=0;C<19;C++)for(let c=0;c<2;c++){
   if(carry(B,c)!==b)continue;
   const v=low(C,carry(B,carry(A,1)))+low(B,c);
   solutions.push({A,a,B,b,C,c,v});
  }
 }
}
const groups=[...new Set(solutions.map(x=>[x.A,x.a,x.B,x.b].join(",")))].map(k=>({A_a_B_b:k.split(",").map(Number),v:[...new Set(solutions.filter(x=>[x.A,x.a,x.B,x.b].join(",")===k).map(x=>x.v))].sort((a,b)=>a-b)}));
const growing={schema:"p196.10150-growing-new-source-review.v1",kind:"LOCAL_SCALAR_DIAGNOSTIC_NOT_A_LEAN_PROOF",solution_count:solutions.length,solutions,groups,no_fourth_below_seven:solutions.every(x=>x.v>=7),exact_balances:solutions.every(x=>x.A===2+9*x.a&&carry(x.A,1)===x.a&&x.B===8+9*x.b&&carry(x.B,x.a)===x.b),native_actions:0,accepted_proof_replays:0};
return {nongrowing,growing};