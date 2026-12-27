function verifyOneSuccessorScalars(){
 const checks=[],C=(name,pass,detail)=>checks.push({name,pass:pass===true,detail});
 const same=(a,b)=>JSON.stringify(a.map(x=>JSON.stringify(x)).sort())===JSON.stringify(b.map(x=>JSON.stringify(x)).sort());
 const unique=xs=>[...new Set(xs)].sort((a,b)=>a-b);
 const outer=[];
 for(let u=1;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  const t=2*u+a,r=2*t+b,q=2*r+c;
  if(u+a<10&&t+b<10&&r+c<10&&q===11)outer.push([u,t,r,a,b,c]);
 }
 C("actual_outer_digits",same(outer,[[1,2,5,0,1,1]]),outer);
 const ancestor=[];
 for(let a=0;a<=18;a++)for(let p=1;p<=18;p++)for(let x=0;x<=1;x++)for(let y=0;y<=1;y++)
  if(1+10*y===p+1&&p+10*x===a+1)ancestor.push([a,p,x,y]);
 C("same_ancestor_outer",same(ancestor,[[9,10,0,1]]),ancestor);
 const future=[];
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  const y=x%10+(x+a)%10,d=(y+1)%10+(y+b)%10;
  if(Math.floor((x+a)/10)===1&&Math.floor((y+b)/10)===0&&d<=9)future.push([x,y,a,b,d]);
 }
 C("future_pair_support",same(unique(future.map(x=>x[0])).map(x=>[x]),[[9],[10],[11],[12],[14]]),future);
 const qFuture=[];
 for(let q=0;q<=18;q++)for(let a=0;a<=1;a++){
  const back=Math.floor((q+a)/10),b=(q+1)%10+2+back;
  if([9,10,11,12,14].includes(b))qFuture.push([q,a,b]);
 }
 C("future_Q24_support",same(unique(qFuture.map(x=>x[0])).map(x=>[x]),[[6],[7],[8],[15],[16],[17],[18]]),qFuture);
 const raw=[];
 for(let u=3;u<=13;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10,q=r%10+(r+c)%10;
  if(Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===1&&[6,7,8,15,16,17,18].includes(q))raw.push([u,t,r,q,a,b,c]);
 }
 const expectedRaw=[[3,7,14,8,0,0,0],[3,8,17,15,1,1,1],[4,9,18,16,0,0,0],[4,9,18,17,0,0,1],[9,9,18,16,0,0,0],[9,9,18,17,0,0,1]];
 C("actual_six_Q24_rows",same(raw,expectedRaw),raw);
 const lower=[];
 for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let d=0;d<=1;d++)for(let x=0;x<=18;x++){
  if(b!==Math.floor((x+d)/10))continue;
  const p=(x+a)%10+(7+9*a+b)%10;
  lower.push([a,b,d,x,p]);
 }
 C("same_A23_implies_P24_lower6",lower.every(x=>x[4]>=6),{tuples:lower.length,min:Math.min(...lower.map(x=>x[4]))});
 const pred=[];
 for(let p=6;p<=18;p++)for(let d=0;d<=1;d++){
  const b=Math.floor((p+d)/10),u=(p+1)%10+3+b;
  if([3,4,9].includes(u))pred.push([u,p,b,d]);
 }
 C("same_P24_correlations",same(pred,[[3,9,0,0],[4,9,1,1],[9,14,1,0],[9,14,1,1]]),pred);
 C("same_P24_lower_U25",pred.every(([u,p,b,d])=>u!==3||p===9&&d===0)&&pred.every(([u,p])=>u!==9||p===14),true);
 const forbiddenEight=[];
 for(let u=9;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++){
  const t=u%10+(u+a)%10;
  if(Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===0)forbiddenEight.push([u,t,a,b]);
 }
 C("Q24_eight_actual_next_contradiction",forbiddenEight.length===0,forbiddenEight);
 const forbiddenNineSixteen=[];
 for(let u=4;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
  const t=(u+1)%10+(u+a)%10,r=t%10+(t+b)%10;
  if(Math.floor((u+a)/10)===0&&Math.floor((t+b)/10)===0&&Math.floor((r+c)/10)===0)forbiddenNineSixteen.push([u,t,r,a,b,c]);
 }
 C("U24_nine_Q24_sixteen_actual_next_contradiction",forbiddenNineSixteen.length===0,forbiddenNineSixteen);
 const finalRows=raw.filter(x=>!(x[0]===3&&x[3]===8)&&!(x[0]===9&&x[3]===16));
 C("four_remaining_Q24_rows",same(finalRows,[[3,8,17,15,1,1,1],[4,9,18,16,0,0,0],[4,9,18,17,0,0,1],[9,9,18,17,0,0,1]]),finalRows);
 const matched=lower.filter(x=>[9,14].includes(x[4]));
 C("same_A24_matched_transfer_sanity",matched.every(([a,b,d,x,p])=>x===p-7+9*b&&Math.floor((x+a)/10)===b),{tuples:matched.length});
 return{schema:1,status:checks.every(x=>x.pass)?"PASS_NEW_ONE_SUCCESSOR_SCALARS":"FAIL",check_count:checks.length,failed:checks.filter(x=>!x.pass).length,checks,models:{outer,ancestor,future,qFuture,raw,pred,finalRows,matched},qualification:"New local arithmetic sanity checks only. No global realizability, whole-branch exclusion, Lean acceptance or historical suite rerun is asserted.",execution:{Lean:0,native:0,originals:0,historical_suites:0}};
}
