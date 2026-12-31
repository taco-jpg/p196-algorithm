function propagateZeroStock(prefix,middleOffset,middleSlope){
 const C=w=>{const c=[0];for(const x of w)c.push(Math.floor((x+c[c.length-1])/10));return c;};
 const names=["A","rho","u","v","q","h","p","g","R","S"],rows=[];
 let p=prefix.slice(),m=middleOffset;
 for(let step=0;step<names.length;step++){
  const n=p.length,c=C(p),tail=C(p.slice().reverse()),b=Array.from({length:n+1},(_,i)=>tail[n-i]),terminal=b[0],a=c[n];
  const guard=p.map((x,i)=>({index:i,coefficient:x,left:c[i],reflected_inner:b[i+1],pass:(x===9&&c[i]+b[i+1]>=1)||(x!==9&&2*(x%10)+c[i]+b[i+1]<=9)}));
  rows.push({name:names[step],prefix:p,middle_zero_length:{slope:middleSlope,offset:m},width:{slope:middleSlope,offset:2*n+m},left_carries:c,reflected_outer_carries:b,terminal,guard_on_prefix:guard});
  if(step===names.length-1)break;
  let out=[];
  if(terminal===0){
   for(let i=0;i<n;i++)out.push(2*p[i]+c[i]+b[i+1]-10*(c[i+1]+b[i]));
   out.push(a);m-=2;
  }else{
   out.push(p[0]+1-10*c[1]);
   for(let i=1;i<n;i++)out.push(p[i]+p[i-1]+c[i]+b[i]-10*(c[i+1]+b[i-1]));
   out.push(p[n-1]+a-10*b[n-1]);m-=1;
  }
  p=out;
 }
 return{scope:"Single symbolic zero-stock candidate: prefix ++ 0^(2*k+16) ++ reverse(prefix), prefix=[10,18,0,2,0,11,9,8,2,5,18]. Only fixed boundary profiles are evaluated. No finite-width sweep or word search; the all-parameter carry/center proof remains a separate obligation.",parameter:"k>=0",rows,R_guard_failures:rows.find(x=>x.name==="R").guard_on_prefix.filter(x=>!x.pass)};
}
return propagateZeroStock;
