function forwardColumns(q){
 const carry=[0],digits=[];for(let i=0;i<q.length;i++){const s=q[i]+carry[i];digits.push(s%10);carry.push(Math.floor(s/10));}
 if(carry[q.length])digits.push(carry[q.length]);const L=digits.length;
 return{q:digits.map((d,i)=>d+digits[L-1-i]),carry,width:L,digits};
}
function widthElevenOverlap(){
 const rows=[];
 for(let a=0;a<2;a++)for(let u=0;u<2;u++)for(let center=0;center<=18;center+=2){
  const h=[12,3+9*a,13,9,1+2*u],w=h.concat([center],h.slice().reverse());
  const wz=forwardColumns(w),zy=forwardColumns(wz.q),yd=forwardColumns(zy.q),dx=forwardColumns(yd.q),xnext=forwardColumns(dx.q);
  const same=(x,y)=>JSON.stringify(x.slice(0,y.length))===JSON.stringify(y);
  if(wz.width!==12||zy.width!==12||yd.width!==12||dx.width!==13)continue;
  if(!same(wz.q,[3,6,7,3,11+2*u])||!same(zy.q,[6,12,14,7,2+5*u])||!same(yd.q,[13,5,9,15,5+9*u])||!same(dx.q,[4,9,15,5,11]))continue;
  const k=wz.carry[6],f=dx.carry[7];
  const expected=[[wz.carry,[1,a,1,1,0],[a,1,0,0,k],11],[zy.carry,[0,0,0,0,1],[0,0,0,1,u],12],[yd.carry,[0,1,1,0,0],[1,1,0,0,1-u],12],[dx.carry,[1,0,0,1,u],[0,1,1,u,f],12]];
  if(!expected.every(([c,lo,far,L])=>lo.every((v,i)=>c[i+1]===v)&&far.every((v,i)=>c[L-1-i]===v)))continue;
  rows.push({a,u,k,f,center,w,z:wz.q,y:zy.q,d:yd.q,x:dx.q,Xlow5:xnext.carry[5],Xfar5:xnext.carry[8],Xsixth:dx.q[5],allOriginalCase100Ports:xnext.carry[5]===1&&xnext.carry[8]===1});
 }
 return{schema:"p196.case100.width11.actual-map-overlap.v1",rows,counts:{wholeHistory:rows.length,withOriginalXPorts:rows.filter(r=>r.allOriginalCase100Ports).length},qualification:"Fixed-width center-overlap check only; no inverse search, certificate replay, orbit occurrence assertion or native."};
}