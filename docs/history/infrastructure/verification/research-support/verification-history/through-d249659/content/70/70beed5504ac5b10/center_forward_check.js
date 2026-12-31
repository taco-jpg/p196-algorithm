function forwardColumns(q){
 const carry=[0],digits=[];for(let i=0;i<q.length;i++){const s=q[i]+carry[i];digits.push(s%10);carry.push(Math.floor(s/10));}
 if(carry[q.length])digits.push(carry[q.length]);const L=digits.length;
 return{q:digits.map((d,i)=>d+digits[L-1-i]),carry,width:L,digits};
}
function centralOverlapWidths(){
 const records=[];
 for(let W=11;W<=12;W++)for(let a=0;a<2;a++)for(let u=0;u<2;u++)
 for(let center=0;center<=18;center++){
  if(W===11&&center%2)continue;
  const h=[12,3+9*a,13,9,1+2*u],w=h.concat(W===11?[center]:[center,center],h.slice().reverse());
  const wz=forwardColumns(w),zy=forwardColumns(wz.q),yd=forwardColumns(zy.q),dx=forwardColumns(yd.q),xn=forwardColumns(dx.q);
  const same=(x,y)=>JSON.stringify(x.slice(0,y.length))===JSON.stringify(y);
  if(wz.width!==W+1||zy.width!==W+1||yd.width!==W+1||dx.width!==W+2)continue;
  if(!same(wz.q,[3,6,7,3,11+2*u])||!same(zy.q,[6,12,14,7,2+5*u])||!same(yd.q,[13,5,9,15,5+9*u])||!same(dx.q,[4,9,15,5,11]))continue;
  const k=wz.carry[W-5],f=dx.carry[W+1-5];
  const portRows=[[wz.carry,[1,a,1,1,0],[a,1,0,0,k],W],[zy.carry,[0,0,0,0,1],[0,0,0,1,u],W+1],[yd.carry,[0,1,1,0,0],[1,1,0,0,1-u],W+1],[dx.carry,[1,0,0,1,u],[0,1,1,u,f],W+1]];
  if(!portRows.every(([c,lo,far,L])=>lo.every((v,i)=>c[i+1]===v)&&far.every((v,i)=>c[L-1-i]===v)))continue;
  if(xn.carry[5]!==1||xn.carry[W+2-5]!==1)continue;
  records.push({W,a,u,k,f,w6:center,z6:wz.q[5],y6:zy.q[5],d6:yd.q[5],X6:dx.q[5],X7:dx.q[6],w,z:wz.q,y:zy.q,d:yd.q,x:dx.q});
 }
 return {schema:"p196.case100.fixed-center-overlap.v1",records,qualification:"Width11/12 direct forward physical maps only, no inverse branch enumeration."};
}