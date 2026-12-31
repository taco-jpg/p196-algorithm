return function check(){
 const cell=(x,l,h,y,a,b)=>a===Math.floor((x+l)/10)&&h===Math.floor((x+b)/10)&&y+10*(a+h)===2*x+l+b;
 let rows=[{q:[],low:[],far:[],l:0,h:0}];
 for(const y of [10,18,15,9,7,9]){
  const next=[];for(const r of rows)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
   if(cell(x,r.l,r.h,y,a,b))next.push({q:[...r.q,x],low:[...r.low,a],far:[...r.far,b],l:a,h:b});
  rows=next;
 }
 const expected=[];for(let a=0;a<2;a++)for(let c=0;c<=a;c++)expected.push({
  q:[5,9,7,9+5*a,13,14+5*c-10*a],
  low:[0,0,0,a,1,1+c-a],far:[0,0,1,1,1-a,0],l:1+c-a,h:0});
 const order=r=>JSON.stringify(r);const norm=rs=>JSON.stringify(rs.map(order).sort());
 return {schema:"p196-root202-101815979-local-v1",checked:1,failed:norm(rows)===norm(expected)?0:1,rows,expected,
 qualification:"Exact local six-cell nongrowing arithmetic only. Canonical predecessor supplied only by the Lean candidate, which remains uncompiled."};
};