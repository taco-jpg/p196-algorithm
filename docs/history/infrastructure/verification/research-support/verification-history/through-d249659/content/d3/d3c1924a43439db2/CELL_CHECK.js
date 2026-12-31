return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>x<=18&&a<2&&b<2&&a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const checks=[],test=(name,pass)=>checks.push({name,pass:!!pass});
 const fourth=[];for(let x=0;x<=18;x++)for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)if(z===Math.floor((x+r)/10)&&2===(x+p)%10+(3+9*p+z)%10)fourth.push({x,p,z,r});
 test("fourth-two forces nine and reflected zero",fourth.length>0&&fourth.every(m=>m.x===9&&m.r===0));
 test("next growing output cannot be zero",fourth.every(m=>Array.from({length:19},(_,x)=>[0,1].every(l=>(x+l)%10+(m.x+m.r)%10!==0)).every(Boolean)));
 const zero=[];for(let x=0;x<=18;x++)for(let b=0;b<2;b++)for(let l=0;l<2;l++)for(let r=0;r<2;r++)if(ng(x,1-b,1,0,l,r))zero.push({x,b,l,r});
 test("fifth-zero exact shape",zero.length===2&&zero.every(m=>m.x===9+m.b&&m.l===1&&m.r===1-m.b));
 let rows=[{q:[],low:[],far:[],lo:0,hi:0}];for(const y of [7,9,5,2,0,4]){const next=[];for(const row of rows)for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,row.lo,row.hi,y,a,b))next.push({q:[...row.q,x],low:[...row.low,a],far:[...row.far,b],lo:a,hi:b});rows=next;}
 test("exact two nongrowing local histories",rows.length===2);
 const removed=rows.filter(r=>r.q[0]===3&&r.q[1]>=13),surviving=rows.filter(r=>!(r.q[0]===3&&r.q[1]>=13));
 test("one established actual-three-large exclusion",removed.length===1&&removed[0].q[1]===14);
 test("surviving six columns and12ports",surviving.length===1&&JSON.stringify(surviving[0].q)==="[3,9,12,10,9,11]"&&JSON.stringify(surviving[0].low)==="[0,0,1,1,1,1]"&&JSON.stringify(surviving[0].far)==="[1,1,1,1,1,1]");
 return {schema:"p196.root196.795204-local-cell-evidence.v1",checked:checks.length,failed:checks.filter(x=>!x.pass).length,checks,fourth,zero,rows,removed,surviving,qualification:"Finite local arithmetic evidence, no actual-orbit existence or Lean verification claim."};
};