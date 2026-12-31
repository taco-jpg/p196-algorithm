return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const inverse=ys=>{let rows=[{q:[],lo:0,hi:0,low:[],far:[]}];for(const y of ys){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,r.lo,r.hi,y,a,b))next.push({q:[...r.q,x],lo:a,hi:b,low:[...r.low,a],far:[...r.far,b]});rows=next;}return rows;};
 const c=[],test=(name,pass)=>c.push({name,pass:!!pass}),chains=[];
 for(let r=0;r<2;r++){const start=[12,15,6+9*r],u=inverse(start),v=u.flatMap(x=>inverse(x.q));chains.push({r,start,u,v});test("r"+r+" first exact NG",u.length===1&&JSON.stringify(u[0].q)===JSON.stringify([6,7,13+4*r]));test("r"+r+" second exact NG",v.length===1&&JSON.stringify(v[0].q)===JSON.stringify([3,3,16+2*r]));}
 const oldCap=inverse([3,3]);test("NG33 exact old one-large cap",oldCap.length===1&&JSON.stringify(oldCap[0].q)==="[1,11]");
 const pair=(a,y)=>{const rows=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++)for(let z=0;z<2;z++)if(b===Math.floor((x+z)/10)&&y===(x+1)%10+(a+9+b)%10)rows.push({x,b,z,low:Math.floor((x+1)/10)});return rows;};
 const equal=pair(3,3),seven=pair(6,7);test("equal source pair",equal.length===3&&equal.every(r=>r.x===9*r.b&&r.low===r.b));test("equal next third bound10",equal.every(r=>Array.from({length:19},(_,x)=>(x+r.low)%10+(r.x+r.z)%10).every(v=>v<=10)));
 test("six-seven source pair uses1",seven.length===4&&seven.every(r=>r.x===1+9*r.b&&r.low===r.b));test("six-seven next third bound11",seven.every(r=>Array.from({length:19},(_,x)=>(x+r.low)%10+(r.x+r.z)%10).every(v=>v<=11)));
 const correction={old_source_pair:[15,2],old_emission:(2+1)%10+15%10,correct_source_pair:[15,1],correct_emission:(1+1)%10+15%10};test("provisional coefficient2 emits8 not7",correction.old_emission===8&&correction.correct_emission===7);
 return{schema:"p196.root198.p1-local-cells.v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,chains,oldCap,equal,seven,correction,qualification:"Local finite arithmetic only. Actual orbit exclusions remain uncompiled Lean drafts."};
};