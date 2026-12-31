return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const inverse=ys=>{let rows=[{q:[],lo:0,hi:0,low:[],far:[]}];for(const y of ys){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,r.lo,r.hi,y,a,b))next.push({q:[...r.q,x],lo:a,hi:b,low:[...r.low,a],far:[...r.far,b]});rows=next;}return rows;};
 const c=[],test=(name,pass)=>c.push({name,pass:!!pass}),chains=[];
 const desired=[[12,6,6,4],[6,3,3,2],[3,1,11,10],[1,10,15,4]];
 for(let i=0;i<3;i++){const rows=inverse(desired[i]);chains.push({target:desired[i],rows});test("fixed NG predecessor"+i,rows.length===1&&JSON.stringify(rows[0].q)===JSON.stringify(desired[i+1]));}
 const second=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++)for(let z=0;z<2;z++)if(b===Math.floor((x+z)/10)&&10===(x+1)%10+(10+b)%10)second.push({x,b,z,low:Math.floor((x+1)/10)});
 test("existing second-ten local cell",second.length===2&&second.every(r=>r.x===18&&r.b===1&&r.low===1));
 const third=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++)for(let z=0;z<2;z++)if(b===Math.floor((x+z)/10)&&15===(x+1)%10+(18+b)%10)third.push({x,b,z,low:Math.floor((x+1)/10)});
 test("interior third source exact",third.length===4&&third.every(r=>r.x===6+9*r.b&&r.low===r.b));
 const fourth=third.flatMap(r=>Array.from({length:19},(_,x)=>({previous:r.x,p:r.b,z:r.z,x,emitted:(x+r.low)%10+(r.x+r.z)%10})));
 test("fourth output at least5",fourth.length===76&&fourth.every(r=>r.emitted>=5));
 test("fourth4 absent",!fourth.some(r=>r.emitted===4));
 const lowMode=[];for(const [A,B]of[[6,3],[3,1]]){let hits=[];for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(Math.floor((A+9+z)/10)===1&&B===(x+1)%10+(A+9+z)%10)hits.push({x,z});lowMode.push({A,B,hits});test("low-second nongrowing "+A+","+B,hits.length===0);}
 return {schema:"p196.root199.p0-local-cells.v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,chains,second,third,fourth_min:Math.min(...fourth.map(x=>x.emitted)),lowMode,qualification:"Exact finite local arithmetic. These calculations do not establish actual-orbit statements or Lean compilation."};
};