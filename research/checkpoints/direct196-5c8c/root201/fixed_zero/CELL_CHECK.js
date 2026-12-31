return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const inverse=ys=>{let rows=[{q:[],lo:0,hi:0,low:[],far:[]}];for(const y of ys){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,r.lo,r.hi,y,a,b))next.push({q:[...r.q,x],lo:a,hi:b,low:[...r.low,a],far:[...r.far,b]});rows=next;}return rows;};
 const c=[],test=(name,pass)=>c.push({name,pass:!!pass});
 const cases=[{"ys":[12,6,6,13,5,6],"target":[6,3,3,6,12,12],"low":[0,0,0,0,1,1],"far":[0,0,0,1,1,1]},{"ys":[6,3,3,6,12,12],"target":[3,1,11,12,15,15],"low":[0,0,1,1,1,1],"far":[0,1,1,1,1,1]},{"ys":[3,1,11,12,15,15],"target":[1,10,15,5,17,17],"low":[0,1,1,0,1,1],"far":[1,1,0,1,1,0]}];
 const rows=cases.map(r=>inverse(r.ys));
 for(let i=0;i<cases.length;i++){test("NG row"+i,rows[i].length===1&&JSON.stringify(rows[i][0].q)===JSON.stringify(cases[i].target));test("NG ports"+i,rows[i].length===1&&JSON.stringify(rows[i][0].low)===JSON.stringify(cases[i].low)&&JSON.stringify(rows[i][0].far)===JSON.stringify(cases[i].far));}
 const ys=[1,10,15,5,17,17];let states=[{q:[10],low:[1],far:[],hi:1}];
 for(const y of ys.slice(1)){let next=[];for(const r of states)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(r.hi===Math.floor((r.q.at(-1)+z)/10)&&y===(x+r.low.at(-1))%10+(r.q.at(-1)+z)%10)next.push({q:[...r.q,x],low:[...r.low,Math.floor((x+r.low.at(-1))/10)],far:[...r.far,z],hi:z});states=next;}
 const growing=states.flatMap(r=>[0,1].filter(z=>r.hi===Math.floor((r.q.at(-1)+z)/10)).map(z=>({q:r.q,low:r.low,far:[...r.far,z]})));
 test("exact growing word",growing.length===1&&JSON.stringify(growing[0].q)==="[10,18,15,9,7,9]");
 test("exact growing12 ports",growing.length===1&&JSON.stringify(growing[0].low)==="[1,1,1,1,0,0]"&&JSON.stringify(growing[0].far)==="[1,1,0,0,1,1]");
 return{schema:"p196.root201.fixed-zero-local-cells.v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,cases,rows,growing,qualification:"Fixed local arithmetic only. Canonical histories and branch occurrence are not established by this computation; the Lean draft remains uncompiled."};
};