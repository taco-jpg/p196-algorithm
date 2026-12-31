return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const inverse=ys=>{let rows=[{q:[],lo:0,hi:0,low:[],far:[]}];for(const y of ys){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,r.lo,r.hi,y,a,b))next.push({q:[...r.q,x],lo:a,hi:b,low:[...r.low,a],far:[...r.far,b]});rows=next;}return rows;};
 const c=[],test=(name,pass)=>c.push({name,pass:!!pass});
 const chain=[[12,6,6,13,5,15],[6,3,3,6,12,17],[3,1,11,12,15,18],[1,10,15,5,17,18]];
 const rows=chain.slice(0,3).map(inverse);
 for(let i=0;i<3;i++)test("SAME NG predecessor"+i,rows[i].length===1&&JSON.stringify(rows[i][0].q)===JSON.stringify(chain[i+1]));
 const cells=[];for(let x=0;x<19;x++)for(let b=0;b<2;b++)for(let z=0;z<2;z++)for(let w=0;w<2;w++)if(z===Math.floor((x+w)/10)&&5===(x+b)%10+(6+9*b+z)%10)cells.push({x,b,z,w,low:Math.floor((x+b)/10)});
 test("critical five cell",cells.length===1&&JSON.stringify(cells[0])===JSON.stringify({x:9,b:1,z:0,w:0,low:1}));
 const grow=ys=>{let rows=[{q:[ys[0]+9],low:1,hi:1}];for(const y of ys.slice(1)){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let z=0;z<2;z++)if(r.hi===Math.floor((r.q.at(-1)+z)/10)&&y===(x+r.low)%10+(r.q.at(-1)+z)%10)next.push({q:[...r.q,x],low:Math.floor((x+r.low)/10),hi:z});rows=next;}return rows.filter(r=>[0,1].some(z=>r.hi===Math.floor((r.q.at(-1)+z)/10)));};
 const impossible=grow(chain[3]),surviving=grow([1,10,15,5,17,17]);
 test("sixth18 has no growing source",impossible.length===0);
 test("sixth17 retains exact fixed source",surviving.length===1&&JSON.stringify(surviving[0].q)==="[10,18,15,9,7,9]");
 return{schema:"p196.root200.p0-sixth-local-cells.v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,chain,rows,cells,impossible,surviving,qualification:"Specific local arithmetic only. No actual orbit or forward invariant regenerated. Actual statements remain uncompiled Lean drafts."};
};