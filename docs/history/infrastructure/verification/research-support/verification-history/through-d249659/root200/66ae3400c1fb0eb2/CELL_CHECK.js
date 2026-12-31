return function calculate(){
 const ng=(x,lo,hi,y,a,b)=>a===Math.floor((x+lo)/10)&&hi===Math.floor((x+b)/10)&&y+10*(a+hi)===2*x+lo+b;
 const inverse=ys=>{let rows=[{q:[],lo:0,hi:0,low:[],far:[]}];for(const y of ys){let next=[];for(const r of rows)for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,r.lo,r.hi,y,a,b))next.push({q:[...r.q,x],lo:a,hi:b,low:[...r.low,a],far:[...r.far,b]});rows=next;}return rows;};
 const c=[],test=(name,pass)=>c.push({name,pass:!!pass});
 const chain=[[12,6,6,13,14],[6,3,3,6,17],[3,1,11,12,18]];
 const rows=chain.map(inverse);
 test("first SAME NG five",rows[0].length===1&&JSON.stringify(rows[0][0].q)===JSON.stringify(chain[1]));
 test("second SAME NG five",rows[1].length===1&&JSON.stringify(rows[1][0].q)===JSON.stringify(chain[2]));
 test("terminal NG five impossible",rows[2].length===0);
 const impossible=[];for(let x=0;x<19;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)if(ng(x,0,1,18,a,b))impossible.push({x,a,b});
 test("low0 high1 cannot emit18",impossible.length===0);
 return{schema:"p196.root200.p0-fifth-local-cells.v1",checked:c.length,failed:c.filter(x=>!x.pass).length,checks:c,chain,rows,impossible,qualification:"Local arithmetic only. Actual statements remain uncompiled Lean drafts."};
};