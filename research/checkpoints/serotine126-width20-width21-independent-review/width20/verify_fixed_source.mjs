export function verifyWidth20(source,record) {
 const checks=[];function ck(name,ok,detail){checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);}
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function carry(q){const c=[0];for(let i=0;i<q.length;i++)c.push(Math.floor((q[i]+c[i])/10));return c;}
 function next(q){const c=carry(q),d=q.map((x,i)=>(x+c[i])%10);if(c.at(-1))d.push(c.at(-1));return d.map((x,i)=>x+d[d.length-1-i]);}
 const rows=Array.from({length:10},(_,k)=>{
  const p=new RegExp("private def row"+k+" \\(c : Fin 19\\) : List Nat :=\\s*\\((\\[\\[[\\s\\S]*?\\]\\]) : List \\(List Nat\\)\\)\\.getD c.val \\[\\]");
  const m=source.match(p);if(!m)throw Error("Missing row matrix"+k);const r=JSON.parse(m[1]);ck("19 rows stage "+k,r.length===19);return r;
 });
 const wi=JSON.parse(source.match(/private def witnessIndex \(c : Fin 19\) : Nat :=\s*\((\[[^\n]+\]) : List Nat\)/)[1]);
 ck("19 witness indices",wi.length===19);
 const pref=[7,4,9,9,9,1,9,9,9],summary=[];
 for(let c=0;c<19;c++){
  ck("complete initial middle pair "+c,eq(rows[0][c],[...pref,c,c,...pref.slice().reverse()]));
  for(let k=0;k<10;k++){const q=rows[k][c];ck("admissible row "+c+"/"+k,q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&0<=x&&x<=18&&x===q[q.length-1-i]&&(2*i!==q.length-1||x%2===0)));if(k<9)ck("folded transition "+c+"/"+k,eq(next(q),rows[k+1][c]));}
  const last=rows[9][c],i=wi[c];ck("terminal width23 "+c,last.length===23);
  ck("terminal high witness "+c,0<=i&&i<last.length&&10<=last[i],{index:i,value:last[i]});
  summary.push({middle:c,width:last.length,index:i,value:last[i]});
 }
 ck("recorded middle range",eq(record.middle_values,Array.from({length:19},(_,i)=>i)));
 return {checks,rows:190,transitions:171,coefficients:rows.flat().reduce((n,r)=>n+r.length,0),terminal_witnesses:summary};
}
