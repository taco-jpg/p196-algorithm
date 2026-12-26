function digits10(n){return [...n.toString()].reverse().map(Number);}
function reverse10(n){return BigInt([...n.toString()].reverse().join("")); }
function rowOf(n){const d=digits10(n);return d.map((x,i)=>x+d[d.length-1-i]);}
function canonicalForEvenRow(row){
 const L=row.length;if(L%2)throw Error("even only");
 let dp=new Map([[0,[]]]);
 for(let i=0;i<L/2;i++){
  const x=row[i],next=new Map();
  for(const [r,path]of dp)for(let lo=Math.max(0,x-9);lo<=Math.min(9,x);lo++){
   const hi=x-lo;if(i===0&&hi===0)continue;
   const nr=((r+(i%2?-1:1)*(lo-hi))%11+11)%11;
   if(!next.has(nr))next.set(nr,[...path,lo]);
  }dp=next;
 }
 if(!dp.has(0))throw Error("no div11 representation");
 const low=dp.get(0),ds=Array(L).fill(0);
 for(let i=0;i<L/2;i++){ds[i]=low[i];ds[L-1-i]=row[i]-low[i];}
 const n=BigInt([...ds].reverse().join(""));
 if(n%11n!==0n||JSON.stringify(rowOf(n))!==JSON.stringify(row))throw Error("canonical mismatch");
 return n;
}
function verifyIncomingControl(w){
 const half=w.path.slice(0,23),srow=[...half,...[...half].reverse()];
 if(w.path[23]!==w.path[22])throw Error("source center symmetry");
 const values=[canonicalForEvenRow(srow)];
 for(let i=0;i<11;i++)values.push(values[i]+reverse10(values[i]));
 const ds=values.map(digits10),rows=values.map(rowOf),widths=ds.map(x=>x.length);
 const clocks=widths.slice(1).map((x,i)=>x-widths[i]);
 const expectedR=[...w.rpath,...w.rpath.slice(0,-1).reverse()];
 const checks={
  source_row:JSON.stringify(rows[0])===JSON.stringify(srow),
  supplied_r_row:JSON.stringify(rows[1])===JSON.stringify(expectedR),
  widths:JSON.stringify(widths)===JSON.stringify([46,47,47,48,48,48,48,49,50,50,50,50]),
  clocks:JSON.stringify(clocks)===JSON.stringify([1,0,1,0,0,0,1,1,0,0,0]),
  heads:JSON.stringify(rows.slice(0,6).map(x=>x[0]))===JSON.stringify([14,5,10,1,2,4]),
  p1:rows[5][1]===9,
  target_head:JSON.stringify(rows[6].slice(0,3))===JSON.stringify([9,9,10]),
  target_nines:rows[6].slice(3,17).every(x=>x===9),
  target_tail:JSON.stringify(rows[6].slice(17,24))===JSON.stringify([4,17,16,5,9,13,2]),
  all_div11:values.every(n=>n%11n===0n),
  all_nonzero_mod3:values.every(n=>n%3n!==0n),
  all_nonpalindrome:values.every(n=>n!==reverse10(n))
 };
 if(!Object.values(checks).every(Boolean))throw Error("failed control "+JSON.stringify(checks));
 return {values:values.map(String),digits:ds,rows,widths,clocks,mod11:values.map(n=>Number(n%11n)),mod3:values.map(n=>Number(n%3n)),checks,j:17,source_path:w.path};
}
function completeIncomingControl(w){
 const c=verifyIncomingControl(w),carry=[],output=[],next=[];
 for(let n=0;n<11;n++){
  const row=c.rows[n],ca=[0],ds=[];
  for(let i=0;i<row.length;i++){const z=row[i]+ca[i];ds.push(z%10);ca.push(Math.floor(z/10));}
  if(ca[row.length])ds.push(ca[row.length]);
  const nr=ds.map((x,i)=>x+ds[ds.length-1-i]);
  if(JSON.stringify(ds)!==JSON.stringify(c.digits[n+1])||JSON.stringify(nr)!==JSON.stringify(c.rows[n+1]))throw Error("full physical join");
  carry.push(ca);output.push(ds);next.push(nr);
 }
 const admissible=c.rows.map(row=>row.length>0&&row[0]>0&&row.every((x,i)=>x<=18&&x===row[row.length-1-i]&&(i!==row.length-1-i||x%2===0)));
 if(!admissible.every(Boolean))throw Error("admissibility");
 return {...c,carry,normalization_digits:output,next_columns:next,admissible,all_eleven_complete_physical_joins:true,status:"COMPUTATIONAL_CONTROL_ONLY_NOT_LEAN_VERIFIED"};
}
function verifyFullF8(w){const c=completeIncomingControl(w),e=c.rows[8],h=c.rows[9],k=c.rows[10],m=c.rows[11];const f8={e18:e[18]===8,e19:e[19]===9,nines:e.slice(19,24).every(x=>x===9),e24:e[24]===10,h24:h[24]===1,k24:k[24]===3,m24:m[24]===7,all_m_at_most9:m.every(x=>x<=9),three_NG:c.clocks.slice(8,11).every(x=>x===0)};if(!Object.values(f8).every(Boolean))throw Error("F8");return {...c,f8};}
