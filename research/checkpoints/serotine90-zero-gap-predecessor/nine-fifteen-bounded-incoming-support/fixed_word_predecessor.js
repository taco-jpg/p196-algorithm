function onePairPredecessor(target,clock) {
 const W=target.length,L=W-clock,m=Math.floor(L/2);
 if(L<1)return null;
 let states=[{previous:0,low:0,high:clock,path:[]}];
 const counts=[];
 for(let i=0;i<(L%2?m+1:m);i++){
  const out=new Map();
  for(const st of states)for(let x=i===0?1:0;x<=18;x++)for(let nh=0;nh<=1;nh++){
   if(st.high!==Math.floor((x+nh)/10))continue;
   const nl=Math.floor((x+st.low)/10);
   const y=clock?(x+st.low)%10+(i===0?1:(st.previous+st.high)%10):(x+st.low)%10+(x+nh)%10;
   if(y!==target[i])continue;
   if(L%2&&i===m&&!(x%2===0&&nl===st.high&&nh===st.low))continue;
   if(L%2===0&&i===m-1&&nl!==nh)continue;
   const n={previous:clock?x:0,low:nl,high:nh,path:[...st.path,x]};
   out.set([n.previous,n.low,n.high].join(","),n);
  }
  states=[...out.values()];counts.push({i,states:states.length});
 }
 if(!states.length)return {exists:false,clock,width:L,counts};
 const h=states[0].path;
 const row=L%2?[...h,...h.slice(0,-1).reverse()]:[...h,...h.slice().reverse()];
 return {exists:true,clock,width:L,counts,row};
}
function canonicalDigitsDiv11(row) {
 const L=row.length,m=Math.floor(L/2),odd=L%2;
 if(odd&&row[m]%2!==0)return null;
 let states=new Map([[odd?((row[m]/2)*(m%2?-1:1)%11+11)%11:0,Array(L).fill(0)]]);
 for(let i=0;i<m;i++){
  const out=new Map(),x=row[i],wl=i%2?-1:1,wh=(L-1-i)%2?-1:1;
  for(const[res,ds]of states)for(let low=Math.max(0,x-9);low<=Math.min(9,x);low++){
   const high=x-low;if(i===0&&high===0)continue;
   const rr=((res+wl*low+wh*high)%11+11)%11;
   if(!out.has(rr)){const e=[...ds];e[i]=low;e[L-1-i]=high;out.set(rr,e);}
  }
  states=out;
 }
 const digits=states.get(0);if(!digits)return null;if(odd)digits[m]=row[m]/2;
 return digits;
}
function realizePairChain(row,count) {
 const d=canonicalDigitsDiv11(row);if(!d)return {div11_realization:false};
 let n=BigInt([...d].reverse().join("")),numbers=[],rows=[],clocks=[];
 for(let k=0;k<=count;k++){
  const ds=[...n.toString()].reverse().map(Number),r=ds.map((x,i)=>x+ds[ds.length-1-i]);
  numbers.push(n.toString());rows.push(r);
  if(k<count){const nn=n+BigInt(n.toString().split("").reverse().join(""));clocks.push(nn.toString().length-n.toString().length);n=nn;}
 }
 return {div11_realization:true,numbers,rows,clocks,mod11:numbers.map(x=>Number(BigInt(x)%11n)),mod9:numbers.map(x=>Number(BigInt(x)%9n))};
}
