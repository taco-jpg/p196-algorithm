
// Reconstruct actual whole words from saved product parents and finite witnesses.
// No state census is run here.
function reconstructAddedIncomingControls(product) {
 const parent=new Map(product.parents),depth=new Map(product.depths);
 const prefixMaps=product.prefix.slice(1).map(z=>new Map(z.witnesses.map(e=>[e[1],e])));
 const tailMaps=product.tail.map(z=>new Map(z.witnesses.map(e=>[e[1],e])));
 const val=a=>a.reduce((n,x,i)=>n+BigInt(x)*10n**BigInt(i),0n);
 const digs=n=>n.toString().split("").reverse().map(Number);
 const pairs=d=>d.map((x,i)=>x+d[d.length-1-i]);
 const info=q=>{const c=[0],o=[];for(const x of q){const z=x+c[c.length-1];o.push(z%10);c.push(Math.floor(z/10));}
  const end=c[c.length-1],nd=end?o.concat(end):o;return {carry:c,output:o,terminal:end,nextDigits:nd,nextColumns:pairs(nd)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const result=[];
 for(const survivor of product.survivors){
  let key=survivor.key;const tail=[];
  for(let i=5;i>=0;i--){const e=tailMaps[i].get(key);if(!e)throw Error("tail parent");tail.push(e);key=e[0];}
  tail.reverse();const nine=[];const j=14+depth.get(key);
  while(parent.get(key)!==null){
   const e=parent.get(key);if(!e)throw Error("nine parent");nine.push([e[0],key,e[1],e[2]]);key=e[0];
  }
  nine.reverse();const prefix=[];
  for(let i=12;i>=0;i--){const e=prefixMaps[i].get(key);if(!e)throw Error("prefix parent");prefix.push(e);key=e[0];}
  prefix.reverse();const all=prefix.concat(nine,tail);
  if(all.length!==j+5)throw Error("half length");
  const tHalf=[8,...all.map(e=>e[2])],sHalf=[16,...all.map(e=>e[3])];
  const full=h=>h.concat(h.slice(0,-1).reverse());
  const t=full(tHalf),s=full(sHalf);
  const d=Array(t.length).fill(0);
  for(let i=0;i<Math.floor(t.length/2);i++){d[i]=Math.max(0,t[i]-9);d[t.length-1-i]=t[i]-d[i];}
  d[Math.floor(t.length/2)]=tHalf[tHalf.length-1]/2;
  if(d.some(x=>!Number.isInteger(x)||x<0||x>9)||d[d.length-1]===0)throw Error("canonical realization");
  const numbers=[val(d)],digits=[d],rows=[pairs(d)],infos=[];
  for(let i=0;i<12;i++){const z=info(rows[i]);infos.push(z);digits.push(z.nextDigits);numbers.push(val(z.nextDigits));rows.push(z.nextColumns);}
  const widths=digits.map(x=>x.length),clocks=infos.map(x=>x.terminal);
  const T=rows[7],e=rows[9],m=rows[12],v=j+7;
  const check={
   t:same(rows[0],t),s:same(rows[1],s),j_ge14:j>=14,
   clocks:same(clocks,[0,1,0,1,0,1,0,1,1,0,0,0]),
   head:same(T.slice(0,3),[9,9,10]),
   nines:T.slice(3,j).every(x=>x===9),
   tail:same(T.slice(j,j+7),[4,17,16,5,9,13,2]),
   width:rows[6].length===2*j+14,
   ancestry_heads:rows[0][0]===8&&rows[1][0]===16&&rows[2][0]===7&&rows[3][0]===15&&rows[4][0]===6&&rows[5][0]===13&&rows[6][0]===4,
   a3:rows[4][3]===9,b3:rows[5][3]===9,p3:rows[6][3]===9,
   f8:e[j+1]===8,e_nines:e.slice(j+2,v).every(x=>x===9),exit:e[v]===10,
   later_centre:same([rows[10][v],rows[11][v],rows[12][v]],[1,3,7]),
   final_small:m.every(x=>x<=9),
   numeric:numbers.slice(0,-1).every((n,i)=>n+BigInt(n.toString().split("").reverse().join(""))===numbers[i+1]),
   admissible:rows.every(q=>q[0]>0&&q.every((x,i)=>x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0)))
  };
  if(Object.values(check).some(x=>!x))throw Error("physical reconstruction "+survivor.key+" "+JSON.stringify(check));
  result.push({key:survivor.key,old_six_key:survivor.old_six_key,j,v,tHalf,sHalf,
   numbers:numbers.map(String),digits,rows,widths,clocks,
   mod11:numbers.map(n=>Number(n%11n)),mod9:numbers.map(n=>Number(n%9n)),check});
 }
 return {schema:"p196-added-t-product-full-controls-v1",status:"COMPUTATIONAL_ONLY",count:result.length,controls:result};
}
