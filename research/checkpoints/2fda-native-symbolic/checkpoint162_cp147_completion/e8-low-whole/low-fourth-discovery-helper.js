function exactSixPredecessors(word) {
  const carry=(a,x)=>Math.floor((a+x)/10), low=(a,x)=>(a+x)%10;
  const nMemo=new Map(), gMemo=new Map();
  function ng(i,x,y) {
    const key=i+","+x+","+y;
    if(nMemo.has(key)) return nMemo.get(key);
    if(i===word.length) return [[]];
    const rows=[];
    for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(carry(a,z)===y && word[i]===low(a,x)+low(a,z))
        for(const tail of ng(i+1,carry(a,x),z)) rows.push([a,...tail]);
    nMemo.set(key,rows); return rows;
  }
  function gr(i,prev,x,y) {
    const key=i+","+prev+","+x+","+y;
    if(gMemo.has(key)) return gMemo.get(key);
    if(i===word.length) return (carry(prev,0)===y || carry(prev,1)===y)?[[]]:[];
    const rows=[];
    for(let a=0;a<19;a++) for(let z=0;z<2;z++)
      if(carry(prev,z)===y && word[i]===low(a,x)+low(prev,z))
        for(const tail of gr(i+1,a,carry(a,x),z)) rows.push([a,...tail]);
    gMemo.set(key,rows); return rows;
  }
  const rows=ng(0,0,0).filter(s=>s.length>0&&s[0]>0);
  if(word.length && 0<word[0] && word[0]<=10) {
    const a=word[0]<=9?word[0]+9:9;
    for(const tail of gr(1,a,carry(a,0),1)) rows.push([a,...tail]);
  }
  return rows;
}
