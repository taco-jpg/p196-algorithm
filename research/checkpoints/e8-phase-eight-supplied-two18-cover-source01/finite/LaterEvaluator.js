function phase8LocalPrefixReduction(){
 const key=x=>x.join(",");
 const high=(row,tail)=>{const h=Array(5);h[4]=tail;for(let j=3;j>=0;j--)h[j]=Math.floor((row[j]+h[j+1])/10);return h;};
 const step=(row,u,tail)=>{const h=high(row,tail),l=[u%2];for(let j=0;j<4;j++)l[j+1]=Math.floor((row[j]+l[j])/10);return {row:row.map((a,j)=>(a+l[j])%10+(u%2===0?((j===0?0:row[j-1])+h[j])%10:(a+h[j+1])%10)),h,l};};
 const allowed=(row,u,h)=>{
  if(u===8&&!(row[0]<=7||(10<=row[0]&&row[0]<=16)))return false;
  if(u===9&&!((row[0]<=3&&h[1]===0)||(4<=row[0]&&row[0]<=7&&h[1]===1)))return false;
  if(u===11&&!((row[0]===1||row[0]===3)?h[1]===0:(row[0]===5||row[0]===7)&&h[1]===1))return false;
  if(u===13&&!((row[0]===3&&h[1]===0)||(row[0]===7&&h[1]===1)))return false;
  if(u===15&&!(row[0]===7&&h[1]===1))return false;
  if([9,11,13].includes(u)&&h[0]!==0)return false;
  return true;
 };
 const rows=[];
 for(let a=0;a<=18;a++)for(let b=0;b<=18;b++){
  let frontier=new Map([[key([a,b,18,18]),{row:[a,b,18,18],rows:[[a,b,18,18]],tails:[]}]]);
  const sizes=[];
  for(let u=8;u<15;u++){
   const next=new Map();
   for(const v of frontier.values())for(let tail=0;tail<2;tail++){
    const s=step(v.row,u,tail);
    if(!allowed(v.row,u,s.h))continue;
    next.set(key(s.row),{row:s.row,rows:v.rows.concat([s.row]),tails:v.tails.concat([tail])});
   }
   frontier=next;sizes.push(frontier.size);
  }
  const terminals=[];
  for(const v of frontier.values())for(let tail=0;tail<2;tail++)if(allowed(v.row,15,high(v.row,tail)))terminals.push({...v,terminal_tail:tail,terminal_high:high(v.row,tail)});
  if(terminals.length)rows.push({a,b,sizes,terminal_count:terminals.length,witness:terminals[0]});
 }
 return {schema:"p196.phase8.supplied-two18.local-prefix-investigation.v1",scope:"Necessary scalar projection only; each boundary scan remains a separate actual-row obligation; no realization claim.",phases:[8,15],pairs:rows};
}
