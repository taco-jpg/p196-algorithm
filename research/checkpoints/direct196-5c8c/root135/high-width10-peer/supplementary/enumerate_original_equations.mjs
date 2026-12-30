export function enumerateLocal(target) {
 const rows=[];
 for(const growing of [false,true]){
  function visit(i,source,low,upper){
   if(i===target.length){rows.push({mode:growing?'G':'NG',source,low,upper});return;}
   for(let x=i===0?1:0;x<=18;x++)for(let next=0;next<=1;next++){
    if(Math.floor((x+next)/10)!==upper[i])continue;
    const lower=Math.floor((x+low[i])/10);
    if(lower>1)continue;
    const value=growing?(i===0?1+x%10:(x+low[i])%10+(source[i-1]+upper[i])%10):(x+low[i])%10+(x+next)%10;
    if(value!==target[i])continue;
    visit(i+1,source.concat(x),low.concat(lower),upper.concat(next));
   }
  }
  visit(0,[],[0],[growing?1:0]);
 }
 return rows;
}
