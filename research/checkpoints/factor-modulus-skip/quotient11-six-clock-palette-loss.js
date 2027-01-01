// Exact symbolic quotient11 six-clock macro. Word exponent variables a,b>=4.
const A=(c=0)=>[1,0,c],B=(c=0)=>[0,1,c],C=c=>[0,0,c];
const add=(u,v)=>u.map((x,i)=>x+v[i]),sub=(u,v)=>u.map((x,i)=>x-v[i]),min=u=>u[0]*6+u[1]*6+u[2];
const assert=(x,m)=>{if(!x)throw Error(m)};
const str=x=>[...x].map(d=>[Number(d),C(1)]),rep=(d,e)=>[[d,e]];
function words(){return [
 [...rep(2,A()),...rep(6,B()),...rep(2,A())],
 [...rep(4,A(-1)),...str('52'),...rep(3,B(-1)),...rep(4,A())],
 [...rep(8,A(-1)),...str('95'),...rep(6,B(-2)),...str('59'),...rep(8,A(-1))],
 [...str('16'),...rep(7,A(-2)),...str('91'),...rep(3,B(-2)),...str('19'),...rep(7,A(-1))],
 [...str('84'),...rep(5,A(-3)),...str('714'),...rep(6,B(-3)),...str('417'),...rep(5,A(-3)),...str('48')],
 [...str('159'),...rep(1,A(-3)),...str('528'),...rep(3,B(-4)),...str('2934'),...rep(1,A(-4)),...str('097')],
 [...str('850'),...rep(2,A(-4)),...str('5821'),...rep(6,B(-4)),...str('1285'),...rep(2,A(-4)),...str('058')]
]}
function domain(w,a,b){return w.map(([d,u])=>[d,[a===null?u[0]:0,b===null?u[1]:0,u[2]+(a===null?0:a*u[0])+(b===null?0:b*u[1])]]).filter(([d,u])=>{assert(min(u)>=0,'negative length');if(min(u)===0)assert(u[0]===0&&u[1]===0,'uncertain zero');return min(u)>0})}
function carryTape(w){
 let prev=0,carry=0,tape=[];
 for(let [d,u] of [...w].reverse()){
  carry=+(d+prev+carry>=10);tape.push([carry,C(1)]);
  let v=sub(u,C(1));if(min(v)>0){carry=+(2*d+carry>=10);tape.push([carry,v])}
  else assert(v[0]===0&&v[1]===0&&v[2]===0,'uncertain last carry');
  prev=d;
 }
 assert(prev+carry>0&&prev+carry<=9,'actual product has exactly one extra digit');
 return {tape,lead:prev+carry};
}
// Multiply word value by9 and common 10^100, clearing constant negative exponents.
function addWord(M,w,f){
 let pos=C(0);
 function term(e,c){let key=e.slice(0,2).join(','),k=e[2]+100;assert(k>=0,'scaling');M.set(key,(M.get(key)||0n)+BigInt(c)*10n**BigInt(k))}
 for(let [d,u] of [...w].reverse()){term(add(pos,u),f*d);term(pos,-f*d);pos=add(pos,u)}
}
let domains=0,checks=0;
for(let a of [4,5,null])for(let b of [4,5,null]){
 let W=words().map(w=>domain(w,a,b));domains++;
 let lens=W.map(w=>w.reduce((v,[d,u])=>add(v,u),C(0)));
 for(let t=0;t<6;t++){let z=sub(lens[t+1],lens[t]);assert(z[0]===0&&z[1]===0&&z[2]===Number('001010'[t]),'true width calendar')}
 for(let t=0;t<=6;t++){
  let K=W[t],R=[...K].reverse(),{tape,lead}=carryTape(K);
  if(t<6){let P=new Map();addWord(P,K,1);addWord(P,R,1);addWord(P,tape,-9);addWord(P,W[t+1],-1);
   assert([...P.values()].every(x=>x===0n),'symbolic quotient transition '+[a,b,t]);checks++}
  if([0,2,4,6].includes(t)){let P=new Map();addWord(P,K,1);addWord(P,R,-1);
   assert([...P.values()].every(x=>x===0n)&&tape.some(([d,u])=>d===1),'pal quotient but nonpal 11K')}
  else if(t===1){let P=new Map();addWord(P,K,1);addWord(P,R,-1);assert(!tape.some(([d,u])=>d===1),'no multiplier carries');
   assert(K[0][0]===4&&K[1][0]===5&&R[0][0]===4,'first mismatch');
   assert([...P.values()].some(x=>x!==0n),'different polynomial')}
  else assert(lead!==K[K.length-1][0],'different actual endpoints');
 }
}
for(let [a,b] of [[4,4],[7,9]]){
 let vals=words().map(w=>BigInt(w.map(([d,u])=>String(d).repeat(u[0]*a+u[1]*b+u[2])).join(''))),n=11n*vals[0];
 for(let t=0;t<7;t++){let r=BigInt([...String(n)].reverse().join(''));assert(n===11n*vals[t]&&n!==r,'literal sanity');n+=r}
}
console.log(JSON.stringify({domains,checks,calendar:'001010',widthGain:2,scope:'a,b>=4, finite palette return with both stocks losing4'}));
