// Exact quotient11 mixed L+2/L+1 six-clock macro on 9 7^a 8^b 7^a 9.
const A=(c=0)=>[1,0,c],B=(c=0)=>[0,1,c],C=c=>[0,0,c];
const add=(u,v)=>u.map((x,i)=>x+v[i]),sub=(u,v)=>u.map((x,i)=>x-v[i]),min=u=>u[0]*7+u[1]*7+u[2];
const assert=(x,m)=>{if(!x)throw Error(m)};
const str=x=>[...x].map(d=>[Number(d),C(1)]),rep=(d,e)=>[[d,e]];
function words(){return [
 [...str('9'),...rep(7,A()),...rep(8,B()),...rep(7,A()),...str('9')],
 [...str('97'),...rep(5,A(-1)),...str('6'),...rep(7,B(-1)),...str('6'),...rep(5,A(-1)),...str('70')],
 [...str('163'),...rep(1,A(-2)),...str('24'),...rep(5,B(-2)),...str('42'),...rep(1,A(-2)),...str('361')],
 [...str('326'),...rep(2,A(-2)),...str('490'),...rep(1,B(-4)),...str('094'),...rep(2,A(-2)),...str('722')],
 [...str('553'),...rep(4,A(-2)),...str('881'),...rep(2,B(-4)),...str('179'),...rep(4,A(-3)),...str('5345')],
 [...str('10969'),...rep(8,A(-2)),...str('62'),...rep(4,B(-4)),...str('3579'),...rep(8,A(-4)),...str('9691')],
 [...str('20668'),...rep(7,A(-5)),...str('86496'),...rep(8,B(-5)),...str('69468'),...rep(7,A(-5)),...str('86602')]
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
 let top=prev+carry;assert(top>0&&top<=10,'true top product digit');
 return {tape,lead:top===10?1:top,offset:top===10?2:1};
}
function addWord(M,w,f){
 let pos=C(0);
 function term(e,c){let key=e.slice(0,2).join(','),k=e[2]+100;assert(k>=0,'scaling');M.set(key,(M.get(key)||0n)+BigInt(c)*10n**BigInt(k))}
 for(let [d,u] of [...w].reverse()){term(add(pos,u),f*d);term(pos,-f*d);pos=add(pos,u)}
}
let domains=0,checks=0;
for(let a of [5,6,null])for(let b of [5,6,null]){
 let W=words().map(w=>domain(w,a,b));domains++;
 let lens=W.map(w=>w.reduce((v,[d,u])=>add(v,u),C(0))),O=W.map(w=>carryTape(w).offset);
 assert(O.join('')==='2211111','actual quotient product offsets');
 for(let t=0;t<6;t++){let z=sub(add(lens[t+1],C(O[t+1])),add(lens[t],C(O[t])));assert(z[0]===0&&z[1]===0&&z[2]===Number('100010'[t]),'true n width calendar')}
 for(let t=0;t<=6;t++){
  let K=W[t],R=[...K].reverse(),{tape,lead,offset}=carryTape(K);
  if(t<6){let P=new Map();addWord(P,K,1);addWord(P,R,offset===2?10:1);addWord(P,tape,offset===2?-90:-9);
   if(offset===2)addWord(P,str('9'),-1);
   addWord(P,W[t+1],-1);
   assert([...P.values()].every(x=>x===0n),'symbolic transition '+[a,b,t]);checks++}
  if([2,6].includes(t)){let P=new Map();addWord(P,K,1);addWord(P,R,-1);
   assert(offset===1&&[...P.values()].every(x=>x===0n)&&tape.some(([d,u])=>d===1),'pal quotient but nonpal 11K')}
  else if(t===5){
   // Product high second digit2: leading quotient prefix10969 forces
   // carry through 6+9, then 9+0+1, then 0+1+1=2.
   // Product low second digit0: final quotient digits91 force 9+1=10.
   assert(K.slice(0,5).map(([d,u])=>d).join('')==='10969'&&K.slice(-4).map(([d,u])=>d).join('')==='9691','fixed mismatch guards');
  } else assert(lead!==K[K.length-1][0],'different actual endpoints');
 }
}
for(let [a,b] of [[5,5],[7,9]]){
 let vals=words().map(w=>BigInt(w.map(([d,u])=>String(d).repeat(u[0]*a+u[1]*b+u[2])).join(''))),n=11n*vals[0];
 for(let t=0;t<7;t++){let r=BigInt([...String(n)].reverse().join(''));assert(n===11n*vals[t]&&n!==r,'literal sanity');n+=r}
}
console.log(JSON.stringify({domains,checks,offsets:'2211111',calendar:'100010',widthGain:2,scope:'a,b>=5, finite palette return with both stocks losing5'}));
