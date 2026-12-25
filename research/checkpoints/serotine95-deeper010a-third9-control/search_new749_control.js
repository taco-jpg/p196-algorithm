function rev10(n){return BigInt(n.toString().split("").reverse().join(""));}
function digits10(n){return n.toString().split("").reverse().map(Number);}
function foldedOf(n){const d=digits10(n);return d.map((a,i)=>a+d[d.length-1-i]);}
function firstPalRun(n,limit=10){
 const values=[n.toString()],digits=[digits10(n)],columns=[foldedOf(n)],clocks=[];
 let first=n===rev10(n)?0:null;
 for(let t=0;t<limit;t++){
  const next=n+rev10(n);
  clocks.push(next.toString().length>n.toString().length?1:0);
  n=next;values.push(n.toString());digits.push(digits10(n));columns.push(foldedOf(n));
  if(first===null&&n===rev10(n))first=t+1;
 }
 return {values,digits,columns,widths:digits.map(x=>x.length),clocks,first_palindrome:first};
}
function seedFor(q,require11){
 const L=q.length,pairs=Math.floor(L/2),powers=Array.from({length:L},(_,i)=>10n**BigInt(i));
 let frontier=new Map([[0,0n]]);
 if(L%2){const v=BigInt(q[pairs]/2)*powers[pairs];frontier=new Map([[Number(v%11n),v]]);}
 for(let i=0;i<pairs;i++){
  const next=new Map(),j=L-1-i;
  for(let a=Math.max(0,q[i]-9);a<=Math.min(9,q[i]);a++){
   const b=q[i]-a;if(i===0&&b===0)continue;
   const v=BigInt(a)*powers[i]+BigInt(b)*powers[j];
   for(const [r,n] of frontier){const x=n+v,k=Number(x%11n);
    if(!next.has(k)||x<next.get(k))next.set(k,x);}
  }
  frontier=next;
 }
 if(require11)return frontier.get(0)??null;
 return [...frontier.values()].reduce((a,b)=>a<b?a:b);
}
function new749ControlSearch(){
 const required=[[7,4,9],[14,8,18],[5,13,17],[11,7,16],[2,9,14],[5,9,9],[11,9,9]];
 const clock=[0,1,0,1,0,0,1,0,0,0],hits=[],stats=[];
 for(let L=8;L<=12;L++){
  let generated=0,mod3eligible=0,matched=0,div11=0;
  const half=Math.ceil(L/2);
  for(const fourth of [2,4,6,8,9]){
   const prefix=[7,4,9,fourth];
   function visit(v){
    if(v.length<half){
     const i=v.length;
     for(let x=0;x<=18;x++)if(!(L%2&&i===half-1&&x%2))visit(v.concat([x]));
     return;
    }
    generated++;
    const q=v.concat(v.slice(0,Math.floor(L/2)).reverse());
    if(q.length!==L)throw new Error("width");
    if(q.reduce((a,b)=>a+b,0)%3===0)return;
    mod3eligible++;
    const seed=seedFor(q,false),run=firstPalRun(seed);
    if(run.first_palindrome!==10||run.clocks.some((x,i)=>x!==clock[i]))return;
    if(required.some((r,t)=>r.some((x,i)=>run.columns[t][i]!==x)))return;
    if(run.columns[9].some(x=>x>9))return;
    matched++;
    const n11=seedFor(q,true);
    if(n11===null)return;
    const full=firstPalRun(n11);
    if(full.first_palindrome!==10||full.clocks.some((x,i)=>x!==clock[i])||
       full.columns[0].some((x,i)=>x!==q[i])||n11%11n!==0n||n11%3n===0n)throw new Error("decomposition changed control");
    div11++;
    hits.push({L,seed:n11.toString(),seed_mod99:Number(n11%99n),prefix:q.slice(0,4),
      incoming1199_fourth:full.columns[6][3],...full});
   }
   visit(prefix);
  }
  stats.push({L,generated,mod3eligible,matched,div11});
 }
 return {status:"COMPUTATIONAL_ORDINARY_CONTROLS_LEAN_PENDING",scope:"NEW initial749 third9 and the newly derived fourth support; widths8..12 only",old_controls_reused_or_retested:false,clock:clock.join(""),stats,hits};
}
