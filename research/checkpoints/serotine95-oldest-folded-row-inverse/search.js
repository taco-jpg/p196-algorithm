function oldestFoldedNoGrowthSearch(seed) {
  const digits=n=>Array.from(String(n),Number).reverse();
  const rev=n=>BigInt(String(n).split("").reverse().join(""));
  const d=digits(seed),L=d.length,q=d.map((x,i)=>x+d[L-1-i]);
  let states=[{low:0,high:0,p:[]}];const layers=[];
  for(let i=0;i<Math.floor(L/2);i++){
    const next=new Map();const transitions=[];
    for(const st of states)for(let a=0;a<=18;a++)for(let b=0;b<=1;b++){
      if(i===0&&a===0)continue;
      const low=Math.floor((a+st.low)/10);
      if(Math.floor((a+b)/10)!==st.high)continue;
      if((a+st.low)%10+(a+b)%10!==q[i])continue;
      const key=low+","+b;
      transitions.push({from:[st.low,st.high],a,to:[low,b]});
      if(!next.has(key))next.set(key,{low,high:b,p:[...st.p,a]});
    }
    layers.push({i,target:q[i],incoming:states.map(s=>[s.low,s.high]),transitions,outgoing:[...next.values()].map(s=>[s.low,s.high])});
    states=[...next.values()];
  }
  const terminal=states.find(s=>s.low===s.high);
  if(L%2)throw Error("Odd center requires a separate center check");
  if(!terminal)return{seed:String(seed),L,q,layers,found:false};
  const p=[...terminal.p,...terminal.p.slice().reverse()],e=Array(L).fill(0);
  for(let i=0;i<L/2;i++){let lo=Math.min(9,p[i]),hi=p[i]-lo;if(i===0&&hi===0){hi=1;lo=p[i]-1;}e[i]=lo;e[L-1-i]=hi;}
  const predecessor=BigInt(e.slice().reverse().join("")),sameFolded=predecessor+rev(predecessor);
  const outd=digits(sameFolded),outq=outd.map((x,i)=>x+outd[outd.length-1-i]);
  let x=predecessor,firstPalindrome=null;const orbit=[];
  for(let t=0;t<=20;t++){orbit.push(String(x));if(x===rev(x)){firstPalindrome=t;break;}x+=rev(x);}
  return{seed:String(seed),L,q,layers,found:true,p,digits:e,predecessor:String(predecessor),image:String(sameFolded),output_columns:outq,columns_match:JSON.stringify(outq)===JSON.stringify(q),merged_future:sameFolded+rev(sameFolded)===seed+rev(seed),firstPalindrome,orbit};
}
