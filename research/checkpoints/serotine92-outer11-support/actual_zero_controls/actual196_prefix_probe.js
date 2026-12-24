function inspectActualZeroBranch(maxSteps){
 const reverse=n=>BigInt(n.toString().split("").reverse().join(""));
 const pair=n=>{const d=n.toString().split("").reverse().map(Number);return d.map((a,i)=>a+d[d.length-1-i]);};
 const low=s=>Math.floor(s/2),high=s=>s%2,first=p=>p%4,second=p=>Math.floor(p/4),out=(x,p,q)=>(x+low(p))%10+(x+high(q))%10;
 const edge=(x,p,q)=>{const a=first(p),b=first(q),c=second(p),d=second(q),y=out(x,a,b),z=out(y,c,d);return Math.floor((x+low(a))/10)===low(b)&&Math.floor((x+high(b))/10)===high(a)&&Math.floor((y+low(c))/10)===low(d)&&Math.floor((y+high(d))/10)===high(c)&&z<=9;};
 const paths=labels=>{let arr=[[0]];for(const x of labels){const b=[];for(const p of arr)for(let q=0;q<16;q++)if(edge(x,p.at(-1),q))b.push([...p,q]);arr=b;}return arr;};
 let x=196n;const window=[],found={},prefixSeen={},counts={prefix1710:0,prefix1711:0,threeZeroQ110:0,literalClock0001000:0,fourForwardEdges:0};let steps=0;
 for(let t=0;t<=maxSteps;t++){const y=x+reverse(x),g=Number(y.toString().length>x.toString().length),p=pair(x);window.push({time:t,n:x.toString(),width:x.toString().length,prefix:p.slice(0,8),carry:g});if(window.length>8)window.shift();if(p[0]===1&&p[1]===7&&(p[2]===10||p[2]===11)){counts[p[2]===10?"prefix1710":"prefix1711"]++;prefixSeen[p[2]]??={time:t,n:x.toString(),prefix:p.slice(0,8)};}if(window.length===8){const u=window[0],q=window[3],clock=window.slice(0,7).map(r=>r.carry).join("");if(u.prefix[0]===1&&u.prefix[1]===7&&[10,11].includes(u.prefix[2])&&clock.startsWith("000")&&q.prefix[0]===11&&q.prefix[1]===0){counts.threeZeroQ110++;if(clock==="0001000"){counts.literalClock0001000++;const ps=paths(window[4].prefix.slice(0,4));if(ps.length){counts.fourForwardEdges++;found[u.prefix[2]]??={Utime:u.time,Qtime:q.time,rows:window.map(r=>({...r})),sharedFourEdgePaths:ps,palindromeAtTimeUPlus7:BigInt(window[7].n)===reverse(BigInt(window[7].n))};}}}}steps=t;x=y;if(found[10]&&found[11])break;}
 return{status:"COMPUTATIONAL_ONLY_ACTUAL196",maxSteps,processedThrough:steps,counts,prefixSeen,found,scope:"Exact actual196 seed and numeric steps; full0001000 clock and accepted four-edge necessary prefix relation; no palindrome conclusion or unbounded exclusion."};
}

process.stdout.write(JSON.stringify(inspectActualZeroBranch(10000),null,2)+"\n");
