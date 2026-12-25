function forwardPrefix(s,e){let x=0;const low=s.map(a=>{const d=(a+x)%10;x=Math.floor((a+x)/10);return d;});let y=e;const high=Array(s.length);for(let i=s.length-1;i>=0;i--){high[i]=(s[i]+y)%10;y=Math.floor((s[i]+y)/10);}const g=y;return {p:low.map((d,i)=>d+(g===0?high[i]:(i===0?1:high[i-1]))),g};}
export { forwardPrefix };
