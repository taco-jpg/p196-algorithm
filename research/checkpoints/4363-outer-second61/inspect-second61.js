// Independent offsets; no phase-period equality. Input pinned below.
// Representative witnesses are not unique carry claims.
function inspectSecond61(rows) {
const norm=(xs,c)=>{const digits=[];for(const x of xs){digits.push((x+c)%10);c=Math.floor((x+c)/10);}return[digits,c];};
const row=t=>rows[t%8], cut=t=>Math.floor((t+3)/4), advance=t=>t%4===0?1:0;
const low=(t,j)=>{const a=row(t),c=norm(a.concat(a),0)[1];return norm(a.slice(0,j%20),c)[1];};
const high=(t,j)=>{const a=row(t),b=[...a].reverse(),c=norm(b.concat(b),0)[1];return norm(a.slice(j%20).reverse(),c)[1];};
const hd=(t,j)=>(row(t)[j%20]+high(t,j+1))%10;
const heads=t=>t%80===25?[6,8]:t%80===26?[12,17]:t%80===27?[9,14]:t%80===45?[4,9]:[row(t)[cut(t)%20]];
const next=(t,a,c)=>{const lo=norm(a,low(t,cut(t)))[0],hi0=norm([...a].reverse(),c);if(hi0[1]!==high(t,cut(t)))return null;const hi=hi0[0].reverse(),raw=a.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?hd(t,cut(t)+19):hi[i-1]));if(advance(t)&&raw[0]!==row((t+1)%240)[cut(t)%20])return null;const out=raw.slice(advance(t));if(out.some(x=>x<0||x>18)||!heads(t+1).includes(out[0]))return null;return out;};
const result=[];
for(const start of [61,141,221]){let s=heads(start).flatMap(x=>Array.from({length:19},(_,y)=>({p:[x,y],y,c:[],w:[[x,y]]})));let counts=[s.length],attempts=0;for(let t=start;t<start+4;t++){const m=new Map();for(const a of s)for(const c of [0,1]){attempts++;const p=next(t,a.p,c);if(p&&!m.has([a.y,...p].join(",")))m.set([a.y,...p].join(","),{p,y:a.y,c:[...a.c,c],w:[...a.w,p]});}s=[...m.values()];counts.push(s.length);}result.push({start,heads:Array.from({length:5},(_,i)=>heads(start+i)),counts,attempts,s});}
return result;
}
