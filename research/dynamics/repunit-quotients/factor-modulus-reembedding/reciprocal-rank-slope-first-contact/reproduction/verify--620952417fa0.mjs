console.log(JSON.stringify((()=>{
const rev=n=>BigInt(String(n).split('').reverse().join(''));
function raw(n){let s=String(n);return{q:[...s.slice(0,s.length>>1)].map((x,i)=>+x+ +s.at(-1-i)),c:s.length%2?2*+s[s.length>>1]:null,width:s.length}}
function num(k,d){let Q=10n**BigInt(k),r=2*k+6,U=11n*Q*Q/10n+99n*BigInt(d)*(Q*Q-1n)/999n;return(10n**BigInt(r)-1n)*U}
function tar(k,d){let q=[];for(let i=0;i<2*k/3;i++)q.push(9+d,9,9-d);q[0]++;q[q.length-1]--;return{q:q.concat([18,18,18]),c:null}}
function ports(row){let q=row.q,m=q.length,L=[0],H=Array(m+1).fill(0);for(let i=0;i<m;i++)L.push((q[i]+L[i])/10|0);H[m]=row.c===null?L[m]:(row.c+L[m])/10|0;for(let i=m-1;i>=0;i--)H[i]=(q[i]+H[i+1])/10|0;return{L,H}}
function run(k,d){let N=num(k,d),G=0,rows=[],unsafe=false;while(G<11){let x=raw(N),y=N+rev(N),g=+(String(y).length>x.width);if(x.width!==4*k+7+G)throw Error("width");if(N===rev(N)){unsafe=true;break}rows.push({...x,g,N:String(N)});if(g!==ports({...x,g}).H[0])throw Error("clock");N=y;G+=g;if(rows.length>56)throw Error("growth bound")}let end=raw(N),hits=[];if(N===rev(N))unsafe=true;if(G===11)for(let e=-8;e<=8;e++)if(end.c===null&&String(end.q)===String(tar(k+3,e).q))hits.push(e);return{rows,end,G,unsafe,hits}}
let endpointMap={},exceptions=[];for(let k of [12,15,18,21])for(let d=2;d<=7;d++){let r=run(k,d);endpointMap[k+','+d]=r.end;exceptions.push({k,d,clocks:r.rows.length,G:r.G,unsafe:r.unsafe,hits:r.hits,head:r.end.q.slice(0,3),tail:r.end.q.slice(-3)})}
let waves=[];for(let d=2;d<=7;d++){let k=24,r=run(k,d),c=24,wide=raw(num(k+3,d)),q=r.rows[0].q,pump=u=>[...u.slice(0,c),...u.slice(c,c+6),...u.slice(c)];if(String(pump(q))!==String(wide.q)||wide.c!==r.rows[0].c)throw Error("initial pump");let cutRows=[];
for(let t=0;t<r.rows.length;t++){let row=r.rows[t],u=row.q,{L,H}=ports(row);if(c+6>=u.length||L[c]!=L[c+6]||H[c]!=H[c+6])throw Error("ports");
let delay=(u[c-1]+H[c])%10,delay2=(u[c+5]+H[c+6])%10;if(row.g&& delay!=delay2)throw Error("delay");
let lo=u.map((x,i)=>(x+L[i])%10),hi=u.map((x,i)=>(x+H[i+1])%10),z=row.g?[1+lo[0],...hi.slice(0,-1).map((x,i)=>x+lo[i+1])]:lo.map((x,i)=>x+hi[i]);
if(row.g&&row.c!==null)z.push(hi[u.length-1]+(row.c+L[u.length])%10);
let nxt=t+1<r.rows.length?r.rows[t+1]:r.end;if(String(z)!==String(nxt.q))throw Error("raw arithmetic");
cutRows.push({t,g:row.g,c:row.c,l:L[c],h:H[c],delay:row.g?delay:null,loop:u.slice(c,c+6)});
}
if(r.end.q[1]===9)throw Error("head no-return gate");
let wideReplay=run(k+3,d);if(wideReplay.rows.length!==r.rows.length||wideReplay.rows.some((x,i)=>String(x.q)!==String(pump(r.rows[i].q))||x.c!==r.rows[i].c||x.g!==r.rows[i].g)||String(wideReplay.end.q)!==String(pump(r.end.q))||wideReplay.end.c!==r.end.c)throw Error("literal pump confirmation");
endpointMap[k+','+d]=r.end;waves.push({d,base:k,cut:c,clocks:r.rows.length,calendar:r.rows.map(x=>x.g).join(''),head:r.end.q.slice(0,4),tail:r.end.q.slice(-4),unsafe:r.unsafe,hits:r.hits,cutRows})}
let skew=[];for(let k of [12,15,18,21,24])for(let [a,b] of [[2,5],[3,7]]){let A=endpointMap[k+','+a],B=endpointMap[k+','+b];if(A.c!==B.c||String(A.q)!==String(B.q))throw Error('skew');skew.push({k,a,b,equal:true})}return{exceptions,waves,skew};
})()));
