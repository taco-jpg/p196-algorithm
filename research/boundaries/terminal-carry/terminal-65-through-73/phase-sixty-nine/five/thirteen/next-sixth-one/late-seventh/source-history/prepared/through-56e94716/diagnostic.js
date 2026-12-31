
const leftRows = [
  [17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7,13],
  [12,11,4,5,12,10,7,8,12,10,3,2,7,10,8,8,9,5,17,11],
  [6,3,9,11,5,1,15,17,5,1,7,4,15,0,17,16,18,11,15,4],
  [10,9,13,1,7,6,7,14,13,6,8,11,10,6,8,15,16,11,8,10],
  [2,0,7,3,14,12,15,9,7,13,17,3,1,13,17,11,14,3,18,1],
  [3,2,7,10,8,8,9,5,17,11,12,11,4,5,12,10,7,8,12,10],
  [7,4,15,0,17,16,18,11,15,4,6,3,9,11,5,1,15,17,5,1],
  [8,11,10,6,8,15,16,11,8,10,10,9,13,1,7,6,7,14,13,6]
];
function norm(xs,c){const out=[]; for(const x of xs){out.push((x+c)%10);c=Math.floor((x+c)/10);}return[out,c];}
function low(t){const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0)[1])[1];}
function high(t,j){const r=leftRows[t%8],rr=[...r].reverse();return norm(r.slice(j%20).reverse(),norm(rr.concat(rr),0)[1])[1];}
function step(t,q,a){const lo=norm(q,low(t))[0],hi=norm([...q].reverse(),a)[0].reverse();const out=q.map((_,i)=>lo[i]+(t%2===1?hi[i]:i===0?(leftRows[t%8][(Math.floor((t+3)/4)+19)%20]+high(t,Math.floor((t+3)/4)+20))%10:hi[i-1]));return t%4===0?out.slice(1):out;}
const survivors=[],bad=[];
let total=0,initial=0,gate79=0,sourceCover=0;
for(let u=0;u<=18;u++)for(let mask=0;mask<256;mask++){
 const [a,b,c,d,e,f,g,h]=Array.from({length:8},(_,i)=>(mask>>i)&1);total++;
 const j74=Math.floor((u+a)/10);
 const w=(u+1)%10+(13+j74)%10;
 const s=w%10+(w+b)%10;
 const r=(s+1)%10+(13+Math.floor((s+c)/10))%10;
 if(Math.floor((w+b)/10)!==1||Math.floor((s+c)/10)!==0||Math.floor((r+d)/10)!==1)continue;
 initial++;
 const S=r%10+(r+d)%10;
 const T=S%10+8+Math.floor((S+e)/10);
 const N=(T+1)%10+(T+f)%10;
 const P=N%10+1+Math.floor((N+g)/10);
 const X=P%10+(P+h)%10;
 if(Math.floor((T+f)/10)!==1)continue;gate79++;
 if(Math.floor((P+h)/10)!==0||![6,7,8,15,16,17].includes(X))continue;sourceCover++;
 const flow = r===9&&d===1&&S===9&&e===0&&T===17&&N===15+f&&P===7+f&&X===14+2*f+h&&2*f+h>=1?"A":
 r===11&&d===0&&S===2&&T===10&&f===1&&N===2&&P===3&&X===6+h?"B":
 r===11&&d===1&&S===3&&T===11&&f===0&&N===3&&P===4&&h===0&&X===8?"C":null;
 const rows=[[4,6,12,8,2,2,13,u],[10,10,9,11,10,4,6,w],[1,2,0,4,1,9,13,s],[3,2,4,5,11,3,r],[7,4,8,11,2,8,S],[8,11,12,10,4,10,T],[17,3,6,1,10,1,N],[11,9,7,2,2,P],[3,9,15,4,4,X]];
 const images=[74,75,76,77,78,79,0,1].map((t,i)=>step(t,rows[i],[a,b,c,d,e,f,g,h][i]));
 const joins=images.every((x,i)=>JSON.stringify(x)===JSON.stringify(rows[i+1]));
 if(!flow||!joins||Math.floor((S+e)/10)!==0)bad.push({u,a,b,c,d,e,f,g,h,w,s,r,S,T,N,P,X,flow,joins});
 survivors.push({u,a,b,c,d,e,f,g,h,j74,w,s,r,S,T,N,P,X,flow});
}
return {total,initial,gate79,sourceCover,bad,survivors,flowCounts:Object.fromEntries(["A","B","C"].map(x=>[x,survivors.filter(y=>y.flow===x).length]))};
