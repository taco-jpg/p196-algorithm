
const mod=(n,m)=>((n%m)+m)%m;
function cyc(a,rev=false){
 let idx=[...a.keys()];if(rev)idx.reverse();let c=0,inp=[],out=[],ds=[];
 for(let i of idx)c=Math.floor((a[i]+c)/10);
 let init=c;
 for(let i of idx){inp[i]=c;ds[i]=(a[i]+c)%10;c=Math.floor((a[i]+c)/10);out[i]=c}
 if(c!==init)throw Error('noncyclic');
 if(a.every(x=>x===9))throw Error('tie-only');
 return {inp,out,ds};
}
function epoch(a){
 let L=cyc(a),H=cyc(a,true),r=a.map((_,i)=>L.ds[i]+H.ds[mod(i-1,a.length)]),LF=cyc(r),HF=cyc(r,true),qn=r.map((_,i)=>LF.ds[i]+HF.ds[i]);return {q:a,r,L,H,LF,HF,qn}
}
function four(a){
 let q=a,rows=[];for(let t=0;t<4;t++){let p=epoch(q);rows.push(p);q=p.qn}
 if(q.join(',')!==a.join(','))throw Error('cycle mismatch');
 return rows
}
const A=four([13,17,3,1,13,17,11,14,3,18,1,2,0,7,3,14,12,15,9,7]),B=four([0,9,18,9]);
function splitNorm(v,l,h){
 let L=[],H=[],c=l;for(let i=0;i<v.length;i++){let z=v[i]+c;L[i]=z%10;c=Math.floor(z/10)}
 c=h;for(let i=v.length-1;i>=0;i--){let z=v[i]+c;H[i]=z%10;c=Math.floor(z/10)}
 return {L,H}
}
function seam(t,phi,a,b,L=64){
 let P=A[t],Q=B[(t+phi)%4],An=A[(t+1)%4].q,Bn=B[(t+phi+1)%4].q,
  ia=i=>mod(a+i,20),ib=i=>mod(b+i,4),val=i=>i<0?P.q[ia(i)]:Q.q[ib(i)];
 let i0=-L-1,i1=L,q=Array.from({length:i1-i0+1},(_,z)=>val(i0+z));
 let g=splitNorm(q,P.L.inp[ia(i0)],Q.H.inp[ib(i1)]);
 let r=q.slice(1).map((_,j)=>g.L[j+1]+g.H[j]); // r indices -L..L
 let f=splitNorm(r,P.LF.inp[ia(-L)],Q.HF.inp[ib(L)]),qn=r.map((_,j)=>f.L[j]+f.H[j]);
 // both outer margins physically agree with periodic next tile
 for(let i=-L;i<-4;i++)if(qn[i+L]!==An[ia(i)])throw Error('left leak');
 for(let i=5;i<=L;i++)if(qn[i+L]!==Bn[ib(i)])throw Error('right leak');
 let lower=-L,upper=L+1;
 for(let i=-L;i<=L;i++){let q=qn[i+L];if(q!==Bn[ib(i)])lower=Math.max(lower,i+1);if(q!==An[ia(i)])upper=Math.min(upper,i)}
 let ds=[];for(let d=lower;d<=upper;d++)ds.push(d);
 return {ds,lower,upper,qn,r}
}

function req(b,s){if(!b)throw Error(s)}
for(let tile of [A,B])for(let row of tile)for(let w of [row.q,row.r]){
 for(let i=0;i<w.length;i++)req(!(w[i]===9&&w[(i+1)%w.length]===9),'no two consecutive ties')
}
let edges=[],rounds=[],stateKeys=[],key=x=>x.join(',');
for(let t=0;t<4;t++)for(let phi=0;phi<4;phi++)for(let a=0;a<20;a++)for(let b=0;b<4;b++){
 const st=[t,phi,a,b],P=A[t].q,Q=B[(t+phi)%4].q;
 req(!(P[a]===Q[b]&&P[(a+1)%20]===Q[(b+1)%4]),'no two coinciding symbols');
 stateKeys.push(key(st));
 let v=seam(...st,8);req(v.lower>=-5&&v.upper<=5,'complete shift window');
 for(let d of v.ds)edges.push({s:st,d,e:[(t+1)%4,phi,mod(a+d,20),mod(b+d,4)]})
}
req(edges.length===40,'40 bare edges');
for(let e of edges)req(seam(...e.e,8).ds.length===0,'no next bare edge');
req(edges.every(e=>e.d===0||e.d===1),'drift0 or1');
console.log(JSON.stringify({states:stateKeys.length,bareEdges:edges.length,nextBareEdges:0,drifts:[0,1],strictResets:true,maxCoincidenceRun:1,finiteLocalWindow:'-9..8'}));
