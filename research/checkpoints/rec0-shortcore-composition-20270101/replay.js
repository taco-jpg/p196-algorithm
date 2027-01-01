function replay(table,records){
 const a=table.trim().split(/\s+/).map(Number),[p,b,m]=a,G=a.slice(3,11),B=Array.from({length:p},(_,i)=>a.slice(11+i*b,11+(i+1)*b)),W=Array.from({length:p},(_,i)=>a.slice(11+p*b+i*m,11+p*b+(i+1)*m));
 function norm(x,c=0){let d=[];for(let v of x){let z=v+c;d.push(z%10);c=Math.floor(z/10)}return[d,c]}
 const pair=x=>x.map((v,i)=>v+x[x.length-1-i]),eq=(x,y)=>x.length===y.length&&x.every((v,i)=>v===y[i]);
 const A=B.map(x=>norm(x)[1]),L=W.map((x,t)=>norm(x,A[t])[0]),R=W.map(x=>norm(x.slice().reverse())[1]),M=B.map((x,t)=>G[t]?norm(x.slice().reverse(),R[t])[0].slice(0,1):[]);
 const template=(t,q,c)=>{let v=B[t].concat(...Array.from({length:q},()=>W[t]));return v.concat(c,v.slice().reverse())};
 function advance(t,c){let[d,h]=norm(c,A[t]),[e]=norm(W[t].slice().reverse(),h),j=(t+1)%p,u=pair(L[t].concat(d,e,M[t])),k=0;while(u.length>=40&&eq(u.slice(0,m),W[j])&&eq(u.slice(-m),W[j].slice().reverse())){u=u.slice(m,-m);k++}return[j,u,k-1]}
 function value(x){let[d,h]=norm(x);if(h)d.push(h);return BigInt(d.reverse().join(""))}
 const rev=n=>BigInt(n.toString().split("").reverse().join(""));
 let checked=0,states=0,result=[];
 for(let z of records){let t=z.sourcePhase,c=z.source,q=0,min=0,hist=[[t,q,c]],pos=[];
 for(let i=0;i<81;i++){let g;[t,c,g]=advance(t,c);q+=g;min=Math.min(min,q);hist.push([t,q,c]);if(g>0)pos.push(i+1)}
 const reserve=1-min;let n=value(template(z.sourcePhase,reserve,z.source)),seed=n.toString();
 for(let i=0;i<hist.length;i++){let [tt,qq,cc]=hist[i],target=template(tt,qq+reserve,cc);if(qq+reserve<1||n!==value(target)||n===rev(n))throw Error("actual state mismatch");states++;if(i+1<hist.length){n+=rev(n);checked++}}
 if(pos[0]!==1||pos[1]!==z.firstSecond+1||q!==z.gain)throw Error("trace disagreement");
 result.push({sourcePhase:z.sourcePhase,source:z.source,targetPhase:z.phase,target:z.centre,reserve,positiveOrdinaryTimes:pos,finalGain:q,seed});
 }return{checked,states,result}
}
const fs=require('fs');const t=fs.readFileSync(process.argv[2]||'calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl','utf8');const r=JSON.parse(fs.readFileSync(process.argv[3]||'research/checkpoints/rec0-shortcore-composition-20270101/run.json','utf8'));console.log(JSON.stringify(replay(t,r.follow.filter(x=>x.firstSecond!==null)),null,2));
