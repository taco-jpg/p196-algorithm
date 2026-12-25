/* Bounded forward4/accepted Compatible necessary-condition comparison. */
(function compareCompatible(data){
 const eq=(p,q)=>q.every((v,i)=>p[i]===v);
 function step(p,a,g){const n=p.length,l=Array(n+1).fill(0),h=Array(n+1).fill(0);h[n]=a;for(let i=0;i<n;i++)l[i+1]=Math.floor((p[i]+l[i])/10);for(let i=n-1;i>=0;i--)h[i]=Math.floor((p[i]+h[i+1])/10);return {p:p.map((v,i)=>(v+l[i])%10+(g?(i===0?1:(p[i-1]+h[i])%10):(v+h[i+1])%10)),outer:h[0]};}
 function label(x){return x===2||x===7?1:x===9?2:[10,11,14,15,16].includes(x)?3:x===12||x===17?4:0;}
 function compatible(x,y){const a=label(x),b=label(y);return x<19&&y<19&&x%5!==3&&y%5!==3&&(a===0||a===1&&(b===0||b===1)||a===2&&b!==1||a===3&&(b===0||b===2||b===3)||a===4&&(b===0||b===2));}
 const support=new Set();let cases=0,survivors=0;
 for(const [x,y]of data.pairs)for(let z=0;z<19;z++)for(let m=0;m<16;m++){cases++;let p=[1,7,15,10,9,9,x,y,z],ok=true;for(let i=0;i<4;i++){if(i===3)ok=ok&&eq(p,[11,2,7]);const r=step(p,(m>>i)&1,i===3);ok=ok&&r.outer===(i===3?1:0);p=r.p;}if(ok&&p.every((v,i)=>i===0||compatible(p[i-1],v))){survivors++;support.add([x,y,z].join(","));}}
 const exact=new Set(data.future16.map(x=>x.join(",")));const sort=xs=>xs.map(x=>x.split(",").map(Number)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
 return {schema:1,status:"COMPUTATION_ONLY_PROOF_DECOMPOSITION",cases,survivors,compatible_triples:support.size,original_future16_triples:exact.size,additional_relaxed:sort([...support].filter(x=>!exact.has(x))),missing_original:sort([...exact].filter(x=>!support.has(x))),support:sort([...support]),native_processes:0};
})
