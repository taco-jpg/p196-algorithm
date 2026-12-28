(function evaluateBlocks(input){
 const records=[],check=(name,ok,details={})=>{records.push({name,pass:!!ok,...details});if(!ok)throw Error(name);};
 const triples=input.triples,pairs=input.pairs,mem=(a,rs)=>rs.some(r=>JSON.stringify(a)===JSON.stringify(r));
 function scans(q,l,t){const H=Array(q.length+1).fill(0),L=Array(q.length+1).fill(0);H[q.length]=t;L[0]=l;for(let j=q.length-1;j>=0;j--)H[j]=Math.floor((q[j]+H[j+1])/10);for(let j=0;j<q.length;j++)L[j+1]=Math.floor((q[j]+L[j])/10);return{H,L};}
 function next(q,u,b,l,t){const{H,L}=scans(q,l,t);return q.map((x,j)=>(x+L[j])%10+(u%2===0?((j===0?b:q[j-1])+H[j])%10:(x+H[j+1])%10));}
 const memo=new Map(),calls=[];
 function early(n,u,q){const k="E:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,u%2,t);const guard=n===0?(H[0]===0&&(q[0]+1)%10+(q[0]+H[1])%10===16):(u%2===0||H[0]===0);
     const z=next(q,u,0,u%2,t);const hold=!guard||(n===0?mem(z.slice(1),triples):early(n-1,u+1,z));calls.push({block:"early",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 function middle(n,u,q){const k="M:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,1-u%2,t),guard=n===0?((q[0]+1)%10+(16+H[0])%10===12):(u%2===0||H[0]===1);
     const z=next(q,u,16,1-u%2,t),hold=!guard||(n===0?mem(z.slice(1),pairs):middle(n-1,u+1,z));calls.push({block:"middle",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 function pair(n,u,q){const k="P:"+n+":"+u+":"+q.join(",");if(memo.has(k))return memo.get(k);let ok=true;
   for(let t=0;t<=1;t++){const{H}=scans(q,u%2,t),guard=n===0?(q[0]%10+(5+H[0])%10===13):(u%2===0||H[0]===1);
     const z=next(q,u,5,u%2,t),hold=!guard||(n===0?(z[1]>=8&&z[1]<=10):pair(n-1,u+1,z));calls.push({block:"pair",n,u,q,t,guard,next:z,holds:hold});ok=ok&&hold;}
   memo.set(k,ok);return ok;}
 for(const seed of input.seeds)check("selected early block "+seed.join("_"),early(7,8,seed));
 for(const q of triples)check("middle block "+q.join("_"),middle(6,16,q));
 for(const q of pairs)check("pair block "+q.join("_"),pair(7,23,q));
 for(const c of calls)check("all local branch "+c.block+":"+c.u+":"+c.q.join("_")+":"+c.t,c.holds);
 const scalar=[];
 for(let x=0;x<=10;x++)for(let t=0;t<=1;t++){const z=(x+1)%10+(x+t)%10,a=x<8||Math.floor((x+t)/10)!==1||z<=2,b=x<8||z!==3;check("odd bound "+x+"_"+t,a);check("crop37 "+x+"_"+t,b);scalar.push({x,t,z,odd_bound:a,crop37:b});}
 for(let y=0;y<=2;y++)for(let t=0;t<=1;t++){const z=y%10+(8+Math.floor((y+t)/10))%10;check("even bound "+y+"_"+t,z>=8&&z<=10);scalar.push({y,t,z,even_bound:true});}
 return{schema:"p196.e8-phase-eight-two-prefix-crop37.blocks.v1",status:"PASS_COMPUTATIONAL_ONLY",check_count:records.length,failed:0,checks:records,seeds:input.seeds,triples,pairs,calls,scalar,new_full_seed_enumeration:false};
})
