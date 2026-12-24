function checkCoupledRankCertificate(D,H){
 const div=x=>Math.floor(x/10), enc=(a,p,f,t)=>(((a-1)*19+p)*19+f)*19+t;
 const decode=z=>[Math.floor(z/6859)+1,Math.floor(z/361)%19,Math.floor(z/19)%19,z%19];
 const GD=D.global_dictionary,N=123462,base=new Uint8Array(N),idx=new Uint16Array(N),hp=new Uint8Array(N);
 const cap=i=>i===0?0:i<=18?19:51, group=i=>i===0?0:i<=18?1:2;
 const rank=(i,b,v)=>i===0?0:D.local_rows[D.local_matrices[D.member_matrix_ids[i-1]][b]][v];
 for(let a=1;a<=18;a++)for(let p=0;p<19;p++)for(let f=0;f<19;f++)for(let t=0;t<19;t++){
   const z=enc(a,p,f,t),w=GD.rows[GD.matrices[GD.slices[GD.outer_ids[a-1]][p]][f]][t];
   base[z]=w%128;idx[z]=Math.floor(w/128);
   hp[z]=2*H.rows[H.matrices[H.slices[H.outer_ids[a-1]][p]][f]][t];
 }
 function trip(a,p,f,t,d,u){
   const g=div(a+d),a1=g===0?2*a+d:a%10+1;
   const e=div(t+u),c=div(f+e),b=div(p+c),h=div(f+div(p));
   let p1,f1,t1;
   if(g===0&&b===1){p1=1;f1=(p+c)%10+p%10;t1=(f+e)%10+(f+div(p))%10;}
   else if(g===0){p1=(p+c)%10+p%10;f1=(f+e)%10+(f+div(p))%10;t1=(t+u)%10+(t+h)%10;}
   else {p1=p%10+b;f1=(p+c)%10+(f+div(p))%10;t1=(f+e)%10+(t+h)%10;}
   return {g,a1,p1,f1,t1,entry:b,to:enc(a1,p1,f1,t1),erosion:2*(1-g)*b+g};
 }
 let baseRows=0,tightBase=0,localRows=0,tightLocal=0,maxRank=0;
 for(let z=0;z<N;z++){
   const i=idx[z];if(base[z]+cap(i)>121||i>1761||(i>0&&D.member_codes[i-1]!==z))throw Error("base membership/bound "+z);
   const [a,p,f,t]=decode(z);
   for(let d=0;d<2;d++)for(let u=0;u<2;u++){
     const q=trip(a,p,f,t,d,u);baseRows++;
     if(3*q.erosion+hp[q.to]!==hp[z]+7*q.g)continue;tightBase++;
     const j=idx[q.to];
     if(i>0&&group(i)===group(j)&&base[z]===base[q.to])continue;
     if(!(base[q.to]+cap(j)<base[z]))throw Error("crossing "+z);
   }
 }

 for(let k=0;k<1761;k++){
  const z=D.member_codes[k],i=k+1,[a,p,f,t]=decode(z);if(idx[z]!==i)throw Error("member reverse control");
  for(let b=0;b<19;b++)for(let v=0;v<19;v++){
   const r=rank(i,b,v);if(r>cap(i))throw Error("local bound");maxRank=Math.max(maxRank,base[z]+r);
   for(let d=0;d<2;d++)for(let u=0;u<2;u++){
    const q=trip(a,p,f,t,div(b+d),div(v+u)),j=idx[q.to];
    const b1=q.g===0?(b+div(a))%10+(b+d)%10:(b+div(a))%10+(a+div(b+d))%10;
    const rightT=div(f+div(p)),rightV=div(t+rightT),e=div(v+u);
    const v1=q.g===0?(q.entry===1?(t+e)%10+(t+rightT)%10:(v+u)%10+(v+rightV)%10):(t+e)%10+(v+rightV)%10;
    if(q.a1<1||q.a1>18||[q.p1,q.f1,q.t1,b1,v1].some(x=>x<0||x>18))throw Error("next bounds");
    localRows++;
    if(3*q.erosion+hp[q.to]===hp[z]+7*q.g&&group(i)===group(j)){tightLocal++;if(!(rank(j,b1,v1)<r))throw Error("local decrease "+[k,b,v,d,u]);}
   }
  }
 }
 return {status:"EXACT PREFLIGHT ONLY; not a Lean proof",base_edges:baseRows,tight_base_edges:tightBase,local_edges:localRows,tight_internal_local_edges:tightLocal,maximum_rank_on_local_components:maxRank,initial:[enc(8,3,8,11),enc(8,5,13,13)].map(z=>({base:base[z],index:idx[z]}))};
}
if (typeof module !== 'undefined') module.exports = { checkCoupledRankCertificate };

