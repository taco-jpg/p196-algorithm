function checkCoupledSlackMargin(D,H){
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

 let requiredK=0,maximumIncrease=-999,count=0,critical=[];
 for(let z=0;z<N;z++){
  const [a,p,f,t]=decode(z);
  for(let d=0;d<2;d++)for(let u=0;u<2;u++){
   const q=trip(a,p,f,t,d,u),slack=hp[z]+7*q.g-3*q.erosion-hp[q.to];
   if(slack<0)throw Error("negative old slack");
   if(slack===0)continue;
   const jump=base[q.to]+cap(idx[q.to])-base[z],k=Math.ceil((jump+1)/slack);
   count++;maximumIncrease=Math.max(maximumIncrease,jump);
   const row={source:[a,p,f,t],controls:[d,u],target:decode(q.to),slack,jump,k,
     sourceBase:base[z],targetBase:base[q.to],targetCap:cap(idx[q.to])};
   if(k>requiredK){requiredK=k;critical=[row];}
   else if(k===requiredK&&critical.length<12)critical.push(row);
  }
 }
 return {status:"COMPUTATION_ONLY_NEW_COARSE_SLACK_BOUND",count,requiredK,maximumIncrease,critical};
}
if (typeof module !== 'undefined') module.exports = { checkCoupledSlackMargin };

