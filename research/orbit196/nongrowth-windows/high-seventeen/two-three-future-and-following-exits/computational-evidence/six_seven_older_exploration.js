function exploreSixSevenNext(input){
 const rows=[];
 function step(q,low,back,afterBack){
  if(q<0||q>18||afterBack<0||afterBack>1)return null;
  const afterLow=Math.floor((q+low)/10);
  if(Math.floor((q+afterBack)/10)!==back)return null;
  const out=2*q+low+afterBack-10*(afterLow+back);
  if(out<0||out>18)throw Error("invalid physical digit-sum output");
  return{q,low,back,afterLow,afterBack,out};
 }
 for(const fPrev of[6,7]){
  const previousBackB=fPrev-6;
  for(let m=0;m<=18;m++)for(let mb=0;mb<=1;mb++)for(let mbAfter=0;mbAfter<=1;mbAfter++){
   if(Math.floor((m+mbAfter)/10)!==mb)continue;
   const mn=Math.floor((m+1)/10),k=m+9+mb-10*mn;
   for(let kb=0;kb<=1;kb++){const K=step(k,0,1,kb);if(!K)continue;
    for(let jb=0;jb<=1;jb++){const J=step(K.out,1,0,jb);if(!J)continue;
     for(let cb=0;cb<=1;cb++){const C=step(J.out,1,1,cb);if(!C)continue;
      for(let bb=0;bb<=1;bb++){const B=step(C.out,1,previousBackB,bb);if(!B)continue;
       rows.push({fPrev,m,mb,mn,mbAfter,k:K.q,j:J.q,c:C.q,b:B.q,f:B.out,lowAfter:[K.afterLow,J.afterLow,C.afterLow,B.afterLow],backAfter:[kb,jb,cb,bb]});
      }
     }
    }
   }
  }
 }
 const unique=a=>[...new Set(a)].sort((x,y)=>x-y);
 return{schema:"p196-six-seven-next-local-exploration-v1",status:"FINITE_LOCAL_COMPUTATION_NOT_A_LEAN_PROOF",assumptions:input,rows,count:rows.length,summary:[6,7].map(fPrev=>{const r=rows.filter(x=>x.fPrev===fPrev);return{fPrev,count:r.length,M:unique(r.map(x=>x.m)),K:unique(r.map(x=>x.k)),F:unique(r.map(x=>x.f)),profiles:[...new Set(r.map(x=>[x.k,x.j,x.c,x.b,x.f].join(",")))].sort()};}),global_claim:false,native_calls:0};
}