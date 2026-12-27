function checkLocalSixth(){
 const Jcuts=[],Kcuts=[],states=[];
 for(let a=0;a<2;a++)for(let b=0;b<2;b++){if(3+10*a===3+b)Jcuts.push([a,b]);if(1+10*a===11+b)Kcuts.push([a,b]);}
 if(JSON.stringify(Jcuts)!=="[[0,0]]"||JSON.stringify(Kcuts)!=="[[1,0]]")throw Error("reflected cuts");
 let candidates=0;
 for(const m4 of [6,15])for(let bm4=0;bm4<2;bm4++)for(let bm5=0;bm5<2;bm5++){
  const mb=m4+bm5-10*bm4;if(mb<0||mb>9)continue;if(mb<5)throw Error("M output bound");
  for(let mo=0;mo<10;mo++)for(let bk6=0;bk6<2;bk6++)for(let bj6=0;bj6<2;bj6++){
   candidates++;const k5=mo+mb;if(k5>18||Math.floor((k5+bk6)/10)!==0)continue;
   const j5=(k5+1)%10+(k5+bk6)%10;if(j5>18||Math.floor((j5+bj6)/10)!==0)continue;
   const H5=2*j5+bj6;if(k5!==9||j5!==9||bk6!==0||bj6!==0||H5!==18)throw Error("sixth-column implication");
   states.push({m4,bm4,bm5,mo,k5,j5,bk6,bj6,H5});
  }
 }
 if(!states.length)throw Error("empty local overapproximation");
 return {schema:"p196.backward-sixth-local-arithmetic.v1",status:"EXECUTED_DATA_LEAN_UNCOMPILED",Jcuts,Kcuts,candidates,states,scope:"Necessary local scalar consequences of the exact Foundation column equations; no full-word existence or actual196 conclusion.",native:0};
}