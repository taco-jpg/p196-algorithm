function seventhCells(){
 const s=[];
 for(let Q=8;Q<=9;Q++)for(let q=0;q<2;q++)for(let p=0;p<2;p++){
  const P=2*Q+q,D=2*P+p-19;if(P>18||D<13||D>18)continue;
  for(let d=0;d<2;d++){const A=2*D+d-19;if(A<0||A>18)continue;
   for(let a=0;a<2;a++){const a6=Math.floor((A+a)/10),R=(A+1)%10+1+a6;if(a6>1)continue;
    for(let r=0;r<2;r++)for(let x=0;x<2;x++)for(let t=0;t<2;t++){
     const S=2*R+r,T=2*S+x;if(R+r>9||S+x>9||T>18||Math.floor((T+t)/10)!==1)continue;
     for(let V=0;V<19;V++)for(let v=0;v<2;v++){
      const v6=Math.floor((V+v)/10);if(v6>1||(V+1)%10+8+v6!==Q)continue;
      s.push({Q,P,D,A,R,S,T,qh7:q,ph7:p,dh7:d,ah6:a6,ah7:a,rh7:r,sh7:x,th7:t,V,vh6:v6,vh7:v});
     }
    }
   }
  }
 }
 return {status:"COMPUTATIONAL_NECESSARY_CELLS_NOT_LEAN",solutions:s,asserted:s.length>0&&s.every(z=>z.Q===8&&[14,15].includes(z.D)&&z.P===z.D+2&&[9,10,11].includes(z.A)&&z.ah6===1&&z.R>=2&&z.R<=4&&z.V===9&&z.vh6===0&&z.vh7===0&&z.qh7===z.D-14&&z.ph7===15-z.D&&(z.D!==15||z.dh7===0)),native_executed:false,global_realizability:false};
}
