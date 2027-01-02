function run(){
 const out=[];const div=x=>Math.floor(x/10);
 for(let u5=0;u5<=18;u5++)for(let uh6=0;uh6<=1;uh6++){
  if(div(u5+uh6)!==1)continue;
  const v5=u5%10;
  for(let vh6=0;vh6<=1;vh6++){
   if(div(v5+vh6)!==0)continue;
   const x5=(v5+1)%10+(v5+vh6)%10;
   for(let xh6=0;xh6<=1;xh6++){
    if(div(x5+xh6)!==0)continue;
    const y5=(x5+1)%10+(x5+xh6)%10;
    for(let yh6=0;yh6<=1;yh6++){
     if(div(y5+yh6)!==1||(y5%10+(y5+yh6)%10)!==1)continue;
     for(let u6=0;u6<=18;u6++)for(let uh7=0;uh7<=1;uh7++){
      if(div(u6+uh7)!==uh6)continue;
      const v6=(u6+div(u5))%10+(u5+uh6)%10;
      if(v6>18)continue;
      for(let vh7=0;vh7<=1;vh7++){
       if(div(v6+vh7)!==vh6)continue;
       const x6=(v6+div(v5+1))%10+(v6+vh7)%10;
       if(x6>18)continue;
       for(let xh7=0;xh7<=1;xh7++){
        if(div(x6+xh7)!==xh6)continue;
        const y6=(x6+div(x5+1))%10+(x6+xh7)%10;
        if(y6>18)continue;
        for(let yh7=0;yh7<=1;yh7++){
         if(div(y6+yh7)!==yh6)continue;
         const s6=(y6+div(y5))%10+(y6+yh7)%10;
         out.push({u5,uh6,v5,vh6,x5,xh6,y5,yh6,u6,uh7,v6,vh7,x6,xh7,y6,yh7,s6});
        }
       }
      }
     }
    }
   }
  }
 }
 return {classification:"NECESSARY_LOCAL_SCALAR_CONSTRAINTS_ONLY_NOT_ACTUAL_ROWS_NOT_LEAN",assignments:out,count:out.length,all_asserted_conclusions:out.every(x=>x.u5===11&&x.v5===1&&x.x5===4&&x.y5===10&&x.vh6===1&&x.xh6===1&&x.yh6===1&&x.v6===9&&x.x6===9&&x.y6===9&&x.s6===0),remaining_u6:[...new Set(out.map(x=>x.u6))]};
}
module.exports={run};
