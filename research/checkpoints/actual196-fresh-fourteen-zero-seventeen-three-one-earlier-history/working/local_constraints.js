function run(){
 const rows=[],div=x=>Math.floor(x/10);
 for(const b4 of [9,18])for(let b5=0;b5<=18;b5++)for(let bh5=0;bh5<=1;bh5++)for(let bh6=0;bh6<=1;bh6++){
  const bh4=div(b4+bh5);if(b4%10+bh4!==9||bh5!==div(b5+bh6))continue;
  const bl5=div(b4),e5=(b5+bl5)%10+(b4+bh5)%10;if(e5!==15)continue;
  const bl6=div(b5+bl5);
  for(let b6=0;b6<=18;b6++)for(let bh7=0;bh7<=1;bh7++){
   if(bh6!==div(b6+bh7))continue;
   const e6=(b6+bl6)%10+(b5+bh6)%10;
   for(let eh7=0;eh7<=1;eh7++){
    if(div(e6+eh7)!==1)continue;
    const u6=(e6+1)%10+(e6+eh7)%10;
    for(let uh7=0;uh7<=1;uh7++){
     const uh6=div(u6+uh7),v6=(u6+1)%10+(11+uh6)%10;
     if(v6!==9)continue;
     rows.push({b4,b5,bh5,bh6,b6,bh7,e5,e6,eh7,u6,uh6,uh7});
    }
   }
  }
 }
 return {classification:"NECESSARY_LOCAL_SCALAR_CONSTRAINTS_NOT_ACTUAL_ROWS_NOT_LEAN",count:rows.length,rows,
  exact_conclusion:rows.every(x=>[6,15].includes(x.b5)&&[7,16].includes(x.b6)&&x.e5===15&&x.e6===13&&x.eh7===0&&x.u6===7&&x.uh6===0)};
}module.exports={run};