function checkThreeElevenSeventeenSixteen() {
  const rows=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++) {
    if(a>b||c>b)continue;
    for(let f=0;f<2;f++){
      const q=[12,8+9*a,9+9*b,7+9*c],low=[0,1,a,b,c],far=[1,a,b,c,f];
      const out=[1+q[0]%10,...q.slice(1).map((x,i)=>(x+low[i+1])%10+(q[i]+far[i+1])%10)];
      const reverse=q.every((x,i)=>Math.floor((x+far[i+1])/10)===far[i]);
      rows.push({a,b,c,f,q,low,far,out,reverse,valid:reverse&&out.join(",")==="3,11,17,16"});
    }
  }
  const ng=[];
  for(let x=0;x<=18;x++)for(let l=0;l<2;l++)for(let r=0;r<2;r++)
    if(l===Math.floor(x/10)&&1===Math.floor((x+r)/10)&&18===(x%10+(x+r)%10))ng.push({x,l,r});
  return {schema:"p196-b8-new-terminal-cut-selected-profile-check-v1",scope:"Ten chosen growing profiles satisfying derived bit inequalities, and one new nongrowing18 cell with low0/high1. No old inverse graph or orbit.",profiles:rows,passed:rows.filter(x=>x.valid).length+(ng.length===0?1:0),failed:rows.filter(x=>!x.valid).length+(ng.length===0?0:1),nongrowing_low0_high1_output18:ng,actual_occurrence_claim:false,native_actions:0};
}