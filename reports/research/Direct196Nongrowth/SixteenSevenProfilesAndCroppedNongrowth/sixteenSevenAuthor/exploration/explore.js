return function(){
 const rows=[],floor=x=>Math.floor(x/10);
 for(let x=0;x<=18;x++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++)for(let d=0;d<=1;d++){
 if(floor(x+a)!==0)continue;
 const v=(x+1)%10+(x+a)%10;if(floor(v+b)!==1)continue;
 const r=v%10+(v+b)%10;if(floor(r+c)!==0)continue;
 const g=r%10+(r+c)%10,f=floor(g+d),e=(g+1)%10+(16+f)%10;
 if(e<14)continue;
 rows.push({x,v,r,g,e,a,b,c,d,f,lower:[floor(x+1),floor(v),floor(r)],gLower:floor(g+1)});
 }
 return{scope:"NEW G1two/G3sixteen fourth-column scalar contract only",status:"FINITE_EXPLORATION_NOT_PROOF",cases:rows.length,rows};
};