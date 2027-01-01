function analyzeTenPrefix(){
 const key=s=>JSON.stringify(s);
 function cells(z,exit){
  const out=[]; const [ul,uh,ud,vl,vh,xl,xh,yl,yh,sl,sh,sd,sp,par]=z;
  for(let a=0;a<=18;a++)for(let u=0;u<2;u++){
   if(Math.floor((a+u)/10)!==uh)continue;const v=(a+ul)%10+ud;
   for(let b=0;b<2;b++){
    if(Math.floor((v+b)/10)!==vh)continue;const x=(v+vl)%10+(v+b)%10;
    for(let c=0;c<2;c++){
     if(Math.floor((x+c)/10)!==xh)continue;const y=(x+xl)%10+(x+c)%10;
     for(let d=0;d<2;d++){
      if(Math.floor((y+d)/10)!==yh)continue;const s=(y+yl)%10+(y+d)%10;
      for(let e=0;e<2;e++){
       if(Math.floor((s+e)/10)!==sh)continue;const p=(s+sl)%10+sd;
       if(!exit&&p!==9)continue;if(exit&&(par!==0||p<14||p>17))continue;
       const next=[Math.floor((a+ul)/10),u,(a+u)%10,Math.floor((v+vl)/10),b,Math.floor((x+xl)/10),c,Math.floor((y+yl)/10),d,Math.floor((s+sl)/10),e,(s+e)%10,s,1-par];
       if(exit){
        for(let ph=0;ph<2;ph++)for(let rh=0;rh<2;rh++){
         const r=p%10+(p+ph)%10;if(Math.floor((r+rh)/10)!==1)continue;
         const q=r%10+(r+rh)%10;
         if(r<9||q>11||q===3||q===8)continue;
         if(p===15&&ph+rh>1)continue;
         if(p===17&&(ph+rh<1||sp!==7||s!==9||sl!==0||next[9]!==0||sh!==1||e!==1))continue;
         out.push({word:[a,v,x,y,s,p,r,q],inner:[u,b,c,d,e,ph,rh],next});
        }
       }else out.push({word:[a,v,x,y,s,p],inner:[u,b,c,d,e],next});
      }
     }
    }
   }
  }return out;
 }
 const initial=[];for(const a1 of[7,16])for(let uh=0;uh<2;uh++)for(let sh=0;sh<2;sh++)initial.push([a1===7?0:1,uh,(a1+uh)%10,0,0,1,1,1,1,0,sh,7+sh,7,0]);
 const states=[],by=new Map(),edges=[],exits=[],queue=[];
 function add(s,depth){const k=key(s);if(by.has(k))return by.get(k);if(states.length>=256)throw Error("State cap256");const i=states.length;by.set(k,i);states.push({id:i,state:s,first_column:depth});queue.push(i);return i;}
 const initial_ids=initial.map(s=>add(s,2));
 for(let qi=0;qi<queue.length;qi++){
  const id=queue[qi],z=states[id];exits.push(...cells(z.state,true).map(e=>({from:id,...e})));
  for(const e of cells(z.state,false)){const to=add(e.next,z.first_column+1);edges.push({from:id,to,word:e.word,inner:e.inner});}
 }
 return {schema:"TEN_ENTRY_PREFIX_LOCAL_ANALYSIS_V1",scope:"Necessary local carry/emission envelope only; not a full physical model, actual196 witness or Lean proof.",coordinate_order:["U.low","U.high","U.delay","V.low","V.high","X.low","X.high","Y.low","Y.high","S.low","S.high","S.delay","S.previousCoefficient","columnParity"],initial_ids,states,edges,exits};
}