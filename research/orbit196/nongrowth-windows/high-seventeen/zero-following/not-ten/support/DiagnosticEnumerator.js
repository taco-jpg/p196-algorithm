function enumerateZeroFutureCompatibility(){
 const names=["d","u","r","q","s","v"];
 function bit(n){return Number.isInteger(n)&&n>=0&&n<=1;}
 function col(x,l,r,rNext){if(!Number.isInteger(x)||x<0||x>18||!bit(l)||!bit(r)||!bit(rNext))return null;const lNext=Math.floor((x+l)/10);if(!bit(lNext)||10*r>x+rNext||x+rNext>10*r+9)return null;return {x,l,lNext,r,rNext};}
 function maskBits(mask){return names.map((_,j)=>(mask>>j)&1);}
 const initial=[];
 for(let mask=0;mask<64;mask++){
  const bn=maskBits(mask),x=[0,0,0,0,0,0],low=[1,0,1,1,1,1],back=[0,0,0,0,0,0],rows=[];
  x[1]=1+bn[0];x[2]=2*x[1]+bn[1];x[3]=2*x[2]+1+bn[2];back[3]=Math.floor((x[3]+bn[3])/10);
  x[4]=x[3]+17+1+back[3]-10*(Math.floor((x[3]+1)/10)+1);
  back[4]=Math.floor((x[4]+bn[4])/10);
  x[5]=2*x[4]+1+bn[4]-10*(Math.floor((x[4]+1)/10)+back[4]);
  back[5]=Math.floor((x[5]+bn[5])/10);
  for(let j=0;j<6;j++)rows.push(col(x[j],low[j],back[j],bn[j]));
  if(rows.some(z=>z===null))continue;
  const previous={q:col(17,0,1,back[3]),s:col(16,1,1,back[4]),v:col(13+back[4],1,1,back[5])};
  if(Object.values(previous).some(z=>z===null))continue;
  if(2*(1+back[4])+(1+back[5])>5)continue;
  if(x[4]%5===2||x[4]%5===3)continue;
  initial.push({mask,rows,previous,unused_q_previous_low_also_one:true});
 }
 const extensions=[];
 for(let parent=0;parent<initial.length;parent++){
  const p=initial[parent],low=p.rows.map(z=>z.lNext),back=p.rows.map(z=>z.rNext);
  for(const dNext of [9,10])for(let mask=0;mask<64;mask++){
   const bn=maskBits(mask),x=[dNext,0,0,0,0,0],rows=[];
   for(let j=0;j<6;j++){
    const c=col(x[j],low[j],back[j],bn[j]);if(!c)break;rows.push(c);
    if(j<3)x[j+1]=2*x[j]+low[j]+bn[j]-10*(c.lNext+back[j]);
    if(j===3)x[4]=x[3]+p.rows[3].x+low[3]+back[3]-10*(c.lNext+p.rows[3].r);
    if(j===4)x[5]=2*x[4]+low[4]+bn[4]-10*(c.lNext+back[4]);
   }
   if(rows.length!==6)continue;
   extensions.push({parent,mask,rows,extra_next_residue:x[4]%5!==2&&x[4]%5!==3,extra_next_guard:2*(p.rows[4].l+back[4])+(p.rows[5].l+back[5])<=5});
  }
 }
 function unique(items,key){return [...new Map(items.map(x=>[key(x),x])).values()];}
 const values=unique(initial,p=>JSON.stringify(p.rows.map(z=>z.x))).map(p=>p.rows.map(z=>z.x));
 const nextValues=unique(extensions,p=>JSON.stringify([initial[p.parent].rows.map(z=>z.x),p.rows.map(z=>z.x)])).map(p=>({initial:initial[p.parent].rows.map(z=>z.x),next:p.rows.map(z=>z.x),next_residue:p.extra_next_residue,next_guard:p.extra_next_guard}));
 return {schema:"p196-zero-high17-future-finite-diagnostic-v1",status:"COMPUTATIONAL_DIAGNOSTIC_NOT_LEAN_PROOF",row_order:names,scope:"Initial full165 first scalar premises except d=0 replaces d=1; then same-width three nongrowth, q growth, s nongrowth at next column with d_next9or10. Extra residue/guard flags are not silently assumed.",initial_count:initial.length,initial_value_patterns:values,extension_count:extensions.length,extension_value_patterns:nextValues,extra_next_residue_survivors:extensions.filter(x=>x.extra_next_residue).length,extra_next_guard_survivors:extensions.filter(x=>x.extra_next_guard).length,both_extra_conditions_survivors:extensions.filter(x=>x.extra_next_residue&&x.extra_next_guard).length,initial,extensions,native_calls:0,source_function_language:"JavaScript"};
}
