export function run() {
  const carry=(x,c)=>Math.floor((x+c)/10), low=(x,c)=>(x+c)%10;
  const cells=(lo,hi,y)=>{const r=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let b=0;b<2;b++)
    if(a===carry(x,lo)&&hi===carry(x,b)&&y+10*(a+hi)===2*x+lo+b)r.push({x,next_low:a,next_far:b});return r;};
  const twelve=[];
  for(let p=0;p<2;p++)for(let z=0;z<2;z++)for(let r=0;r<2;r++)for(let a=0;a<19;a++)
    if(carry(a,r)===z&&12===low(a,p)+low(3+9*p,z))twelve.push({p,z,r,a,reverse:carry(a,r),last_digit:low(a,r)});
  const ng=[];
  for(let b=0;b<2;b++){let states=[{source:[],low:[0],far:[0]}];
    for(const y of [5,12,10+5*b]){const next=[];for(const s of states)for(const c of cells(s.low.at(-1),s.far.at(-1),y))next.push({source:[...s.source,c.x],low:[...s.low,c.next_low],far:[...s.far,c.next_far]});states=next;}
    ng.push({b,output:[5,12,10+5*b],profiles:states});}
  function tails(outputs){let states=[{source:[14],lower:1,upper:1,low:[1],far:[]}];
    for(const v of outputs){const next=[];for(const s of states)for(let z=0;z<2;z++)if(carry(s.source.at(-1),z)===s.upper)for(let a=0;a<19;a++)if(v===low(a,s.lower)+low(s.source.at(-1),z))next.push({source:[...s.source,a],lower:carry(a,s.lower),upper:z,low:[...s.low,carry(a,s.lower)],far:[...s.far,z]});states=next;}
    const complete=[];for(const s of states)for(let terminal=0;terminal<2;terminal++)if(carry(s.source.at(-1),terminal)===s.upper)complete.push({...s,terminal});
    return {prefix_profiles:states,complete_profiles:complete};}
  const growing=[0,1].map(b=>({b,output:[5,12,10+5*b,12-10*b,4],...tails([12,10+5*b,12-10*b,4])}));
  const residual9=tails([12,10,12,9]);
  const balancing=[];
  for(let b=0;b<2;b++)for(let z=0;z<2;z++)for(let w=0;w<2;w++)for(let r=0;r<2;r++){
    const a=7+9*z,c=3+5*b+9*w;
    if(carry(14,z)===1&&12===low(a,1)+low(14,z)&&carry(a,w)===z&&10+5*b===low(c,z)+low(a,w)&&carry(c,r)===w)
      balancing.push({b,z,w,r,a,c,next_low:carry(c,z)});}
  return {schema:"p196.five_twelve_low_fifth.independent_scalar.v1",twelve_cells:twelve,ng,growing,balancing,residual_fifth9_local:residual9,qualification:"Exact original floor/remainder equations only. Complete raw tail terminal retained. No graph closure, physical lift, actual occurrence or accepted proof execution.",native_actions:0};
}
