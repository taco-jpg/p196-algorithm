(function(){
 const q=x=>Math.floor(x/10),m=x=>x%10;
 const out={schema:"e8-even-margin-independent-bounded-scalar-review-v1",method:"Direct bounded arithmetic on the stated scalar premises; no graph expansion, compiler invocation, proof replay, or physical-realization claim.",head:{inputs:0,valid:[],counterexamples:[]},fibers:[],late_clock:[],early_one:[],suffix:{inputs:0,valid:[],counterexamples:[]},seeds:[],first_edges:[]};
 for(const d of [1,4])for(let p=0;p<=9;p++)for(let v=0;v<=18;v++)for(let t=0;t<=1;t++){
  out.head.inputs++;
  if(p===3||p===7)continue;
  const e=q(p+1),s=q(v+e),qq=q(v+t),y=m(v+e)+m(p+qq),mm=m(d+9*t+s)+m(v+t),delta=q(9+m(p+1)),eps=q(y+delta),a=m(y+delta)+m(y+q(mm)),b=m(mm+eps)+m(mm);
  if(q(mm+eps)!==0||b===18||!(a===7||a===15))continue;
  const u=v%9,row={d,p,v,t,e,s,q:qq,y,m:mm,delta,eps,a,b,u};
  const ok=p<=8&&u>=1&&d+u<=8&&y===p+u&&mm===d+u&&b===2*(d+u)+eps&&((y===3&&a===7&&eps===0)||(y===7&&a===15&&eps===0)||(d===1&&y===13&&a===7&&eps===1));
  out.head.valid.push(row);if(!ok)out.head.counterexamples.push(row);
 }
 const expected=[
  {p:0,u:3,tuples:[[0,0,0,0],[4,1,1,0],[2,0,0,1],[6,1,1,1]]},
  {p:0,u:7,tuples:[[1,0,0,0],[5,1,1,0],[3,0,0,1],[7,1,1,1]]},
  {p:8,u:5,tuples:[[0,1,0,1],[5,0,1,1]]},
  {p:6,u:7,tuples:[[9,1,0,0],[11,1,0,1]]},
  {p:5,u:2,tuples:[[3,1,0,1],[8,0,1,1]]},
  {p:2,u:1,tuples:[]}
 ];
 const encode=a=>4864*a[0]+2432*a[1]+1216*a[2]+64*a[3]+32*a[4]+16*a[5]+8*a[6]+4*a[7]+2*a[8]+a[9];
 for(const spec of expected){
  const cases=[],bad=[],inputs=(11+Math.floor(spec.p/4))*8;
  for(let z=0;z<=10+Math.floor(spec.p/4);z++)for(let c=0;c<=1;c++)for(let D=0;D<=1;D++)for(let f=0;f<=1;f++){
   const x=m(z+1)+m(z+c),g=q(x+D),y=x%10+Math.floor(spec.p/2)+g,v=m(y+1)+m(y+f);
   if(q(z+c)!==Math.floor(spec.p/2)%2||q(y+f)!==spec.p%2||v%9!==spec.u)continue;
   const tuple=[z,c,g,f],l=q(y+1),row={z,c,D,f,x,g,y,v,l,tuple};
   cases.push(row);if(!spec.tuples.some(t=>JSON.stringify(t)===JSON.stringify(tuple)))bad.push(row);
   if(spec.p!==2){const state=[Math.floor(spec.p/4),1,0,z,1,c,0,g,l,f];out.seeds.push({p:spec.p,u:spec.u,state,code:encode(state)});}
  }
  const got=[...new Set(cases.map(x=>JSON.stringify(x.tuple)))].sort(),want=spec.tuples.map(x=>JSON.stringify(x)).sort();
  out.fibers.push({p:spec.p,u:spec.u,inputs,cases,counterexamples:bad,exact_tuple_set:JSON.stringify(got)===JSON.stringify(want)});
 }
 for(const [a,b]of [[7,10],[15,10],[15,4],[15,8]])for(let h104=0;h104<=1;h104++)for(let f=0;f<=1;f++){
  const a8=[0,a,b,18,18],l8=[1],h8=[0,0,0,1,1],a9=[10],l9=[0],h9=[0,0,0,0,1],a10=[0],l10=[1],h10=[0,0,0,0,h104];
  for(let i=0;i<4;i++)l8[i+1]=q(a8[i]+l8[i]);
  for(let i=2;i>=1;i--)h8[i]=q(a8[i]+h8[i+1]);
  for(let i=1;i<=4;i++)a9[i]=m(a8[i]+l8[i])+m(a8[i-1]+h8[i]);
  for(let i=0;i<3;i++)l9[i+1]=q(a9[i]+l9[i]);
  for(let i=3;i>=1;i--)h9[i]=q(a9[i]+h9[i+1]);
  for(let i=1;i<=3;i++)a10[i]=m(a9[i]+l9[i])+m(a9[i]+h9[i+1]);
  for(let i=0;i<2;i++)l10[i+1]=q(a10[i]+l10[i]);
  for(let i=3;i>=1;i--)h10[i]=q(a10[i]+h10[i+1]);
  const first=m(a10[1]+l10[1])+m(a10[0]+h10[1]),second=m(a10[2]+l10[2])+m(a10[1]+h10[2]),g=q(second+f);
  out.late_clock.push({a,b,h104,f,phase9:a9.slice(1,4),phase10:a10.slice(1,4),phase11:[first,second],g,clock_allowed:(first===1||first===3)?g===0:(first===5||first===7)?g===1:false});
 }
 for(let x=0;x<=18;x++)for(let h411=0;h411<=1;h411++)for(let h511=0;h511<=1;h511++){
  const y=x%10;
  if(q(x+h411)!==1||q(y+h511)!==1)continue;
  const next=m(y+1)+m(y+h511);
  out.early_one.push({a4_10:x,h4_11:h411,a5_10:y,h5_11:h511,a6_10:next,forced_zero:next===0});
 }
 for(const d of [1,4])for(let U=0;U<=18;U++)for(let V=0;V<=18;V++)for(const W of [4,13])for(let p=0;p<=1;p++){
  out.suffix.inputs++;
  const t=q(W+1),qq=q(V+t),r=q(V+p),B=m(V+p)+m(U+qq),C=m(W+r)+m(V+t);
  if(q(U+qq)!==p||U!==d+9*p||!((B===2&&C===5)||(B===7&&C===7)))continue;
  const row={d,U,V,W,p,q:qq,r,t,B,C};
  out.suffix.valid.push(row);
  if(V%9!==(d===1?1:3)||W%9!==4)out.suffix.counterexamples.push(row);
 }
 const decode=u=>[Math.floor(u/4864),Math.floor(u/2432)%2,Math.floor(u/1216)%2,Math.floor((u%1216)/64),Math.floor((u%1216)/32)%2,Math.floor((u%1216)/16)%2,Math.floor((u%1216)/8)%2,Math.floor((u%1216)/4)%2,Math.floor((u%1216)/2)%2,u%2];
 const bounded=s=>s[0]<=18&&s[3]<=18&&s.filter((x,i)=>i!==0&&i!==3).every(x=>x<=1);
 const phase4=s=>m(s[3]+s[4])+m(s[3]+s[5]);
 for(const [u,v,d]of [[2464,128,1],[2464,16,4]]){
  const s=decode(u),t=decode(v),s4=phase4(s),t4=phase4(t),p5=m(t4+t[6])+m(s4+t[7]);
  const equations=[t[1]===q(s[0]+s[1]),s[2]===q(s[0]+t[2]),s[3]===m(t[0]+t[1])+m(s[0]+t[2]),t[4]===q(s[3]+s[4]),s[5]===q(t[3]+t[5]),t[6]===q(s4+s[6]),s[7]===q(s4+t[7]),t[8]===q(p5+s[8]),s[9]===q(p5+t[9]),(m(p5+s[8])+m(p5+t[9]))%9===d];
  out.first_edges.push({source:u,target:v,label:d,source_tuple:s,target_tuple:t,source_bounded:bounded(s),target_bounded:bounded(t),equations});
 }
 out.all_pass=out.head.counterexamples.length===0&&out.fibers.every(x=>x.counterexamples.length===0&&x.exact_tuple_set)&&out.late_clock.every(x=>!x.clock_allowed)&&out.early_one.every(x=>x.forced_zero)&&out.suffix.counterexamples.length===0&&out.first_edges.every(x=>x.source_bounded&&x.target_bounded&&x.equations.every(Boolean));
 return out;
})()
