((input) => {
const D=x=>Math.floor(x/10), M=x=>x%10, key=a=>a.join(",");
const low=p=>{const a=[0];for(const x of p)a.push(D(x+a[a.length-1]));return a;};
const high=(p,b)=>{const a=Array(p.length+1);a[p.length]=b;for(let i=p.length-1;i>=0;i--)a[i]=D(p[i]+a[i+1]);return a;};
const g=(p,b)=>{const l=low(p),h=high(p,b);return p.map((x,i)=>M(x+l[i])+(i===0?1:M(p[i-1]+h[i])));};
const pref=(a,p)=>p.every((x,i)=>a[i]===x), wanted=new Set(input.triples.map(key));
const records=[];
for(const [depth,seeds] of [[1,[input.immediate]],[2,input.grand]]){
 const map=new Map(input.triples.map(t=>[key(t),new Set()]));let rows=0,matched=0,lifts=0;
 for(const seed of seeds)for(let x=0;x<19;x++)for(let y=0;y<19;y++)for(let z=0;z<19;z++)for(let mask=0;mask<(1<<depth);mask++){
  rows++;const ports=Array.from({length:depth},(_,i)=>(mask>>i)&1),chain=[[...seed,x,y,z]];
  for(let i=0;i<depth;i++)chain.push(g(chain[i],ports[i]));
  if(!pref(chain[depth],input.current)||!wanted.has(key(chain[depth].slice(6,9))))continue;
  if(depth===2&&!pref(chain[1],input.immediate))continue;
  if(ports.some((p,i)=>high(chain[i],p)[0]!==1))throw Error("Fixed growing prefix lost");
  matched++;
  for(let v=0;v<19;v++){
   let cur=v,ok=true,weight=1;
   for(let i=0;i<depth;i++){
    const n=[0,1].filter(b=>D(cur+b)===ports[i]).length;if(n===0){ok=false;break;}
    weight*=n;cur=M(cur+low(chain[i])[9])+M(chain[i][8]+ports[i]);
   }
   if(ok){lifts+=weight;map.get(key(chain[depth].slice(6,9))).add(cur);}
  }
 }
 records.push({depth,nine_prefix_rows:rows,matched,lift_assignments:lifts,supports:input.triples.map(t=>({triple:t,U9:[...map.get(key(t))].sort((a,b)=>a-b)}))});
}
return{schema:1,status:"COMPUTATION_ONLY_U9_INCOMING_DEPTH_ATTRIBUTION",records,third_depth_original:input.third_scope,arithmetic:"Identical growing low/high/emission model; only known one- and two-predecessor scopes compared.",native_or_Lean:false};
})
