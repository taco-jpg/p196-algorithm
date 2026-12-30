"use strict";
function run(I) {
  const checks=[];
  const ok=(name,condition)=>{if(!condition)throw Error(name);checks.push(name);};
  const names=I.rows, clocks=I.clocks;
  ok("schema",I.schema==="p196-nine-eleven-new-guarded-column15-input-v1");
  ok("new-column-only",I.previous_index===14&&I.new_index===15);
  ok("fixed-saved-input-counts",I.future_states.length===52&&I.front_states.length===32&&I.older_states.length===32);
  ok("complete-row-order",JSON.stringify(names)===JSON.stringify(["m","k","j","c","b","f","a","e","d","u","r","q","s","v"]));
  ok("actual-clocks",JSON.stringify(clocks)===JSON.stringify([1,0,0,0,0,1,1,1,0,0,0,1,0]));
  const bit=v=>v===0||v===1;
  const valid=c=>Number.isInteger(c.x)&&0<=c.x&&c.x<=18&&["l","b","lo","ba"].every(k=>bit(c[k]))&&c.lo===Math.floor((c.x+c.l)/10)&&c.b===Math.floor((c.x+c.ba)/10);
  const guard=(x,s,t)=>x%5===0||(x%5===1&&2*s+t<=5)||(x%5===2&&s===0&&t<=1)||(x%5===4&&(s===2||(s===1&&1<=t)));
  const guarded=cs=>guard(cs.s.x,cs.s.l+cs.s.ba,cs.v.l+cs.v.ba);
  const enc=c=>16*c.x+8*c.l+4*c.b+2*c.lo+c.ba;
  const dec=n=>({x:Math.floor(n/16),l:Math.floor(n/8)%2,b:Math.floor(n/4)%2,lo:Math.floor(n/2)%2,ba:n%2});
  const ng=c=>2*c.x+c.l+c.ba-10*(c.lo+c.b);
  const grow=(c,p)=>c.x+p.x+c.l+c.b-10*(c.lo+p.b);
  const savedValid=[];
  for(const [kind,arr]of [["future",I.future_states],["front",I.front_states],["older",I.older_states]]) {
    for(let z=0;z<arr.length;z++)for(const [name,c]of Object.entries(arr[z]))
      if(c&&typeof c==="object")savedValid.push(valid(c));
  }
  ok("every-saved-cell-valid",savedValid.every(Boolean));
  for(const k of ["f","a","e","q"])ok("bound-previous-term-"+k,
    JSON.stringify(I.previous_growing_terms[k])===JSON.stringify({f:{coefficient:11,back:1},a:{coefficient:7,back:0},e:{coefficient:11,back:1},q:{coefficient:1,back:0}}[k]));
  const seedMap=new Map();
  let joined=0,rejected14=0;
  const guard14Groups={};
  for(let oi=0;oi<I.older_states.length;oi++)for(let fi=0;fi<I.front_states.length;fi++) {
    const o=I.older_states[oi],f=I.front_states[fi]; if(o.f!==f.f.x)continue;
    for(let ui=0;ui<I.future_states.length;ui++) {
      const u=I.future_states[ui];if(f.d!==u.d.x)continue;joined++;
      const cs={m:o.m,k:o.k,j:o.j,c:o.c,b:o.b,f:f.f,a:f.a,e:f.e,d:u.d,u:u.u,r:u.r,q:u.q,s:u.s,v:u.v};
      if(!names.every(n=>valid(cs[n])))throw Error("joined-cell-invalid");
      for(let p=0;p<clocks.length;p++) {
        const n=names[p],t=names[p+1],c=cs[n];
        let want;
        if(!clocks[p])want=ng(c);
        else {
          const old=n==="m"?{x:o.prev,b:c.l}:{x:I.previous_growing_terms[n].coefficient,b:I.previous_growing_terms[n].back};
          want=grow(c,old);
        }
        if(want!==cs[t].x)throw Error("saved-column14-map-"+n+"-"+oi+"-"+fi+"-"+ui);
      }
      const group=[f.f.x,u.q.x,u.s.x,u.s.l+u.s.ba,u.v.l+u.v.ba].join("/");
      guard14Groups[group]??={F14:f.f.x,Q14:u.q.x,S14:u.s.x,s:u.s.l+u.s.ba,t:u.v.l+u.v.ba,kept:0,rejected:0};
      if(!guarded(cs)){rejected14++;guard14Groups[group].rejected++;continue;}
      guard14Groups[group].kept++;
      const row=names.map(n=>enc(cs[n])),key=JSON.stringify([o.prev,row]);
      if(!seedMap.has(key))seedMap.set(key,{previous_M13:o.prev,cells14:row,source_rows:[]});
      seedMap.get(key).source_rows.push([oi,fi,ui]);
    }
  }
  const seeds=[...seedMap.values()];
  const states=[],groupMap=new Map(),extensionCounts=seeds.map(()=>({before_guard15:0,after_guard15:0}));
  let complete=true,visited=0,beforeGuard=0,rejected15=0;
  const cells=(prev,x)=>{
    if(!Number.isInteger(x)||x<0||x>18)return[];
    const out=[];
    for(let ba=0;ba<=1;ba++){const c={x,l:prev.lo,b:prev.ba,lo:Math.floor((x+prev.lo)/10),ba};if(valid(c))out.push(c);}
    return out;
  };
  function record(seedIndex,cs) {
    beforeGuard++;extensionCounts[seedIndex].before_guard15++;
    if(!guarded(cs)){rejected15++;return;}
    if(states.length>=I.output_cap){complete=false;return;}
    const codes=names.map(n=>enc(cs[n]));
    states.push({seed:seedIndex,cells15:codes});
    extensionCounts[seedIndex].after_guard15++;
    const p=seeds[seedIndex],F14=dec(p.cells14[names.indexOf("f")]).x;
    const key=[p.previous_M13,F14,cs.f.x,cs.q.x,cs.s.x].join("/");
    if(!groupMap.has(key))groupMap.set(key,{M13:p.previous_M13,F14,F15:cs.f.x,Q15:cs.q.x,S15:cs.s.x,count:0,first_state:states.length-1});
    groupMap.get(key).count++;
  }
  function walk(seedIndex,prev,cs,p) {
    if(!complete)return;
    visited++;
    if(p===names.length-1){record(seedIndex,cs);return;}
    const n=names[p],t=names[p+1],x=clocks[p]?grow(cs[n],prev[n]):ng(cs[n]);
    for(const c of cells(prev[t],x)){cs[t]=c;walk(seedIndex,prev,cs,p+1);if(!complete)break;}
  }
  for(let si=0;si<seeds.length&&complete;si++) {
    const prev=Object.fromEntries(names.map((n,j)=>[n,dec(seeds[si].cells14[j])]));
    for(let x=0;x<=18&&complete;x++)for(const m of cells(prev.m,x)){walk(si,prev,{m},0);if(!complete)break;}
  }
  const uniq=a=>[...new Set(a)].sort((a,b)=>a-b);
  const projected={};
  for(const fv of [5,6,14,15]) {
    const a=states.filter(z=>dec(seeds[z.seed].cells14[5]).x===fv);
    projected[fv]={states:a.length,M13:uniq(a.map(z=>seeds[z.seed].previous_M13)),F15:uniq(a.map(z=>dec(z.cells15[5]).x)),Q15:uniq(a.map(z=>dec(z.cells15[11]).x)),S15:uniq(a.map(z=>dec(z.cells15[12]).x))};
  }
  ok("every-output-record-decodes",states.every(z=>z.cells15.length===names.length&&z.cells15.map(dec).every(valid)));
  ok("all-output-guards15",states.every(z=>{const c=Object.fromEntries(names.map((n,j)=>[n,dec(z.cells15[j])]));return guarded(c);}));
  return {
    schema:"p196-nine-eleven-new-guarded-column15-data-v1",
    status:complete?"COMPLETE_NECESSARY_LOCAL_DATA_ONLY":"PARTIAL_OUTPUT_CAP_NECESSARY_LOCAL_DATA_ONLY",
    source_context:I.source_context,
    semantics:{cell_code:"16*x+8*l+4*b+2*lo+ba",rows:names,clocks,previous_index:14,new_index:15,guard:"DoubleLowGuard(S,lS+backS_next,lV+backV_next)",no_occurrence_claim:true,no_symmetric_realization_claim:true,no_Lean_exclusion_claim:true},
    checks_count:checks.length,checks,
    counts:{saved_future:I.future_states.length,saved_front:I.front_states.length,saved_older:I.older_states.length,joined14:joined,rejected_guard14:rejected14,unique_guarded_seeds14:seeds.length,visited_partial_paths15:visited,complete_extensions_before_guard15:beforeGuard,rejected_guard15:rejected15,retained15:states.length,complete},
    guard14_groups:Object.values(guard14Groups),
    projections:projected,
    groups:[...groupMap.values()].sort((a,b)=>a.M13-b.M13||a.F14-b.F14||a.F15-b.F15||a.Q15-b.Q15||a.S15-b.S15),
    extension_counts:extensionCounts,seeds,states
  };
}
