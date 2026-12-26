function selectFiveRowCutCertificates(d,oldFour,priorLate,suffix,novelCodes,leftRows,fourCodes,roots){
 const ok=(p,m)=>{if(!p)throw Error(m);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),bad5=new Set(novelCodes),bad4=new Set(fourCodes),lowCache=new Map(),newLow=[],used=new Map();
 const norm=(q,c)=>{for(const x of q)c=Math.floor((x+c)/10);return c;},inlet=t=>{const r=leftRows[t%8];return norm(r.slice(0,Math.floor((t+3)/4)%20),norm(r.concat(r),0));};
 for(const x of [...oldFour.low_carry_records,...priorLate.new_low_carry_records])lowCache.set(x.phase+"|"+x.row.join(","),x.low_exit);
 function low(t,q){const k=t+"|"+q.join(",");if(!lowCache.has(k)){const l=norm(q,inlet(t));ok(l<2,"low bit");lowCache.set(k,l);newLow.push({phase:t,row:q,left_low:inlet(t),low_exit:l});}return lowCache.get(k);}
 const inv36=new Map(oldFour.join36.map((j,i)=>[j,i]));oldFour.join36.forEach((j,i)=>ok(same(d.early_stages.at(-1).states[i],d.common_stages[0].states[j]),"join36 row"));
 const flat=[...d.early_stages,...d.common_stages.slice(1).map((s,i)=>i===0?{...s,edges:s.edges.map(e=>[inv36.get(e[0]),e[1],e[2]])}:s)],inv45={A:new Map(),B:new Map()};
 oldFour.join45.forEach((x,i)=>{inv45[x.branch].set(x.index,i);ok(same(d.common_stages.at(-1).states[i],(x.branch==="A"?d.twelve_fourteen_branch:d.other45_branch)[0].states[x.index]),"join45 row");});
 for(let j=1;j<d.twelve_fourteen_branch.length;j++){const a=d.twelve_fourteen_branch[j],b=d.other45_branch[j],pa=d.twelve_fourteen_branch[j-1];ok(a.phase===b.phase,"phase");flat.push({phase:a.phase,states:[...a.states,...b.states],edges:[...a.edges.map(e=>[j===1?inv45.A.get(e[0]):e[0],e[1],e[2]]),...b.edges.map(e=>[j===1?inv45.B.get(e[0]):pa.states.length+e[0],e[1],a.states.length+e[2]])]});}
 const saved53=suffix.source_stages[0],mapping=priorLate.mapping53;ok(flat.at(-1).phase===53&&flat.at(-1).states.length===mapping.length,"53shape");mapping.forEach((j,i)=>ok(same(flat.at(-1).states[i],saved53.states[j]),"53row"));
 const edges54=[];suffix.source_stages[1].edges.forEach(e=>mapping.forEach((j,i)=>{if(j===e[0])edges54.push([i,e[1],e[2]]);}));
 flat.push({...suffix.source_stages[1],edges:edges54},...suffix.source_stages.slice(2));const stage=new Map(flat.map(x=>[x.phase,x])),out=new Map();
 for(const s of flat.slice(1)){const m=new Map(),p=stage.get(s.phase-1);s.edges.forEach((e,j)=>{ok(p.states[e[0]]&&s.states[e[2]],"bounds");const k=e[0]+"/"+e[1];ok(!m.has(k),"deterministic");m.set(k,{target:e[2],index:j});});out.set(s.phase-1,m);}const edge=(s,i,c)=>out.get(s)?.get(i+"/"+c);
 const key=p=>[p.V,p.K,p.x,p.y].join(","),nodeKey=n=>n.join(","),rootRecords=[],seedMap=new Map(),guard=(t,q)=>t===55?q[0]===7&&q[1]===6:t===56?q[0]===14&&q[1]===12:t===57?[2,7,9].includes(q[1]):true;
 for(const root of roots){const ri=d.parameters.findIndex(p=>key(p)===key(root));ok(ri>=0,"root");const q=stage.get(22).states[ri],seeds=[];
  for(let c22=0;c22<2;c22++){const a=edge(22,ri,c22);if(!a)continue;
   for(let c=0;c<2;c++)for(let n=0;n<2;n++)for(let e=0;e<2;e++){
    if(root.c24_required!==null&&n!==root.c24_required)continue;
    if(q.at(-1)===9&&low(22,q)!==c22&&c===c22)continue;
    const node=[a.target,c,n,e];seedMap.set(nodeKey(node),node);seeds.push({c22,edge22:a.index,node});
   }
  }
  rootRecords.push({...root,row22_index:ri,row22:q,seeds});
 }
 let current=[...seedMap.values()].sort((a,b)=>nodeKey(a).localeCompare(nodeKey(b)));const levels=[],codes=new Set();
 for(let s=23;s<=61;s+=2){
  const Q=stage.get(s),R=stage.get(s+1),S=stage.get(s+2),T=stage.get(s+3),U=stage.get(s+4),dest=new Map(),links=[],closed=[],counts={edge:0,guard:0,clock:0,three:0,five:0};
  for(let ni=0;ni<current.length;ni++){const [i,c,n,e]=current[ni],q=Q.states[i],a=edge(s,i,c);if(!a){counts.edge++;continue;}const r=R.states[a.target],b=edge(s+1,a.target,n);if(!b){counts.edge++;continue;}const z=S.states[b.target];
   if(!guard(s,q)||!guard(s+1,r)||!guard(s+2,z)){counts.guard++;continue;}
   if(r.at(-1)===9&&low(s+1,r)!==n&&e===n){counts.clock++;continue;}
   if(r.at(-1)===9&&low(s,q)!==c&&n===c&&low(s+1,r)===c&&e===c){counts.three++;continue;}
   const ce=edge(s+2,b.target,e);if(!ce){counts.edge++;continue;}const w=T.states[ce.target];
   for(let f=0;f<2;f++){const de=edge(s+3,ce.target,f);if(!de){counts.edge++;continue;}const u=U.states[de.target];if(!guard(s+3,w)||!guard(s+4,u)){counts.guard++;continue;}
    for(let g=0;g<2;g++){
     const bits=512*low(s,q)+256*c+128*low(s+1,r)+64*n+32*low(s+2,z)+16*e+8*low(s+3,w)+4*f+2*low(s+4,u)+g,code=100*bits+10*((r.at(-1)+n)%10)+(w.at(-1)+f)%10;
     if(bad5.has(code)){counts.five++;codes.add(code);closed.push([ni,f,g,code]);continue;}
     const node=[b.target,e,f,g],nk=nodeKey(node);dest.set(nk,node);links.push([ni,f,g,node,a.index,b.index,ce.index,de.index,code]);
    }
   }
  }
  const next=[...dest.values()].sort((a,b)=>nodeKey(a).localeCompare(nodeKey(b)));levels.push({phase:s,nodes:current,links,closed,counts,next_count:next.length});current=next;
 }
 const terminalAllowed=new Set(suffix.modes[2].levels.find(l=>l.phase===63).links.map(x=>[x[0],x[1],x[2],x[4]].join(","))),terminalSurvivors=current.filter(n=>terminalAllowed.has(nodeKey(n)));
 const states=flat.map(s=>({phase:s.phase,states:s.states,edges:s.edges}));
 return{schema:"P196.five-row-cut-forward-certificate-selection.v1",status:"SOURCE_DATA_ONLY_NOT_LEAN_VERIFIED",roots:rootRecords,levels,terminal:{phase:63,nodes:current,survivors:terminalSurvivors},used_bad_codes:[...codes].sort((a,b)=>a-b),new_low_carry_records:newLow,source_stages:states,counts:{roots:roots.length,seed_nodes:seedMap.size,stage_nodes:levels.reduce((n,l)=>n+l.nodes.length,0),links:levels.reduce((n,l)=>n+l.links.length,0),bad_code_occurrences:levels.reduce((n,l)=>n+l.closed.length,0),bad_codes:codes.size,terminal_nodes:current.length,terminal_survivors:terminalSurvivors.length},scope:"Forward certificate selection on five explicit root scopes, with only actual saved edges, explicit55/56/57guards, clock-one/three-row predicates and all five-cell zero-outdegree exclusions. No old backward mask or four-row predicate is assumed. Fifth root is conditional on c24=1; its actual incoming supplier remains separate.",old_model_calls:0,old_selector_replays:0,Lean_invocations:0};
}