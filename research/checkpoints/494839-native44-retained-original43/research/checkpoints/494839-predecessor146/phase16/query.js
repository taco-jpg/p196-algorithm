function movingPhase16Inverse(earlier,leftRows){
 const expect=(x,m)=>{if(!x)throw Error(m);},norm=(q,c)=>{const ds=[];for(const x of q){ds.push((x+c)%10);c=Math.floor((x+c)/10);}return{ds,c};};
 const lr=leftRows[0],cut=4,rev=lr.slice().reverse(),L0=norm(lr.slice(0,cut),norm(lr.concat(lr),0).c).c,H0=norm(lr.slice(cut).reverse(),norm(rev.concat(rev),0).c).c,D0=(lr[(cut+19)%20]+norm(lr.slice((cut+20)%20).reverse(),norm(rev.concat(rev),0).c).c)%10;
 const nodes=[],children=new Map(),roots=new Map(),targets=[],targetMap=new Map(),records=[];let witnessChecks=0,rejectedGuards=0;
 const stateKey=s=>[s.L,s.H,s.D,s.last9?1:0,s.q7??-1,s.q8??-1].join(",");
 for(const type of ["A","B6","Bother"]){const states=[];for(let h1=0;h1<2;h1++)if(Math.floor((17+h1)/10)===H0)states.push({L:Math.floor((17+L0)/10),H:h1,D:(17+h1)%10,last9:false,q7:null,q8:null,witness:[17],count:1});const id=nodes.length;nodes.push({id,type,prefix:[],states,edges:[]});roots.set(type,id);}
 function targetFor(p){const row=(p.branch==="A"?earlier.known_prefixes.p17A:earlier.known_prefixes.p17B).concat([p.tenth,...p.tail]),type=p.branch==="A"?"A":p.tenth===6?"B6":"Bother",k=type+"|"+row.join(",");if(targetMap.has(k))return targetMap.get(k);let ni=roots.get(type);
  for(let j=0;j<13;j++){const childKey=ni+"/"+row[j];let nx=children.get(childKey);if(nx===undefined){const par=nodes[ni],map=new Map(),es=[],i=j+1;
   for(let si=0;si<par.states.length;si++){const s=par.states[si];for(let q=0;q<19;q++)for(let hn=0;hn<2;hn++){if(Math.floor((q+hn)/10)!==s.H||(q+s.L)%10+s.D!==row[j])continue;const L=Math.floor((q+s.L)/10);let ok=true,q7=s.q7,q8=s.q8;
    if(i===7){ok=q===5||q===14;q7=q;}if(i===8){ok=type==="A"?(q===4||q===13):((q===9&&hn===0&&s.q7===5)||q===18);q8=q;}
    if(i===9)ok=type==="A"?(q===18||(q===9&&s.q8===4&&hn===0&&L===0)):(q===4||q===13);
    if(i===10&&type==="B6")ok=q===2||q===11;if(!ok){rejectedGuards++;continue;}if(i>=9){q7=null;q8=null;}
    const n={L,H:hn,D:(q+hn)%10,last9:q===9,q7,q8,witness:s.witness.concat([q]),count:s.count},nk=stateKey(n),old=map.get(nk);if(old)old.count+=s.count;else map.set(nk,n);es.push({source:si,target_key:nk,q});
   }}
   const states=[...map.values()],ix=new Map(states.map((s,i)=>[stateKey(s),i]));nx=nodes.length;nodes.push({id:nx,parent:ni,type,value:row[j],prefix:par.prefix.concat([row[j]]),states,edges:es.map(e=>[e.source,ix.get(e.target_key),e.q])});children.set(childKey,nx);
  }ni=nx;}
  const nd=nodes[ni];for(const s of nd.states){const lo=norm(s.witness,L0),hi=norm(s.witness.slice().reverse(),s.H),raw=lo.ds.map((x,i)=>x+(i===0?D0:hi.ds[14-i]));expect(hi.c===H0&&lo.c===s.L&&raw[0]===12&&JSON.stringify(raw.slice(1))===JSON.stringify(row),"full exact moving16 witness");witnessChecks++;}
  const id=targets.length;targets.push({id,type,row17:row,node:ni});targetMap.set(k,id);return id;
 }
 const modes={baseline:new Map(),prefix16:new Map(),clock16:new Map()};let endpointRejects=0;
 for(let ri=0;ri<earlier.records.length;ri++){const r=earlier.records[ri];for(let gi=0;gi<r.groups.length;gi++){const g=r.groups[gi];if(!g.future_four.length||!g.predecessors17_four.length)continue;
  const choices=[];for(const pi of g.predecessors17_four){const p=earlier.graph17[pi],ti=targetFor(p),nd=nodes[targets[ti].node],allowed=[];nd.states.forEach((s,si)=>{if(s.last9&&s.L!==s.H&&p.c17===s.H)endpointRejects++;else allowed.push(si);});choices.push({predecessor17:pi,target16:ti,allowed_states:allowed});}
  const id=records.length;records.push({earlier_record:ri,earlier_group:gi,choices});
 }}
 const byEarlier=new Map(records.map((r,i)=>[r.earlier_record+"/"+r.earlier_group,i]));for(const [name,list]of Object.entries(earlier.modes.four17.witnesses?{roots:earlier.modes.four17.witnesses}:{}))for(const w of list)expect(byEarlier.has(w.witness.record+"/"+w.witness.group),"retained baseline witness");
 const pmap=new Map();for(const p of earlier.modes.four17.surviving_parameters)pmap.set([p.V,p.K,p.x,p.y].join(","),p);
 const priorRootByRecord=new Map();for(const [name,mode]of Object.entries(earlier.modes))for(const w of mode.witnesses){const old=priorRootByRecord.get(w.witness.record);if(old&&old!==w.parameter)throw Error("one record one root");priorRootByRecord.set(w.witness.record,w.parameter);}
 const fixedRecordRoot=earlier.record_parameters;expect(Array.isArray(fixedRecordRoot)&&fixedRecordRoot.length===earlier.records.length,"explicit saved root lineage");
 for(let i=0;i<records.length;i++){const r=records[i],k=fixedRecordRoot[r.earlier_record];expect(pmap.has(k),"current root");if(!modes.baseline.has(k))modes.baseline.set(k,{record:i});
  const p=r.choices.findIndex(c=>nodes[targets[c.target16].node].states.length>0);if(p>=0&&!modes.prefix16.has(k))modes.prefix16.set(k,{record:i,choice:p});
  const q=r.choices.findIndex(c=>c.allowed_states.length>0);if(q>=0&&!modes.clock16.has(k))modes.clock16.set(k,{record:i,choice:q,state:r.choices[q].allowed_states[0]});
 }
 expect(modes.baseline.size===156,"exact baseline156");const out={};for(const[n,map]of Object.entries(modes)){const live=[...pmap.values()].filter(p=>map.has([p.V,p.K,p.x,p.y].join(",")));out[n]={roots:live.length,triples:new Set(live.map(p=>[p.V,p.K,p.x].join(","))).size,surviving_parameters:live,excluded_parameters:[...pmap.values()].filter(p=>!map.has([p.V,p.K,p.x,p.y].join(","))),witnesses:[...map.entries()].map(([parameter,witness])=>({parameter,witness}))};}
 return{schema:"P196.moving16-fixed-prefix-inverse.v1",status:"COMPUTATIONAL_ONLY_NOT_LEAN_VERIFIED",inlets:{low:L0,high:H0,previous_high_digit:D0,source_head:17},nodes,targets,records,modes:out,counts:{prefix_nodes:nodes.length,target17_rows:targets.length,context_groups:records.length,full_new_edge16_checks:witnessChecks,rejected_sparse_guards:rejectedGuards,rejected_clock16_endpoint:endpointRejects},source_width_lower_bound:14,old_queries_replayed:0,Lean_invocations:0};
}