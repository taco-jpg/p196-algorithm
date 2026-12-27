// Bounded independent verification of retained finite certificates only.
// No Lean execution, physical return witness, or external input acquisition.
export const auditFiniteCertificates = function(source,evidence) {
  const checks=[], layers={}, layerRows=[], stepRows=[], cycles=[], failures=[];
  function check(name,ok,detail={}) { const row={name,status:ok?"PASS":"FAIL",...detail}; checks.push(row); if(!ok) failures.push(row); }
  const range=Array.from({length:304},(_,i)=>i);
  const decode=u=>[Math.floor(u/16),Math.floor(u/8)%2,Math.floor(u/4)%2,Math.floor(u/2)%2,u%2];
  const encode=(a,l,h,p,q)=>16*a+8*l+4*h+2*p+q;
  const arcEncoded=(u,v)=> {
    const m=(Math.floor(v/16)+Math.floor(v/8)%2)%10+(Math.floor(u/16)+Math.floor(v/4)%2)%10;
    if(Math.floor(v/8)%2!==Math.floor((Math.floor(u/16)+Math.floor(u/8)%2)/10) ||
       Math.floor(u/4)%2!==Math.floor((Math.floor(u/16)+Math.floor(v/4)%2)/10) ||
       Math.floor(v/2)%2!==Math.floor((m+Math.floor(u/2)%2)/10) ||
       u%2!==Math.floor((m+v%2)/10)) return null;
    return {mid:m,out:(m+Math.floor(u/2)%2)%10+(m+v%2)%10,
            residue:((m+Math.floor(u/2)%2)%10+(m+v%2)%10)%9};
  };
  const arcTuple=(u,v)=>{
    const [a,l,h,p,q]=decode(u),[a1,l1,h1,p1,q1]=decode(v);
    if(l1!==Math.floor((a+l)/10)||h!==Math.floor((a+h1)/10)) return null;
    const b=(a1+l1)%10+(a+h1)%10;
    if(p1!==Math.floor((b+p)/10)||q!==Math.floor((b+q1)/10)) return null;
    const z=(b+p)%10+(b+q1)%10;
    return {mid:b,out:z,residue:z%9};
  };
  check("finite_state_count",range.length===19*2**4,{states:range.length});
  check("complete_encode_decode_bijection",range.every(u=>encode(...decode(u))===u&&decode(u)[0]<=18&&decode(u).slice(1).every(x=>x===0||x===1)),{states:304});
  const incoming=Array.from({length:9},()=>Array.from({length:304},()=>[]));
  let relationEqual=true,nonnegative=true,edges=0;
  for(const u of range)for(const v of range) {
    const x=arcEncoded(u,v),y=arcTuple(u,v);
    if(JSON.stringify(x)!==JSON.stringify(y)) relationEqual=false;
    if(x){edges++;incoming[x.residue][v].push(u);if(x.mid<0||x.mid>18||x.out<0||x.out>18)nonnegative=false;}
  }
  check("all_encoded_arcs_equal_independent_actual_tuple_equations",relationEqual,{ordered_pairs:304*304,valid_scan_arcs:edges});
  check("derived_middle_and_output_coefficients_bounded",nonnegative,{uses_free_B_bound:false});
  const expectedCounts=[304,224,184,142,108,102,86,74,73,69,57,36,29,21,5,0];
  for(const d of [2,7]) {
    const ev=evidence.layers.find(x=>x.d===d);
    check(`evidence_layers_${d}_shape`,!!ev&&ev.layers.length===16&&ev.counts.length===16);
    let S=range.slice();
    for(let i=0;i<=15;i++) {
      const re=new RegExp("^private def layer"+d+"_"+i+" : List Nat := (.*)$","m");
      const m=source.match(re);
      let stated=null;
      if(m)stated=i===0&&m[1]==="List.range 304"?range.slice():JSON.parse(m[1]);
      layers[`layer${d}_${i}`]=stated;
      const exact=JSON.stringify(stated)===JSON.stringify(S);
      check(`layer_${d}_${i}_complete_source_literal`,exact,{count:S.length});
      check(`layer_${d}_${i}_complete_retained_evidence`,JSON.stringify(ev.layers[i])===JSON.stringify(S));
      check(`layer_${d}_${i}_count`,ev.counts[i]===S.length&&S.length===expectedCounts[i],{count:S.length});
      check(`layer_${d}_${i}_canonical_state_order`,Array.isArray(stated)&&stated.every((v,j)=>Number.isInteger(v)&&v>=0&&v<304&&(j===0||stated[j-1]<v)));
      layerRows.push({parameter:d,index:i,residue_next:i<15?(i%2===0?d:9-d):null,count:S.length,states:S.slice()});
      if(i<15) {
        const res=i%2===0?d:9-d,decl=`private theorem step${d}_${i} : advance layer${d}_${i} ${res}=layer${d}_${i+1} := by decide`;
        check(`step_${d}_${i}_ordinary_decide_statement_exact`,source.includes(decl),{residue:res});
        const set=new Set(S),next=range.filter(v=>incoming[res][v].some(u=>set.has(u)));
        stepRows.push({parameter:d,index:i,residue:res,from_count:S.length,to_count:next.length,ordered_pair_upper_bound:S.length*304,method:"Independent tuple recurrence; complete target set in ascending range304 order"});
        S=next;
      }
    }
    check(`empty_layer_${d}_15`,S.length===0);
  }
  const matches=[...source.matchAll(/private theorem remaining_parameter_(\d+)_local_cycle\s*:\s*localCycle (\d+) (\d+) (\[[^\n]*\])=true := by decide/g)];
  check("six_complete_closed_local_cycle_declarations",matches.length===6&&JSON.stringify(matches.map(m=>+m[1]))===JSON.stringify([1,3,4,5,6,8]));
  for(const m of matches) {
    const d=+m[1],statedD=+m[2],parity=+m[3],xs=JSON.parse(m[4]),ev=evidence.remaining_parameter_closed_local_walks.find(x=>x.d===d);
    check(`cycle_${d}_scope`,d===statedD&&parity<=1&&xs.length>0&&xs.length%2===0&&xs.every(u=>u>=0&&u<304),{parity,length:xs.length});
    const arcs=xs.map((u,i)=>({u,v:xs[(i+1)%xs.length],parity:(parity+i)%2,arc:arcTuple(u,xs[(i+1)%xs.length])}));
    check(`cycle_${d}_all_ordinary_decide_arcs`,arcs.every(x=>x.arc&&x.arc.residue===(x.parity===0?d:9-d)),{arcs:arcs.length});
    check(`cycle_${d}_evidence_shape`,!!ev&&ev.periodicLocalWitness.length===xs.length);
    const rows=ev.periodicLocalWitness;
    for(let i=0;i<rows.length;i++) {
      const row=rows[i],a=arcs[i],expectedState=a.u+304*a.parity,expectedTo=a.v+304*((a.parity+1)%2);
      check(`cycle_${d}_witness_${i}_state`,row.state===expectedState&&row.to===expectedTo&&JSON.stringify(row.tuple)===JSON.stringify(decode(a.u)),{state:expectedState,to:expectedTo});
      check(`cycle_${d}_witness_${i}_lift`,row.lift===Math.floor(a.arc.out/9),{output:a.arc.out,lift:row.lift});
    }
    cycles.push({d,parity,states:xs,arcs:arcs.map(x=>({...x,from_tuple:decode(x.u),to_tuple:decode(x.v)})),physical_return_claim:false});
  }
  check("no_d2_or_d7_cycle_witness_claimed",JSON.stringify(evidence.other_parameters_have_local_cycles)===JSON.stringify([1,3,4,5,6,8]));
  check("six_cycle_certificate_count",evidence.lean_private_cycle_certificate_count===6);
  return {schema:"e8-phase-six-residue-two-seven-independent-finite-certificate-audit-v1",source_states:304,ordered_pair_checks:304*304,valid_scan_arcs:edges,layer_count:32,ordinary_decide_layer_equalities:30,layer_rows:layerRows,step_rows:stepRows,cycle_certificates:cycles,checks,check_count:checks.length,failures,compiled:false,source_execution:false,new_physical_census:false};
};
export const auditRetainedCycleMetadata = function(evidence){
 const decode=u=>[Math.floor(u/16),Math.floor(u/8)%2,Math.floor(u/4)%2,Math.floor(u/2)%2,u%2];
 const edges=[];
 for(let u=0;u<304;u++)for(let v=0;v<304;v++){
  const [a,l,h,p,q]=decode(u),[a1,l1,h1,p1,q1]=decode(v);
  if(l1!==Math.floor((a+l)/10)||h!==Math.floor((a+h1)/10))continue;
  const b=(a1+l1)%10+(a+h1)%10;
  if(p1!==Math.floor((b+p)/10)||q!==Math.floor((b+q1)/10))continue;
  edges.push([u,v,((b+p)%10+(b+q1)%10)%9]);
 }
 const checks=[],rows=[];
 for(const ev of evidence.remaining_parameter_closed_local_walks){
  const adj=Array.from({length:608},()=>[]);
  for(let parity=0;parity<2;parity++)for(const[u,v,d]of edges)if(d===(parity===0?ev.d:9-ev.d))adj[u+304*parity].push(v+304*(1-parity));
  let timer=0;const disc=Array(608).fill(-1),low=Array(608).fill(-1),stack=[],on=Array(608).fill(false),components=[];
  function dfs(v){disc[v]=low[v]=timer++;stack.push(v);on[v]=true;for(const w of adj[v])if(disc[w]<0){dfs(w);low[v]=Math.min(low[v],low[w]);}else if(on[w])low[v]=Math.min(low[v],disc[w]);if(low[v]===disc[v]){const c=[];let w;do{w=stack.pop();on[w]=false;c.push(w);}while(w!==v);components.push(c);}}
  for(let v=0;v<608;v++)if(disc[v]<0)dfs(v);
  const cyclic=components.filter(c=>c.length>1||adj[c[0]].includes(c[0]));
  const actual={d:ev.d,cyclicComponents:cyclic.length,cyclicStateCount:cyclic.reduce((n,c)=>n+c.length,0),maxComponent:cyclic.reduce((n,c)=>Math.max(n,c.length),0)};
  for(const k of ["cyclicComponents","cyclicStateCount","maxComponent"])checks.push({name:`retained_local_graph_${ev.d}_${k}`,status:actual[k]===ev[k]?"PASS":"FAIL",expected:ev[k],actual:actual[k]});
  rows.push({...actual,scope:"Finite two-edge projected relation with parity; no actual-return realization"});
 }
 return{schema:"e8-phase-six-residue-two-seven-retained-cycle-metadata-audit-v1",checks,rows,finite_vertices_per_parameter:608,relation_unchanged:true};
};
