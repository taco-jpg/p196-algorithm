export function verifySavedNontrappedControl(control, existing, deltas, cacheEntries) {
  const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y), cache=new Map(cacheEntries);
  const fail=s=>{throw Error(s);};
  if(control.m!==6||control.b!==0||control.depth!==24||control.path.length!==24)fail("scope");
  const growth=[1,1,0,0,0,0,1,0,1,0];
  if(!eq(control.growth,growth))fail("growth");
  const stages=[...existing.stages,...deltas.filter(x=>x.width<=18)];
  let mask=0,route=1,transitions=0,coupledEmissions=0,provenanceEdges=0,rawTrapHits=0;
  const firstHigh={K:null,I:null,G:null},rows=Array.from({length:11},()=>[]);
  for(let column=0;column<24;column++){
    const p=control.path[column];
    if(p.column!==column||p.source.length!==10||p.target.length!==10||p.coefficients.length!==11)fail("shape");
    if(column===0){if(!eq(p.source,growth.map(g=>[0,g,g])))fail("initial state");}
    else if(!eq(p.source,control.path[column-1].target))fail("state discontinuity");
    if(p.route_source!==route)fail("route discontinuity");
    const prov=p.provenance;
    if(prov.kind==="retained_original_stage"){
      const stage=stages.find(x=>x.width===column+1),e=stage?.edges[prov.edge_index];
      if(!e||!eq(JSON.parse(e.from),{states:p.source,route:p.route_source})||
         !eq(JSON.parse(e.to),{states:p.target,route:p.route_target})||
         !eq(e.coefficients,p.coefficients))fail("original-stage provenance");
    }else if(prov.kind==="saved_complete_outgoing"){
      if(prov.source_state!==JSON.stringify(p.source))fail("cached source");
      const e=cache.get(prov.source_state)?.[prov.cached_edge_index];
      if(!e||e.to!==JSON.stringify(p.target)||!eq(e.coefficients,p.coefficients))fail("cached provenance");
    }else fail("unknown provenance kind");
    provenanceEdges++;
    for(let row=0;row<10;row++){
      const q=p.coefficients[row],s=p.source[row],t=p.target[row],b=t[1],g=growth[row];
      if(!Number.isInteger(q)||q<0||q>18||(column===0&&q===0))fail("coefficient/started");
      if(!s.every(Number.isInteger)||!t.every(Number.isInteger)||b<0||b>1)fail("state/port");
      if(Math.floor((q+b)/10)!==s[1])fail("original reflected quotient");
      const expected=[Math.floor((q+s[0])/10),b,g?(q+b)%10:0];
      if(!eq(t,expected))fail("original nextState");
      const output=(q+s[0])%10+(g?s[2]:(q+b)%10);
      if(output!==p.coefficients[row+1])fail("literal coupled emission");
      transitions++;coupledEmissions++;
    }
    for(let row=0;row<11;row++){
      rows[row].push(p.coefficients[row]);
      if(column<control.fixed_prefixes[row].length&&p.coefficients[row]!==control.fixed_prefixes[row][column])fail("fixed prefix");
    }
    if(![0,11].includes(p.coefficients[10]))fail("binary D");
    if(column>=2&&column<=control.m+2){
      const q=p.coefficients[5];
      if(q===9&&(route===1||route===3)){}
      else if(q===(route===1||route===2?14:4))route=(route+1)%4;
      else fail("original neutral Route");
    }
    if(route!==p.route_target)fail("route target");
    for(const [row,bit,name] of [[3,1,"K"],[5,2,"I"],[7,4,"G"]])if(p.coefficients[row]>=10){
      mask|=bit;if(firstHigh[name]===null)firstHigh[name]=column;
    }
    for(const s of [p.source,p.target])for(const row of [0,1,6,8]){
      const f=s[row],e=s[row+1];
      if((f[0]===0&&f[1]===1&&f[2]===0&&e[1]===1)||
         (f[0]===1&&f[1]===0&&f[2]===9&&e[1]===0))rawTrapHits++;
    }
  }
  if(mask!==7||mask!==control.final_mask||control.initial_mask!==0)fail("mask");
  if(cache.has(JSON.stringify(control.path.at(-1).target))!==control.terminal_known_outgoing)fail("terminal-cache flag");
  const s=control.path.at(-1).target,p=s[1],l=s[2],k=s[3],j=s[4],i=s[5],h=s[6],g=s[7];
  const premises=p[2]===0&&l[0]===0&&l[1]===1&&k[0]===1&&k[1]===1&&j[0]===0&&i[0]===1&&g[1]===1;
  if(!premises||h[0]+h[2]!==1||rawTrapHits!==0)fail("new-bound control");
  return {status:"EXACT_RETAINED_PATH_ARITHMETIC_CHECK_PASS",columns:24,original_transitions:transitions,
    coupled_emissions:coupledEmissions,original_edge_provenance:provenanceEdges,first_high_columns:firstHigh,
    final_mask:mask,route_interval:[2,8],route_final:route,raw_high_or_low_pair_pattern_hits:rawTrapHits,
    terminal_known_outgoing:control.terminal_known_outgoing,terminal_seven_row_premises:true,
    terminal_H_low_plus_delay:1,next_column_excluded_by_source_only_lemma:true,
    rows,new_outgoing_queries:0,native_proof_acceptance:false,
    limitations:["This is a coupled prefix, not a physical centre or complete canonical word.",
      "No ordinary seed, actual196 reachability, residue phase or S-to-R predecessor is supplied.",
      "The source-only seven-row theorem is not compiled; arithmetic checks do not confer Lean acceptance."]};
}
