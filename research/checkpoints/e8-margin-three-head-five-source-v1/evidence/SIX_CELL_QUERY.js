function headFivePrefixQuery(input) {
  const div=x=>Math.floor(x/10), mod=x=>x%10;
  function lowPort(u){return u<=15?u%2:1-u%2;}
  function scans(u,row,tail){
    const low=[lowPort(u)], high=Array(row.length+1);high[row.length]=tail;
    for(let i=0;i<row.length;i++) low.push(div(row[i]+low[i]));
    for(let i=row.length-1;i>=0;i--) high[i]=div(row[i]+high[i+1]);
    return {low,high};
  }
  function prune(u,row,H){
    const a=row[0],h=H[1];
    if(u===9) return (a<=3&&h===0)||(a>=4&&a<=7&&h===1);
    if(u===11) return [[1,0],[3,0],[5,1],[7,1]].some(v=>v[0]===a&&v[1]===h);
    if(u===13) return (a===3&&h===0)||(a===7&&h===1);
    if(u===15) return a===7&&h===1&&((row[1]===12&&H[2]===1)||(row[1]===17&&H[2]===0));
    if(u===16) return a===5||a===14;
    if(u===17||u===19||u===21) return a===12&&h===1;
    if(u===18||u===20) return a===5;
    if(u===22) return a===5&&mod(a+1)+mod(16+H[0])===12;
    return true;
  }
  const results=[];
  for(const d of input.correlated_initial_parameters.d){
    for(let x=2;x<=9;x++){
      const m=d+x-2;if(m>8) continue;
      const initial=[5,2*x,2*m,18,18,18];
      let frontier=[{row:initial,history:[]}];
      const layers=[];
      for(let u=8;u<=22;u++){
        const next=new Map(),accepted=[],rejected=[];
        for(const s of frontier) for(const tail of [0,1]){
          const {low,high}=scans(u,s.row,tail);
          const state={row:s.row,tail,low,high};
          if(!prune(u,s.row,high)){rejected.push(state);continue;}
          const history=s.history.concat([{u,...state}]);accepted.push(state);
          if(u===22) {next.set(JSON.stringify(s.row),{row:s.row,history});continue;}
          const bulk=u<=14?0:16;
          const raw=s.row.map((a,i)=>u%2===0?
            mod(a+low[i])+mod((i===0?bulk:s.row[i-1])+high[i]):
            mod(a+low[i])+mod(a+high[i+1]));
          const row=u===15?raw.slice(1):raw;
          if(row.some(a=>a<0||a>18)) throw Error("coefficient bound");
          const key=JSON.stringify(row);
          if(!next.has(key)) next.set(key,{row,history});
        }
        layers.push({u,incoming:frontier.map(s=>s.row),accepted,rejected,outgoing:[...next.values()].map(s=>s.row)});
        frontier=[...next.values()];
        if(frontier.length===0) break;
      }
      results.push({d,x,m,initial,layers,surviving_paths:frontier.map(s=>s.history)});
    }
  }
  return {schema:"e8-margin-three-head-five-prefix-finite-result-v1",input,results,
    summary:results.map(r=>({d:r.d,x:r.x,m:r.m,last_phase:r.layers.at(-1).u,
      accepted_counts:r.layers.map(l=>l.accepted.length),survivors:r.surviving_paths.length})),
    status:"FINITE_NECESSARY_EQUATIONS_ONLY_NO_LEAN_OR_ACTUAL_RETURN_CLAIM"};
}
