function scalarEvidence() {
  const div = x => Math.floor(x/10), mod = x => x%10;
  const queries = [];
  function ng(name, low, high, output, positive) {
    const rows = []; let checked = 0;
    for (let x=positive?1:0; x<=18; x++) for (let right=0; right<=1; right++) {
      checked++;
      if (div(x+right)===high && mod(x+low)+mod(x+right)===output)
        rows.push({x,low,high,right,low_next:div(x+low),output});
    }
    queries.push({name,checked,rows}); return rows;
  }
  ng("nearest_ng_output2",0,0,2,true);
  ng("nearest_ng_output11",0,0,11,false);
  ng("nearest_ng_output4",0,1,4,false);
  ng("positive_ng_outer1_impossible",0,0,1,true);
  const outer=[];let checked=0;
  for(let x=1;x<=18;x++)for(let high_next=0;high_next<=1;high_next++){
    checked++;
    if(div(x+high_next)===1 && mod(x)+1===1)
      outer.push({x,low_next:div(x),high_next});
  }
  queries.push({name:"earlier_growth_outer1",checked,rows:outer});
  const second=[];checked=0;
  for(const a of outer)for(let x=0;x<=18;x++)for(let right=0;right<=1;right++){
    checked++;
    if(div(x+right)===a.high_next &&
       mod(x+a.low_next)+mod(a.x+a.high_next)===5)
      second.push({previous:a.x,x,low:a.low_next,high:a.high_next,
        right,low_next:div(x+a.low_next),output:5});
  }
  queries.push({name:"earlier_growth_second5",checked,rows:second});
  const third=[];checked=0;
  for(const a of second)for(let x=0;x<=18;x++)for(let right=0;right<=1;right++){
    checked++;
    if(div(x+right)===a.right &&
       mod(x+a.low_next)+mod(a.x+a.right)===12)
      third.push({previous:a.x,x,low:a.low_next,high:a.right,
        right,low_next:div(x+a.low_next),output:12});
  }
  queries.push({name:"earlier_growth_third12",checked,rows:third});
  const fourth=[];checked=0;
  for(const a of third)for(let x=0;x<=18;x++)for(let right=0;right<=1;right++){
    checked++;
    if(div(x+right)===a.right)
      fourth.push({previous:a.x,x,low:a.low_next,high:a.right,right,
        low_next:div(x+a.low_next),
        delayed:mod(a.x+a.right),
        output:mod(x+a.low_next)+mod(a.x+a.right)});
  }
  queries.push({name:"earlier_growth_fourth_delayed_lower",checked,rows:fourth});
  const final=[];checked=0;
  for(let x=0;x<=18;x++)for(let right=0;right<=1;right++){
    checked++;
    if(x>=7 && div(x+right)===0)
      final.push({x,low:1,high:0,right,output:mod(x+1)+mod(x+right)});
  }
  queries.push({name:"target_fourth_exact_scalar_alternatives",checked,rows:final});
  return {
    schema:"p196-two-eleven-four-local-scalar-evidence-v1",
    method:"Bounded one-column identities and only their explicitly supplied adjacent cuts; no row graph, orbit census or numeric witness search.",
    queries, positions:queries.reduce((s,q)=>s+q.checked,0),
    accepted_counts:queries.map(q=>q.rows.length),
    delayed_lower:Math.min(...fourth.map(x=>x.output)),
    terminal_values:[...new Set(final.map(x=>x.output))].sort((a,b)=>a-b),
    short_width:{earlier_width:3,successor_width:4,inner_pair:[1,2],fixed_values:[5,12],equal_required_by_actual_columnSum_symmetry:true},
    scope:"All terminal values are scalar alternatives only. No claim that each admits a complete finite canonical history or occurs on orbit196."
  };
}
