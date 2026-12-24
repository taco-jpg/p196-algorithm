function glueSavedStationaryEdges(data, masked, union, edgeBudget=20000) {
  const assert=(p,s)=>{if(!p)throw Error(s);};
  const growth=[1,1,0,0,0,0,1,0,1,0], tracked=[[3,1],[5,2],[7,4]];
  const boundary=data.m+5, known=new Map(union.known);
  const stateKey=s=>JSON.stringify(s), productKey=(s,m)=>s+"|"+m;
  const middle=(states,cd)=>{
    let q=cd===null?[]:[2*cd], mask=0;const centres=[q.slice()];
    for(let j=0;j<10;j++){
      const bit=tracked.find(x=>x[0]===j);if(bit&&q.some(v=>v>=10))mask|=bit[1];
      const [low,high,delay]=states[j];let carry=low, ds=[];
      for(const v of q){ds.push((v+carry)%10);carry=Math.floor((v+carry)/10);}
      if(carry!==high)return null;
      if(growth[j])ds.push(delay);
      q=ds.map((v,i)=>v+ds[ds.length-1-i]);centres.push(q);
    }
    return q.every(v=>v===0||v===11)?{mask,centres}:null;
  };
  const records=new Map(),queue=[];let visits=0,limited=false;
  data.stages[boundary-1].states.forEach((n,index)=>{
    const key=stateKey(n.states);
    for(const mask of masked.masked_stages[boundary-1].state_masks[index]){
      const pk=productKey(key,mask);
      if(!records.has(pk)){records.set(pk,{state:key,mask,parent:null,seed:{index,mask}});queue.push(pk);}
    }
  });
  const completions=[],unknown=new Set();let full=null;
  for(let qi=0;qi<queue.length;qi++){
    const pk=queue[qi],r=records.get(pk),states=JSON.parse(r.state);
    for(const cd of [null,0,1,2,3,4,5,6,7,8,9]){
      const c=middle(states,cd);
      if(c){const record={product:pk,centre_digit:cd,centre_mask:c.mask,final_mask:r.mask|c.mask,centres:c.centres};
        completions.push(record);if(record.final_mask===7&&!full)full=record;}
    }
    const outgoing=known.get(r.state);if(!outgoing){unknown.add(r.state);continue;}
    for(const edge of outgoing){
      if(visits>=edgeBudget){limited=true;break;}visits++;
      const bits=tracked.reduce((v,[j,b])=>v|(edge.coefficients[j]>=10?b:0),0), mask=r.mask|bits;
      const target=productKey(edge.to,mask);
      if(!records.has(target)){records.set(target,{state:edge.to,mask,parent:pk,edge});queue.push(target);}
    }
    if(limited)break;
  }
  function reconstruct(c){
    const tail=[];let r=records.get(c.product);
    while(r.parent!==null){tail.push(r.edge.coefficients);r=records.get(r.parent);}
    tail.reverse();
    let index=r.seed.index,mask=r.seed.mask;const prefix=[];
    for(let k=boundary;k>0;k--){
      const p=masked.masked_stages[k-1].witness_predecessors.find(x=>x[0]===index&&x[1]===mask);
      assert(p!==undefined,"Missing saved prefix pointer");
      prefix.push(data.stages[k-1].edges[p[4]].coefficients);index=p[2];mask=p[3];
    }
    prefix.reverse();const columns=prefix.concat(tail),k=columns.length;
    const words=Array.from({length:11},(_,j)=>{
      const h=columns.map(x=>x[j]);return h.concat(c.centres[j],h.slice().reverse());});
    const q=words[0],L=q.length,ds=Array(L).fill(0);
    for(let j=0;j<Math.floor(L/2);j++){ds[j]=Math.max(0,q[j]-9);ds[L-1-j]=q[j]-ds[j];}
    if(L%2)ds[Math.floor(L/2)]=q[Math.floor(L/2)]/2;
    let n=BigInt(ds.slice().reverse().join(""));const numbers=[],palindromes=[],widths=[];
    const rev=n=>BigInt(n.toString().split("").reverse().join(""));
    for(let j=0;j<12;j++){
      numbers.push(String(n));widths.push(String(n).length);palindromes.push(n===rev(n));
      if(j<11){const a=String(n).split("").reverse().map(Number),p=a.map((v,i)=>v+a[a.length-1-i]);
        assert(JSON.stringify(p)===JSON.stringify(words[j]),"Full paired word mismatch row"+j);}
      if(j<10)assert(String(n+rev(n)).length===String(n).length+growth[j],"Actual growth mismatch");
      n+=rev(n);
    }
    assert(palindromes[11],"Final palindrome missing");
    assert(!palindromes.slice(0,11).some(Boolean),"An earlier palindrome invalidates full mask");
    return {m:data.m,b:data.b,boundary,tail_columns:tail.length,total_columns:k,
      R_width:L,centre_digit:c.centre_digit,prefix_seed:r.seed,columns,centres:c.centres,
      paired_words:words,numbers,palindromes,widths};
  }
  return {status:"COMPUTATIONAL_ONLY_SAVED_EDGE_GLUE",m:data.m,b:data.b,boundary,
    original_transition_evaluations:0,retained_product_edge_visits:visits,edgeBudget,limited,
    reachable_product_count:records.size,missing_outgoing_states:[...unknown],
    closed_original_transition_graph:!limited&&unknown.size===0,
    completion_count:completions.length,completion_masks:[...new Set(completions.map(c=>c.final_mask))],
    full_mask_witness:full?reconstruct(full):null,records:[...records],completions};
}
