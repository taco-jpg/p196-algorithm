function coupledSixthForFourthEight(){
  const results=[],counts={};
  const low=h=>h.reduce((c,v)=>Math.floor((v+c)/10),0);
  for(const u of[0,1])for(const a of[0,1]){
    const rows=[
      {name:"E",head:[2,1,11,2,10+a],mode:0,far5:0},
      {name:"D",head:[4,3,2,6,2*a],mode:0,far5:0},
      {name:"C",head:[8,6,4,12,4*a],mode:0,far5:a},
      {name:"B",head:[16,12,9,4,1+9*a],mode:1,far5:null},
      {name:"A",head:[7,10,2,14,5],mode:0,far5:u},
      {name:"T",head:[15,0,6,8,11+u],mode:1,far5:null},
      {name:"Q",head:[6,6,6,14,10+u],mode:0,far5:0},
      {name:"W",head:[12,12,13,9,1+2*u],mode:1,far5:null},
      {name:"Z",head:[3,6,7,3,11+2*u],mode:0,far5:u},
      {name:"Y",head:[6,12,14,7,2+5*u],mode:0,far5:1-u},
      {name:"Doriginal",head:[13,5,9,15,5+9*u],mode:1,far5:null},
      {name:"X",head:[4,9,15,5,11],mode:null,far5:1}
    ].map(r=>({...r,low5:low(r.head)}));
    const visited=Array(rows.length).fill(0);
    function walk(i,value,trace){
      if(value<0||value>18)return;
      const row=rows[i];
      for(const far6 of[0,1]){
        const far5=Math.floor((value+far6)/10);
        if(row.far5!==null&&row.far5!==far5)continue;
        visited[i]++;
        const frame={row:row.name,sixth:value,low5:row.low5,far5,far6};
        const tr=trace.concat(frame);
        if(i===rows.length-1){results.push({u,a,trace:tr});continue;}
        const next=row.mode===0?(value+row.low5)%10+(value+far6)%10:(value+row.low5)%10+(row.head[4]+far5)%10;
        walk(i+1,next,tr);
      }
    }
    for(let sixth=0;sixth<=18;sixth++)walk(0,sixth,[]);
    counts["u"+u+"a"+a]={rows:rows.map(r=>({name:r.name,head:r.head,mode:r.mode,low5:r.low5,far5:r.far5})),visits:visited};
  }
  const summaries=[];
  for(const u of[0,1])for(const a of[0,1]){const rr=results.filter(r=>r.u===u&&r.a===a);summaries.push({u,a,profiles:rr.length,domains:Object.fromEntries(["E","T","W","Doriginal","X"].map(name=>[name,[...new Set(rr.map(r=>r.trace.find(f=>f.row===name).sixth))].sort((x,y)=>x-y)]))});}
  return{schema:"p196-fourth8-five-older-and-six-later-sixth-coupling-v1",status:"BOUNDED_LOCAL_FORWARD_EQUATIONS_ONLY",qualification:"No inverse search or orbit evaluation. Every row uses the exact sixth emission and reflected recurrence. Extra original X reflected5=1 is explicit; no unrestricted T-prefix exclusion follows.",frames:12,maps:11,counts,summaries,profiles:results};
}
