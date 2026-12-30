function run(){
  const modes=[0,1,1,0,0,0,0];
  const labels=["X","W","V","U","R3","R2","R1","D"];
  const heads=[[4,9,15,5,11,15,2], [9,9,10,12,3], [10,9,0,4,6], [1,0,10,4,10], [2,1,0,10], [4,2,1,0], [8,4,2,0], [16,8,4,0]];
  function step(q,z,g){
    const far=Array(9);far[8]=z;for(let i=7;i>=0;i--)far[i]=Math.floor((q[i]+far[i+1])/10);
    if(far[0]!==g)return null;
    const lo=[0];for(let i=0;i<8;i++)lo.push(Math.floor((q[i]+lo[i])/10));
    const out=q.map((x,i)=>g?(i===0?x%10+1:(x+lo[i])%10+(q[i-1]+far[i])%10):(x+lo[i])%10+(x+far[i+1])%10);
    if(out.some(x=>x>18))throw Error("bound");
    return {q,far,lo,out,z,mode:g};
  }
  const all=[];
  for(const e of [2,11,12]){
    let states=[{rows:[],current:[...heads[0],e],e}];
    for(let i=0;i<7;i++){
      const next=[];
      for(const st of states)for(const z of [0,1]){
        const r=step(st.current,z,modes[i]);if(!r)continue;
        if(!heads[i+1].every((x,j)=>r.out[j]===x))continue;
        next.push({rows:[...st.rows,{label:labels[i],...r}],current:r.out,e});
      }states=next;
    }
    all.push(...states);
  }
  const S13=p=>p.current[4]!==13||[5,14].includes(p.current[5]);
  const S14=p=>p.current[4]!==13||p.current[5]!==14||[4,13,18].includes(p.current[6]);
  const S8=p=>{
    const d=p.current;if(d[4]!==13||d[5]!==14)return true;
    if(d[6]===4)return[5,9,14].includes(d[7]);
    if(d[6]===13)return[5,14].includes(d[7]);
    if(d[6]===18)return(5<=d[7]&&d[7]<=8)||(14<=d[7]&&d[7]<=18);
    return true;
  };
  const summary=[2,11,12].map(e=>{const ps=all.filter(x=>x.e===e);const uniq=(a)=>[...new Set(a.map(JSON.stringify))].map(JSON.parse);return {e,profiles:ps.length,u:uniq(ps.map(p=>[p.rows[3].q[5],p.rows[3].q[6],p.rows[3].q[7],p.rows[3].far[7]])),d:uniq(ps.map(p=>p.current.slice(4))),after_selected13:ps.filter(S13).length,after_selected14:ps.filter(p=>S13(p)&&S14(p)).length,after_eighth:ps.filter(p=>S13(p)&&S14(p)&&S8(p)).length};});
  return {schema:"x15_2_eighth_2_11_12_direct_seven_map_diagnostic_v1",scope:"Original local coefficient equations only; no graph inverse or actual occurrence inference.",profiles:all,summary,remaining:all.filter(p=>S13(p)&&S14(p)&&S8(p)),native_actions:0};
}
return run;