function probeRegularScale(D,H,r=100,limit=4096) {
  const initialDigits=[7,2,9,6,6,5,2].concat(Array(r-7).fill(0),[5,8,5,5,5,4,5,8,5],Array(r-7).fill(0),[3,6,6,6,8,1,8,1]);
  const paired=ds=>ds.map((d,i)=>d+ds[ds.length-1-i]);
  const outer=a=>[4,6,7,8,10,11,12,14].includes(a)?1:[9,13,15,16,17].includes(a)?2:a===18?3:0;
  const hval=(a,p,f,t)=>H.value_multiplier*H.rows[H.matrices[H.slices[H.outer_ids[a-1]][p]][f]][t];
  const rank=(a,p,f,t,b,v)=>{
    const G=D.global_dictionary;
    const code=G.rows[G.matrices[G.slices[G.outer_ids[a-1]][p]][f]][t];
    const index=Math.floor(code/128),base=code%128;
    const local=index===0?0:D.local_rows[D.local_matrices[D.member_matrix_ids[index-1]][b]][v];
    return base+local;
  };
  const parts=(q,p)=>{
    if(p[0]>=p[1])return {H:0,R:0,U:0,fronts:[]};
    const fronts=[[q[p[0]-1],q[p[0]-2],q[p[0]-3],q[p[0]-4]],[q[p[1]],q[p[1]+1],q[p[1]+2],q[p[1]+3]]];
    if(fronts.flat().some(x=>!Number.isInteger(x)||x<0||x>18))throw Error("invalid frontier");
    return {H:fronts.reduce((s,w)=>s+hval(q[0],w[0],w[1],w[2]),0),
      R:fronts.reduce((s,w)=>s+rank(q[0],w[0],w[1],w[2],q[1],w[3]),0),
      U:2*outer(q[0]),fronts};
  };
  let q=paired(initialDigits),gap=[8,r],h=0,ordinaryDigits=initialDigits.slice(),strongestNecessity=null;
  const initialColumns=q.slice(), trace=[], failures=[], witnesses=[];
  for(;h<limit&&gap[0]<gap[1];h++){
    if(q.slice(gap[0],gap[1]).some(x=>x!==0))throw Error("tracked band lost");
    const L=q.length,c=[0],digits=[];
    for(let i=0;i<L;i++){digits.push((q[i]+c[i])%10);c.push(Math.floor((q[i]+c[i])/10));}
    const g=c[L];if(g)digits.push(g);
    const next=paired(digits),pnext=g?[gap[0]+1,gap[1]]:[gap[0]+c[gap[0]],gap[1]-c[L-gap[1]]];
    const old=parts(q,gap),after=parts(next,pnext);
    const loss=(gap[1]-gap[0])-Math.max(0,pnext[1]-pnext[0]);
    const A=6*loss+after.H-old.H-14*g;
    const B=after.R-old.R+after.U-old.U+4*g;
    const margin60=60*A+B,margin61=61*A+B;
    const row={h,width:L,gap:gap.slice(),nextWidth:next.length,nextGap:pnext.slice(),outer:q.slice(0,3),nextOuter:next.slice(0,3),old,after,A,B,margin60,margin61};
    trace.push(row);
    if(A<0&&B>0){
      const requiredK=Math.ceil(B/(-A));
      if(!strongestNecessity||requiredK>strongestNecessity.requiredK){
        strongestNecessity={...row,requiredK,sourceDigits:ordinaryDigits.slice(),targetDigits:digits.slice(),sourceColumns:q.slice(),targetColumns:next.slice(),carries:c};
      }
    }
    if(margin61>0)throw Error("contradiction with accepted scale61 at h="+h);
    if(margin60>0){failures.push(h);witnesses.push({...row,sourceColumns:q.slice(),targetColumns:next.slice(),carries:c});}
    q=next;gap=pnext;ordinaryDigits=digits;
  }
  return {scope:"Exact forward calculation for one literal phase16 row; no Lean acceptance",r,limit,steps:h,consumed:gap[0]>=gap[1],finalWidth:q.length,finalGap:gap,initialDigits,initialColumns,failures,witnesses,strongestNecessity,trace};
}

if (typeof module !== "undefined") module.exports={probeRegularScale};
if (typeof require === "function" && require.main === module) {
  const fs=require("node:fs"),path=require("node:path");
  const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
  process.stdout.write(JSON.stringify(probeRegularScale(
    read("coupled_rank_dictionary.json"),
    read("front_three_exact_potential_dictionary.json"),1000,4096),null,2)+"\n");
}
