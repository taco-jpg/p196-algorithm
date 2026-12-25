function verifyResidualNg367(base) {
  function ngStep(front,y){
    const out=[];
    for(const s of front)for(let x=0;x<=18;x++)for(let z=0;z<=1;z++){
      const u=Math.floor((x+s.low)/10);
      if(s.high!==Math.floor((x+z)/10)||y!==(x+s.low)%10+(x+z)%10)continue;
      out.push({coeff:[...s.coeff,x],cuts:[...s.cuts,u],reflected:[...s.reflected,z],low:u,high:z});
    }
    return out;
  }
  const residualCases=base.gFourth4.map(h=>{
    let r=[{coeff:[],cuts:[0],reflected:[0],low:0,high:0}];
    for(const y of h.coeff)r=ngStep(r,y);
    return {h,r};
  });
  function step(row){
    const c=[0],d=[];
    for(const x of row){const z=x+c[c.length-1];d.push(z%10);c.push(Math.floor(z/10));}
    if(c[c.length-1])d.push(c[c.length-1]);
    return {row,carries:c,digits:d,width:d.length,output:d.map((x,i)=>x+d[d.length-1-i])};
  }
  const chain=[step([6,1,16,9,18,10,18,9,16,1,6])];
  for(let i=0;i<3;i++)chain.push(step(chain[chain.length-1].output));
  const values=chain.map(s=>s.row.reduce((n,c,i)=>n+BigInt(c)*10n**BigInt(i),0n).toString());
  const residues=values.map(s=>Number(BigInt(s)%11n));
  if(chain.map(s=>s.carries[s.row.length]).join(",")!=="0,1,0,0")throw Error("clocks");
  if(chain.map(s=>s.row.length).join(",")!=="11,11,12,12")throw Error("widths");
  if(chain[3].output.slice(0,4).join(",")!=="13,5,9,9")throw Error("target head");
  if(residues.join(",")!=="6,1,0,0")throw Error("div11 residues");
  return {residualCases,chain,values,residues};
}
