function analyzeZeroDefectProbe(){
 const pow=(n)=>10n**BigInt(n);
 const val=(xs)=>xs.reduceRight((a,x)=>10n*a+BigInt(x),0n);
 const full=(r,c)=>[...r,...(c===null?[]:[c]),...r.slice().reverse()];
 const data=(left,B,r,c,k)=>{
  const mid=[...left,...Array.from({length:k+1},()=>B).flat(),...r];
  const q=[...mid,...(c===null?[]:[c]),...mid.slice().reverse()];
  const carries=[];let carry=0;for(const v of q){carries.push(carry);carry=Math.floor((v+carry)/10);}
  return{C:val(carries.slice().reverse()),overflow:carry,q};
 };
 const cases=[];const motifs=[[11],[4],[9],[6,12],[1,10],[2,10],[6,9,12],[18,0,18],[1,9,1],[6,12,6,12]];
 const centers=[null,0,2,4,6,8,10,12,14,16,18],rights=[[],[0],[1],[4],[6],[9],[10],[11],[12],[18],[6,12],[11,11]];
 for(const B of motifs)for(const r of rights)for(const c of centers){
  const M=full(r,c),T=pow(B.length),d=val(B)+(T-1n)*val(M)-pow(M.length)*val(B.slice().reverse());
  if(d!==0n)continue;
  const literal=JSON.stringify([...B,...M])===JSON.stringify([...M,...B.slice().reverse()]);
  for(const left of [[1],[2,10],[4,4,9,17,11],[9],[18]]){
   const cc=[0,1,2].map(k=>data(left,B,r,c,k));const probe=(T*T+1n)*cc[1].C-cc[2].C-T*T*cc[0].C;
   cases.push({left,motif:B,right:r,center:c,literal_commutation:literal,probe:String(probe),overflows:cc.map(x=>x.overflow)});
  }
 }
 return{schema:"P196_ZERO_DEFECT_TARGETED_PROBE_CHECK_V1",status:"COMPUTATIONAL_ONLY_NO_LEAN_OR_EDGE_QUALIFICATION",cases,case_count:cases.length,nonzero:cases.filter(x=>x.probe!=="0"),nonliteral:cases.filter(x=>!x.literal_commutation)};
}