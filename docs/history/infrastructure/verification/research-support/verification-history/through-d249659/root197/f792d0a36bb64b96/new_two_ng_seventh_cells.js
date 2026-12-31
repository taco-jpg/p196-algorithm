function newTwoNongrowingSeventhCells(){
  const rows=[];
  for(let sourceSeventh=9;sourceSeventh<=14;sourceSeventh++){
    const r=sourceSeventh%10;
    for(let rFar7=0;rFar7<2;rFar7++){
      const rLow7=Math.floor((r+1)/10),rFar6=Math.floor((r+rFar7)/10);
      if(rFar6!==0)continue;
      const p=(r+1)%10+(r+rFar7)%10;
      for(let pFar7=0;pFar7<2;pFar7++){
        const pLow7=Math.floor(p/10),pFar6=Math.floor((p+pFar7)/10);
        if(pFar6!==0)continue;
        const currentSeventh=p%10+(p+pFar7)%10;
        rows.push({sourceSeventh,r,rFar7,rLow7,p,pFar7,pLow7,currentSeventh});
      }
    }
  }
  const checks=[
    {name:"18 physical two-map scalar cells",pass:rows.length===18},
    {name:"R seventh<=4 or9",pass:rows.every(x=>x.r<=4||x.r===9)},
    {name:"P seventh1..9",pass:rows.every(x=>1<=x.p&&x.p<=9)},
    {name:"current seventh2..18",pass:rows.every(x=>2<=x.currentSeventh&&x.currentSeventh<=18)},
    {name:"current9 forces same source11/R1/P4/both terminal1",pass:rows.filter(x=>x.currentSeventh===9).length===1&&rows.filter(x=>x.currentSeventh===9).every(x=>x.sourceSeventh===11&&x.r===1&&x.p===4&&x.rFar7===1&&x.pFar7===1)},
    {name:"neutral source9 remains current18",pass:rows.filter(x=>x.sourceSeventh===9).length===1&&rows.filter(x=>x.sourceSeventh===9).every(x=>x.currentSeventh===18)},
    {name:"source14 remains current18",pass:rows.filter(x=>x.sourceSeventh===14).length===1&&rows.filter(x=>x.sourceSeventh===14).every(x=>x.currentSeventh===18)}
  ];
  return {schema:"p196-new-two-ng-seventh-observation-v1",status:"NEW_SCALAR_CHECK_ONLY_NOT_LEAN_OR_ORBIT_EXISTENCE",assumptions:{selected_arm:"RootExact9 c0 / baseline a0",source_seventh:"9<=x<=14 from SAME S result",r_seventh:"r=x%10",r_low6:1,r_far6:0,p_low6:0,p_far6:0,maps:"S G->R, R NG->P, P NG->original current",terminal_bits:"both actual far7 in{0,1}"},checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,rows,table:[9,10,11,12,13,14].map(x=>({source_seventh:x,current_sevenths:[...new Set(rows.filter(r=>r.sourceSeventh===x).map(r=>r.currentSeventh))]})),old_cell_or_inverse_reexecution:0,native_actions:0};
}
