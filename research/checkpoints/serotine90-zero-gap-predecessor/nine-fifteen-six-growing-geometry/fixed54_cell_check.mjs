/* Fixed physical-cell validation only; no state census or Lean execution. */
function verifySixGeometry(data) {
  const rows=data.rows.slice(0,6), widths=data.widths.slice(0,6), S=widths[0];
  const carries=rows.map(q=>{const c=[0];for(const x of q)c.push(Math.floor((x+c[c.length-1])/10));return c;});
  const mod=x=>x%10,div=x=>Math.floor(x/10),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function actual(i){return [rows[0][i-1],rows[1][i-1],rows[2][i-1],rows[4][i-1],carries[1][i-1],carries[2][i-1],...rows.flatMap((_,t)=>[carries[t][i],carries[t][widths[t]-i]])];}
  function model(z,x,sn,rn,qn,an,bn,pn,i) {
    const R=mod(x+z[6])+mod(z[0]+z[7]);
    const Q=mod(R+z[8])+mod(R+rn);
    const A=mod(Q+z[10])+mod(z[2]+z[11]);
    const B=mod(A+z[12])+mod(A+an);
    const P=mod(B+z[14])+mod(z[3]+z[15]);
    const out=mod(P+z[16])+mod(P+pn);
    const next=[x,R,Q,B,z[8],z[10],div(x+z[6]),sn,div(R+z[8]),rn,div(Q+z[10]),qn,div(A+z[12]),an,div(B+z[14]),bn,div(P+z[16]),pn];
    const valid=[x<=18,sn<=1,rn<=1,qn<=1,an<=1,bn<=1,pn<=1,z[7]===div(x+sn),z[9]===div(R+rn),z[11]===div(Q+qn),z[13]===div(A+an),z[15]===div(B+bn),z[17]===div(P+pn),out===data.rows[6][i]];
    return {columns:[x,R,Q,A,B,P],next,out,valid};
  }
  const cells=[];
  for(let i=1;i<S;i++){
    const z=actual(i), nh=rows.map((_,t)=>carries[t][widths[t]-(i+1)]),m=model(z,rows[0][i],...nh,i);
    if(!m.valid.every(Boolean)||!eq(m.columns,rows.map(q=>q[i]))||!eq(m.next,actual(i+1)))throw Error("cell "+i);
    cells.push({i,actual_state:z,columns:m.columns,next_highs:nh,valid14:true,next_state18:true});
  }
  const i=27,sourceCentre=[rows[0][i]%2===0,carries[0][i+1]===carries[0][S-i],carries[0][S-(i+1)]===carries[0][i]];
  const m=28,later=[];
  for(const t of [1,2])later.push(rows[t][m]===rows[t][m-1],carries[t][m]===carries[t][2*m-m],carries[t][2*m-(m+1)]===carries[t][m-1],carries[t][m]===div(rows[t][m-1]+carries[t][m-1]));
  for(const t of [3,4])later.push(rows[t][m]%2===0,carries[t][m+1]===carries[t][2*m+1-m],carries[t][2*m+1-(m+1)]===carries[t][m]);
  later.push(carries[5][m+1]===carries[5][2*m+2-(m+1)]);
  if(!sourceCentre.every(Boolean)||!later.every(Boolean))throw Error("centres");
  return {schema:"p196-six-row-geometry-fixed-control-check-v1",status:"DIRECT_FIXED_MODEL_PASS_NATIVE_PENDING",cells,cell_count:cells.length,valid_scalar_checks:14*cells.length,next_state_components:18*cells.length,source_centre:{index:i,checks:sourceCentre},later_centre:{index:m,checks:later},initial_state:actual(1),source_model_only:true,finite_census_reruns:0};
}
