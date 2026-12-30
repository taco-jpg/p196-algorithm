function checkEighthScalars() {
 const mod=(a,b)=>(a+b)%10,car=(a,b)=>Math.floor((a+b)/10);
 const seventh=[],pCases=[],bCases=[],failures=[];
 for(let zk=0;zk<2;zk++)for(let zj=0;zj<2;zj++)for(let zi=0;zi<2;zi++)
 for(let zq=0;zq<2;zq++)for(let zw=0;zw<2;zw++)for(let zv=0;zv<2;zv++)for(let zu=0;zu<2;zu++){
  const I=1+2*zk+zj,Q=2*I+zi,nq=car(Q,zq),W=mod(Q,1)+3+nq,nw=car(W,zw),V=mod(W,0)+8+nw,U=mod(V,1)+mod(V,zv);
  if(car(V,zv)!==1||car(U,zu)!==1)continue;
  const row={I,Q,W,V,U,zk,zj,zi,nq,nw,zq,zw,zv,zu};seventh.push(row);if(zk!==0)failures.push({theorem:"seventh_first_reverse_zero",row});
 }
 for(let P=0;P<=9;P++)for(let sigma=0;sigma<2;sigma++)for(let kappa=0;kappa<=9;kappa++){
  const K=mod(P,1)+mod(18,sigma);if(car(K,kappa)!==0)continue;
  const row={P,K,sigma,kappa};pCases.push(row);
  if(!((P===0&&sigma===0&&K===9)||(P===9&&K===8+sigma)))failures.push({theorem:"p_eighth_cases",row});
 }
 for(let w=0;w<2;w++)for(let B=0;B<19;B++)for(let beta=0;beta<2;beta++)for(let gamma=0;gamma<2;gamma++)for(let alpha=0;alpha<2;alpha++){
  const A=mod(B,w)+mod(9+9*w,beta),P=mod(A,0);
  if(car(9+9*w,beta)!==w||car(B,gamma)!==beta||A>=19||car(A,alpha)!==1||!(P===0||P===9))continue;
  const row={w,B,beta,gamma,A,alpha,P};bCases.push(row);
  if(!(beta<=w&&car(B,w)===beta&&((A===10&&P===0&&B===1+9*beta)||(A===9&&P===9&&B===9*beta))))failures.push({theorem:"b_eighth_cases",row});
 }
 return {schema:"p196.source-nine-eighth.scalar-author-check.v1",scope:"Fresh bounded scalar guards only. Not prefix inversion, kernel verification or actual196 membership.",qualification:"The displayed equations uniquely determine I/Q/W/V/U/nq/nw. In p_eighth_cases its zero quotient forces kappa<=9. In b_eighth_cases A/P are determined. All source guards are checked before each conclusion.",seventh,pCases,bCases,counts:{seventh_inputs:128,seventh_guarded:seventh.length,p_inputs:200,p_guarded:pCases.length,b_inputs:304,b_guarded:bCases.length,failures:failures.length},failures};
}
