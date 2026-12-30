function checkConditionalNinth(){
  const div=x=>Math.floor(x/10),mod=x=>x%10;
  const rows=[];
  function step(v,low5,far9){
    const [f,s,t,q,n]=v;
    const far={nine:far9,eight:div(n+far9)};
    far.seven=div(q+far.eight);far.six=div(t+far.seven);
    far.five=div(s+far.six);
    let low=low5;const ordinary=[low],out=[];
    const high=[far.five,far.six,far.seven,far.eight,far.nine];
    for(let j=0;j<5;j++){out.push(mod(v[j]+low)+mod(v[j]+high[j]));low=div(v[j]+low);ordinary.push(low);}
    return{input:v,output:out,low5,ordinary,far,bits:["six","seven","eight","nine"].every(k=>far[k]<=1)};
  }
  function build(q,n,u9,c9,f9,h9){
    const U=step([10,11,12,q,n],0,u9);
    const R3=step(U.output,1,c9),R2=step(R3.output,0,f9),R1=step(R2.output,0,h9);
    const D=R1.output,[df,ds,dt,dq,dn]=D;
    const valid=[U,R3,R2,R1].every(r=>r.bits);
    const conclusion=df===13&&ds!==5&&(ds!==14||
       (((4<=dt&&dt<=7)||(9<=dt&&dt<=12))&&
        (dt!==4||(14<=dq&&dq<=17&&(dq!==14||dn===9)))));
    return{q,n,terminal_bits:[u9,c9,f9,h9],U,R3,R2,R1,D,valid,conclusion};
  }
  let attempted=0;
  for(const q of[9,10])for(let n=1;n<=19;n++)
    for(const u9 of[0,1])for(const c9 of[0,1])
      for(const f9 of[0,1])for(const h9 of[0,1]){
        attempted++;const r=build(q,n,u9,c9,f9,h9);if(r.valid)rows.push(r);
      }
  const counter=build(9,0,0,0,0,0);
  const checks=[
    {name:"full derived-domain608 assignments visited",pass:attempted===608},
    {name:"at least one valid scalar history",pass:rows.length>0},
    {name:"all valid histories satisfy complete conditional result",pass:rows.every(r=>r.conclusion)},
    {name:"uf7 one branch matches middle range",pass:rows.filter(r=>r.U.far.seven===1&&r.D[1]===14).every(r=>9<=r.D[2]&&r.D[2]<=12)},
    {name:"uf7 zero c1 branch has seventh5..7",pass:rows.filter(r=>r.U.far.seven===0&&r.R3.far.seven===1).every(r=>5<=r.D[2]&&r.D[2]<=7)},
    {name:"uf7 zero c0 branch seventh4 exact eighth formula",pass:rows.filter(r=>r.U.far.seven===0&&r.R3.far.seven===0).every(r=>r.D[2]===4&&r.D[3]===14+2*r.R2.far.eight+r.R1.far.eight)},
    {name:"eighth14 ninth chain is exact",pass:rows.filter(r=>r.U.far.seven===0&&r.R3.far.seven===0&&r.D[3]===14).every(r=>r.R2.input[4]===9&&r.R1.input[4]===9&&r.D[4]===9)},
    {name:"n0 witness retains all original carry/emission geometry",pass:counter.valid&&counter.n===0},
    {name:"n0 witness breaks only proposed positive-ninth guard and conclusion",pass:counter.D.join(",")==="13,14,4,14,11"&&!counter.conclusion}
  ];
  return{schema:"p196.conditional-ninth.new-forward-scalar-check.v1",
   qualification:"New local four-flat forward arithmetic only. q is9/10; uf8<=1 and its exact ninth reverse relation derive n<=19. Four terminal ninth carries range overbits. This does not replay an old graph, establish physical lift, compile Lean or assert orbit occurrence.",
   attempted,valid:rows.length,invalid_carry_assignments:attempted-rows.length,
   checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
   rows,counterexample_to_dropping_nPositive:counter};
}
return checkConditionalNinth;