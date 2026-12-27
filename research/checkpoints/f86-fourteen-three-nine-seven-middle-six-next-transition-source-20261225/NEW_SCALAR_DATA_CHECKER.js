function verifyNextTransitionScalars() {
  const checks=[], models={}, counters={};
  const check=(name,ok,detail)=>checks.push({name,pass:ok===true,detail});
  const uniq=xs=>[...new Set(xs.map(x=>JSON.stringify(x)))].map(x=>JSON.parse(x)).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)));
  const eq=(a,b)=>JSON.stringify(uniq(a))===JSON.stringify(uniq(b));
  let n=0, admitted=0, bad=0;
  for(let B=0;B<=18;B++)for(let C=0;C<=18;C++)for(let beta=0;beta<=1;beta++)for(let gamma=0;gamma<=1;gamma++){
    n++;
    if(Math.floor((B+beta)/10)!==0||Math.floor((C+gamma)/10)!==0||C!==B%10+(B+beta)%10||(C+1)%10+(C+gamma)%10>9)continue;
    admitted++;if(!(B<=2||B===4))bad++;
  }
  counters.small_pair={tested:n,premise_satisfying:admitted};
  check("future-small-pair",bad===0,counters.small_pair);
  for(const previous of [1,10]){
    const rows=[];n=0;
    for(let q=0;q<=18;q++)for(let k=0;k<=1;k++){
      n++;const back=Math.floor((q+k)/10);
      const B=previous===1?q%10+1+back:(q+1)%10+back;
      if(B<=2||B===4)rows.push([q]);
    }
    const expected=previous===1?[[0],[1],[3],[10],[12]]:[[0],[1],[3],[9],[10],[12]];
    models["future_after_"+previous]=uniq(rows);
    check("future-digit-after-"+previous,eq(rows,expected),{tested:n,rows:uniq(rows)});
  }
  const expectedOne=[[10,0,1,3,0,0,0],[10,1,4,10,1,1,1],[11,2,5,12,0,0,1]];
  const expectedTen=[[9,9,9,0,1,0,1],[12,4,9,0,0,0,1],[12,4,10,1,0,1,0],[12,5,11,3,1,0,0],[13,6,14,9,0,1,0],[13,6,14,10,0,1,1],[13,7,15,12,1,0,1],[14,9,9,0,1,0,1]];
  for(const previous of [1,10]){
    const allowed=previous===1?[0,1,3,10,12]:[0,1,3,9,10,12],rows=[];n=0;
    for(let u=0;u<=18;u++)for(let a=0;a<=1;a++)for(let b=0;b<=1;b++)for(let c=0;c<=1;c++){
      n++;const t=u%10+(u+a)%10,r=(t+1)%10+(t+b)%10,q=(r+1)%10+(r+c)%10;
      if(Math.floor((u+a)/10)!==1||Math.floor((t+b)/10)!==0||Math.floor((r+c)/10)!==(previous===1?0:1)||!allowed.includes(q))continue;
      rows.push([u,t,r,q,a,b,c]);
    }
    models["actual_after_"+previous]=uniq(rows);
    check("actual-successor-after-"+previous,eq(rows,previous===1?expectedOne:expectedTen),{tested:n,rows:uniq(rows)});
  }
  for(const u22 of [7,8]){
    const p22s=[],a22s=[];
    for(let p=9;p<=18;p++)for(let beta=0;beta<=1;beta++)if(p%10+Math.floor((p+beta)/10)===u22)p22s.push([p]);
    for(let a=0;a<=18;a++)for(let beta=0;beta<=1;beta++)if(Math.floor((a+beta)/10)===0&&(a+1)%10+9===u22+9)a22s.push([a]);
    check("same-P22-for-U22-"+u22,eq(p22s,[[u22+9]]),uniq(p22s));
    check("same-A22-for-U22-"+u22,eq(a22s,[[u22-1]]),uniq(a22s));
    check("ancestor-low23-is-zero-"+u22,Math.floor(u22/10)===0,{A22:u22-1,lowA22:1});
  }
  const twelve=[];
  for(let p=6;p<=18;p++)for(let beta=0;beta<=1;beta++){
    const back=Math.floor((p+beta)/10),u=(p+1)%10+6+back;
    if(u===10)twelve.push([p]);
  }
  check("U23-ten-forces-P23-twelve",eq(twelve,[[12]]),uniq(twelve));
  const next=[];
  for(let p=0;p<=18;p++)for(let beta=0;beta<=1;beta++)next.push((p+1)%10+2+beta);
  check("P23-twelve-gives-next-two-through-twelve",Math.min(...next)===2&&Math.max(...next)===12,{min:Math.min(...next),max:Math.max(...next),tested:next.length});
  for(const u22 of [7,8]){
    const acceptedU=u22===7?[11]:[9,12,13,14],pairs=[];
    for(let p=u22-1;p<=18;p++)for(let beta=0;beta<=1;beta++){
      const back=Math.floor((p+beta)/10),u=(p+1)%10+(u22+9+back)%10;
      if(acceptedU.includes(u))pairs.push([u,p]);
    }
    const expected=u22===7?[[11,13]]:[[9,10],[12,13],[13,14],[14,15]];
    models["same_P23_"+u22]=uniq(pairs);
    check("same-P23-current-row-"+u22,eq(pairs,expected),uniq(pairs));
    check("matched-base-range-"+u22,pairs.every(([,p])=>1<=p-(u22-1)&&p-(u22-1)<=8),uniq(pairs));
  }
  const failed=checks.filter(x=>!x.pass).length;
  return {schema:1,status:failed?"FAIL_NEW_SCALAR_DATA":"PASS_NEW_SCALAR_DATA",checks,check_count:checks.length,failed,counters,models,
    qualification:"Finite scalar sanity checks of new equations only; no Lean acceptance, no global-history realization or branch closure.",execution:{Lean:0,native:0,originals:0,old_suites:0}};
}
