function checkSecondCentreLiteralPoints() {
  const groups = [
    {name:"nine_loop",output:[9],input:[9],states:[2,2]},
    {name:"fourteen_path.head",output:[5,15,9],input:[2,17,14],states:[0,1,3,2]},
    {name:"fourteen_path.tail",output:[15,5,5],input:[7,2,12],states:[2,0,1,3]},
    {name:"four_path.head",output:[5,15,9],input:[2,17,14],states:[0,1,3,2]},
    {name:"four_path.tail",output:[9,15,5,5],input:[4,7,12,12],states:[2,0,1,3,2]},
    {name:"third_path.head",output:[2,17,14],input:[1,8,17],states:[0,0,1,2]},
    {name:"third_path.tail",output:[9,9,7,2,12],input:[4,4,13,10,15],states:[2,0,1,3,3,3]}
  ];
  const low=p=>Math.floor(p/2), high=p=>p%2;
  const local=[];
  for(const group of groups) {
    if(group.output.length!==group.input.length || group.states.length!==group.input.length+1) throw Error("Malformed supplied path");
    for(let i=0;i<group.input.length;i++) {
      const s=group.output[i],x=group.input[i],p=group.states[i],q=group.states[i+1];
      const equations={
        source_bound:x<19,
        low_carry:Math.floor((x+low(p))/10)===low(q),
        high_carry:Math.floor((x+high(q))/10)===high(p),
        emission:(x+low(p))%10+(x+high(q))%10===s
      };
      local.push({group:group.name,index:i,s,p,q,x,low_p:low(p),high_p:high(p),low_q:low(q),high_q:high(q),equations,pass:Object.values(equations).every(Boolean)});
    }
  }
  const centres=[
    {name:"fourteen_path",v:5,p:3,z:14},
    {name:"four_path",v:5,p:2,z:4},
    {name:"third_path",v:7,p:3,z:16}
  ].map(row=>{
    const {v,p,z}=row;
    const equations={bound:z<19,even:z%2===0,exit_carry:Math.floor((z+low(p))/10)===high(p),central_digit:(z+low(p))%10===v};
    return {...row,low:low(p),high:high(p),equations,pass:Object.values(equations).every(Boolean)};
  });
  return {scope:"Only the 22 supplied Local occurrences and three supplied Center occurrences; no enumeration or Lean execution.",groups,local,centres,all_pass:local.every(r=>r.pass)&&centres.every(r=>r.pass)};
}

