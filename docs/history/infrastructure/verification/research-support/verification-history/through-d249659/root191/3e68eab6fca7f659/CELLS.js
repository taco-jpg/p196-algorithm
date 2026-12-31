return function () {
  function cell(lo,hi,v) {
    const rows=[];
    for(let x=0;x<=18;x++)for(let far=0;far<2;far++) {
      const low=Math.floor((x+lo)/10);
      if(Math.floor((x+far)/10)===hi &&
         (x+lo)%10+(x+far)%10===v) rows.push([x,low,far]);
    }
    return rows;
  }
  const fixtures=[
    {name:"head5",lo:0,hi:0,v:5,want:[[2,0,1]]},
    {name:"neutral_second9",lo:0,hi:1,v:9,want:[[9,0,1],[14,1,1]]},
    {name:"third10_a0",lo:0,hi:1,v:10,want:[[15,1,0]]},
    {name:"third10_a1",lo:1,hi:1,v:10,want:[[14,1,1]]},
    {name:"fourth15_a0",lo:1,hi:0,v:15,want:[[7,0,0]]},
    {name:"fourth15_a1",lo:1,hi:1,v:15,want:[[17,1,0]]},
    {name:"fifth_or_sixth9_low0",lo:0,hi:0,v:9,want:[[4,0,1]]},
    {name:"fifth_or_sixth9_low1",lo:1,hi:0,v:9,want:[[4,0,0],[9,1,0]]}
  ].map(f=>{const actual=cell(f.lo,f.hi,f.v);return {...f,actual,pass:JSON.stringify(actual)===JSON.stringify(f.want)};});
  const chains=[];
  for(const second of cell(0,1,9)) {
    const a=second[1];
    for(const third of cell(a,second[2],10))
    for(const fourth of cell(third[1],third[2],15))
    for(const fifth of cell(fourth[1],fourth[2],9))
      chains.push({a,b:fifth[1],prefix:[2,second[0],third[0],fourth[0],fifth[0]],
        low:[0,second[1],third[1],fourth[1],fifth[1]],
        far:[1,second[2],third[2],fourth[2],fifth[2]]});
  }
  const expected=[
    {a:0,b:0,prefix:[2,9,15,7,4],low:[0,0,1,0,0],far:[1,1,0,0,1]},
    {a:1,b:0,prefix:[2,14,14,17,4],low:[0,1,1,1,0],far:[1,1,1,0,0]},
    {a:1,b:1,prefix:[2,14,14,17,9],low:[0,1,1,1,1],far:[1,1,1,0,0]}
  ];
  const chainPass=JSON.stringify(chains)===JSON.stringify(expected);
  return {schema:"p196-5910159-ng-new-cell-diagnostic-v1",status:fixtures.every(x=>x.pass)&&chainPass?"PASS_FINITE_LOCAL_CONSISTENCY":"FINDING",fixtures,chains,expected,chainPass,passed:fixtures.filter(x=>x.pass).length+Number(chainPass),failed:fixtures.filter(x=>!x.pass).length+Number(!chainPass),qualification:"Local scalar cells only; not a proof of actual orbit occurrence or new Lean acceptance. Complete accompanying Lean sources retain canonical history and invoke the existing actual exclusions.",native_actions:0};
};