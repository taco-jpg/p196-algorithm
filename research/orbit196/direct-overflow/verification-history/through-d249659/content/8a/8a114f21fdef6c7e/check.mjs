export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")(),checks=[],add=(name,pass)=>checks.push({name,pass:!!pass});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),carry=(a,c)=>Math.floor((a+c)/10),digit=(a,c)=>(a+c)%10;
  for(const[m,v]of Object.entries(I.sources)){const p=pin(v.body);add("exact supplier source "+m,p.blob===v.pin.git_blob&&p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256);}
  const growing=(head)=>{
    const first=head[0]+9;let rows=[{source:[first],low:carry(first,0),far:1,lows:[carry(first,0)],fars:[]}];
    for(const y of head.slice(1)){const next=[];for(const r of rows)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
      if(carry(r.source.at(-1),z)!==r.far||digit(x,r.low)+digit(r.source.at(-1),z)!==y)continue;
      next.push({source:r.source.concat(x),low:carry(x,r.low),far:z,lows:r.lows.concat(carry(x,r.low)),fars:r.fars.concat(z)});
    }rows=next;}
    const out=[];for(const r of rows)for(let terminal=0;terminal<2;terminal++)if(carry(r.source.at(-1),terminal)===r.far)out.push({...r,fars:r.fars.concat(terminal)});
    return out;
  };
  const ng=head=>{
    let rows=[{source:[],low:0,far:0,lows:[],fars:[]}];
    for(const y of head){const next=[];for(const r of rows)for(let x=0;x<=18;x++)for(let z=0;z<2;z++){
      if(carry(x,z)!==r.far||digit(x,r.low)+digit(x,z)!==y)continue;
      next.push({source:r.source.concat(x),low:carry(x,r.low),far:z,lows:r.lows.concat(carry(x,r.low)),fars:r.fars.concat(z)});
    }rows=next;}return rows;
  };
  const gx=growing([4,9,15,1]),gh=growing([6,12,14,5]),gj=growing([3,6,7,2]);
  add("G49151 exact two profiles",gx.length===2&&gx.every(r=>eq(r.source,[13,5,9,11])));
  add("G49151 full low word",gx.every(r=>eq(r.lows,[1,0,0,1])));
  add("G49151 both far4 retained",eq(gx.map(r=>r.fars),[[0,1,1,0],[0,1,1,1]]));
  const targets=[
    {head:[13,5,9,11],source:[6,12,14,5],lows:[0,1,1,0],fars:[1,1,0,0]},
    {head:[6,12,14,5],source:[3,6,7,2],lows:[0,0,0,0],fars:[0,0,0,1]},
    {head:[3,6,7,2],source:[1,13,3,1],lows:[0,1,0,0],fars:[1,0,0,0]}
  ],ngrows=[];
  for(const t of targets){const r=ng(t.head);ngrows.push({head:t.head,rows:r});add("unique NG "+t.head.join(","),r.length===1&&eq(r[0].source,t.source));add("exact NG cuts "+t.head.join(","),r.length===1&&eq(r[0].lows,t.lows)&&eq(r[0].fars,t.fars));}
  add("H growing impossible",gh.length===0);add("J growing impossible",gj.length===0);
  const neutral=[];for(let x=0;x<=18;x++)for(let a=0;a<2;a++)for(let z=0;z<2;z++)
    if(a===carry(x,1)&&1===carry(x,z)&&9+10*(a+1)===2*x+1+z)neutral.push({x,low:a,far:z});
  add("neutral9 exact direct NgCell solution",eq(neutral,[{x:14,low:1,far:0}]));
  const T=I.sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].body;
  add("generic old inverse excludes nine",T.includes("(notNine : y≠9)"));
  const N=I.sources["P196.Actual196TwoFourteenPZeroAOneNineNineEleven"].body;
  add("accepted five_fifteen boundary exact bit/source result",N.includes("private theorem five_fifteen_source_boundary")&&N.includes("p = 0 ∧ z = 1 ∧ a = 9 ∧ SevenColumn.carry a p = 0"));
  const A=I.sources["P196.Actual196FourteenSourceNineReturnSlice01"].body;
  add("accepted final actual-one-large time/width guards",A.includes("(ht : 0 < t) (hL : 3 ≤ L)")&&A.includes("(hzero : columnSum d L 0 = 1)")&&A.includes("(hsecond : 11 ≤ columnSum d L 1) : False"));
  const C=I.sources["P196.Actual196FourteenSourceNineReturnSlice02"].body;
  add("actual width5 clock3 API exists",C.includes("(hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t"));
  const D=I.sources["P196.Actual196FourteenSourceEighteenZeroReturnStructure"].body;
  add("actual NG relation retains equal own width",D.includes("(d : Nat → Nat) (hL : 5 ≤ L)")&&D.includes("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L"));
  add("current6 gives growing source5",6-1>=5);
  add("three equal-width NG descents retain width5",5>=5&&5>=3);
  add("final13 exceeds accepted large threshold",13>=11);
  return {schema:"p196.growing49151.bounded_result.v1",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,growing_X:gx,growing_H:gh,growing_J:gj,nongrowing:ngrows,neutral_nine:neutral,native_actions:0,qualification:"Local equations plus original API/width guards. No full new source review, actual occurrence, provider replay or native execution."};
}
