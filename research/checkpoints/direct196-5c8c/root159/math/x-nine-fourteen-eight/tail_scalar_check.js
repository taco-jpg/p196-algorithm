return function enumerateTail() {
  const names=["uf7","uf8","af6","af7","af8","bf6","cf6","df6"];
  const rows=[],rejected={uReverse:0,aReverse7:0,aReverse6:0};
  let total=0,selected=0,complete=0;
  for(const u7 of [8,9]) for(let mask=0;mask<256;mask++){
    total++;
    const b=Object.fromEntries(names.map((n,i)=>[n,(mask>>i)&1]));
    const {uf7,uf8,af6,af7,af8,bf6,cf6,df6}=b;
    const a6=5+(4+uf7)%10,a7=u7%10+(u7+uf8)%10;
    if(uf7!==Math.floor((u7+uf8)/10)){rejected.uReverse++;continue;}
    if(af7!==Math.floor((a7+af8)/10)){rejected.aReverse7++;continue;}
    if(af6!==Math.floor((a6+af7)/10)){rejected.aReverse6++;continue;}
    const b4=1+Math.floor((9+af6)/10)%10,b5=9+(9+af6)%10;
    const c4=b4%10+(b4+Math.floor((b5+bf6)/10))%10;
    const c5=(b5+Math.floor(b4/10))%10+(b5+bf6)%10;
    const d4=c4%10+(c4+Math.floor((c5+cf6)/10))%10;
    const d5=(c5+Math.floor(c4/10))%10+(c5+cf6)%10;
    const domain=(4<=d4&&d4<=9)||(13<=d4&&d4<=18);
    const far5=Math.floor((d5+df6)/10),neutral=d4!==9||far5===0;
    selected+=Number(domain);complete+=Number(domain&&neutral);
    rows.push({u7,...b,a6,a7,b4,b5,c4,c5,d4,d5,domain,far5,neutral});
  }
  const checks=[
    {id:"all-derived-bit-domain",ok:total===512&&rows.length+Object.values(rejected).reduce((a,b)=>a+b,0)===total},
    {id:"reverse-r3-port",ok:rows.every(r=>r.af6===1&&r.b4===2&&r.b5===9)},
    {id:"b-zero-range",ok:rows.filter(r=>r.bf6===0).every(r=>r.c4===4&&r.c5===18&&r.d4===9&&r.d5>=16&&r.d5<=17&&r.far5===1)},
    {id:"b-one-range",ok:rows.filter(r=>r.bf6===1).every(r=>r.c4===5&&r.c5===9&&r.d4>=10&&r.d4<=11&&!r.domain)},
    {id:"domain-alone-survives",ok:selected>0},
    {id:"domain-and-neutral-empty",ok:complete===0}
  ];
  return {schema:1,total,rejected,consistent_reverse_profiles:rows.length,selected,complete,checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,rows,
    qualification:"New scalar lemma's finite free-bit sanity check, not a Lean proof, common symmetric-row lift, or actual196 occurrence. No old certificate or inverse layer is evaluated."};
};
