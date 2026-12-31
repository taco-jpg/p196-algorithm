function review(I,pin) {
  const checks=[];
  function ck(id,ok,evidence){checks.push({id,pass:!!ok,evidence});}
  function norm(s){return s.replace(/\s+/g,"");}
  const expectedPins={
    core:"eb92cfafbfb2e99552d787626aea5707f809ad0d",
    ten:"2ef975fe4901cfb07027919377b52c6011d4bfca",
    foundation:"8a865176625283648a8a20dd2411ed77670eb0a2",
    terminal:"46e4b8b79620644f5e981787599049f26875683c",
    late8:"355143fb187ed2f2dea878b3986fbcef904c6548"
  };
  for(const [name,expected] of Object.entries(expectedPins)){
    const row=I.sources[name],actual=pin(row.body);
    ck("source."+name,actual.blob===expected && JSON.stringify(actual)===JSON.stringify(row.pin),actual);
  }
  const core=I.sources.core.body;
  const start=core.indexOf("def FourFourteenFourteenElevenEarlierAt");
  const end=core.indexOf("/-- The010/011",start);
  ck("predicate.delimited",start>=0 && end>start,{start,end});
  const def=core.slice(start,end),fields=def.slice(def.indexOf(": Prop :=")+9).split("∧").map(x=>x.trim());
  ck("predicate.49_fields",fields.length===49,fields.length);
  const needed={
    2:"h<2",3:"a<2",4:"b<2",5:"c<2",6:"r<2",7:"k<2",
    9:"10≤L",10:"9≤R",11:"Canonical (orbit 196 (t-1)) y K",12:"K=L",
    16:"wordPrefix (columnSum y K) 5=[2,7,7,5,10+2*h]",
    21:"carry (columnSum y K) 5=1",
    26:"carry (columnSum y K) (K-5)=1",
    28:"Canonical (orbit 196 (t-2)) z R",29:"R+1=K",
    31:"(∀ i, i<K → nextColumns (columnSum z R) R i=columnSum y K i)",
    32:"carry (columnSum z R) R=1",
    33:"wordPrefix (columnSum z R) 5=[11,5+9*a,2+9*b,3+9*c,7+2*h+9*r]",
    38:"carry (columnSum z R) 5=r",
    43:"carry (columnSum z R) (R-5)=k",
    44:"SevenColumn.carry (7+2*h+9*r) k=r",
    45:"c+h≤1+r",46:"k+h≤1+r",48:"(R=9 → r=1)"
  };
  for(const [i,want] of Object.entries(needed))ck("field."+i,norm(fields[+i])===norm(want),fields[+i]);
  ck("field_trace.literal",I.field_trace.length===49 && I.field_trace.every((x,i)=>x.index===i&&x.body===fields[i]),"all49 retained, no body reconstruction");
  ck("no_unconditional_a0",!fields.some(x=>norm(x)==="a=0"),"a remains a bit");
  const ten=I.sources.ten.body;
  ck("ten.growing_emission.signature",ten.includes("(hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) :"),"BTen private growing_emission");
  ck("ten.growing_emission.equation",norm(ten).includes(norm("nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10")), "i=5 uses q5/low5 and q4/far5");
  ck("ten.private_alias.defining_module",core.includes("let supplier := \u0060P196.Direct196Overflow.BTenEighteenZeroNineReturn") && core.includes("let space := \u0060Direct196Overflow.BTenEighteenZeroNineReturn"),"literal existing alias macro");
  const F=I.sources.foundation.body;
  ck("foundation.carry.recursive",F.includes("| i + 1 => (q i + carry q i) / 10"),"DecimalDigits.carry");
  ck("foundation.symmetric.signature",norm(F).includes(norm("columnSum d L i = columnSum d L (L - 1 - i)")),"DecimalDigits.columnSum_symmetric");
  ck("foundation.bound",norm(F).includes(norm("∀ i, i < L → columnSum d L i ≤ 18")),"DecimalDigits.columnSum_bounded");
  ck("foundation.carry_bound",norm(F).includes(norm("∀ i, i ≤ L → carry q i ≤ 1")),"DecimalDigits.carry_bounded");
  ck("foundation.admissible",norm(F).includes(norm("(hc : Canonical n d L) : Admissible L (columnSum d L)")),"NormalizationBridge.canonical_admissible");
  const T=I.sources.terminal.body;
  ck("terminal.definition",norm(T).includes(norm("(List.range 2).any fun z => decide ((p+z)/10=b)")),"exact bit domain");
  ck("terminal.signature.guards",norm(T).includes(norm("(hd : ∀ j,j<K → d j≤9) (hi : 1≤i) (hend : i≤K)")),"i=6 requires own width at least6");
  ck("terminal.signature.conclusion",norm(T).includes(norm("terminalBit (columnSum d K (i-1)) (carry (columnSum d K) (K+1-i))=true")),"i=6 gives q5/far5");
  ck("terminal.same_physical_witness",T.includes("refine ⟨carry q (K-i),List.mem_range.mpr"),"next reflected carry at K-6");
  ck("terminal.status",I.sources.terminal.status==="SOURCE_ONLY_NATIVE_PENDING","no accepted status upgrade");
  const E=I.sources.late8.body;
  ck("late8.own_clock",norm(E).includes(norm("(ht : 100 ≤ t)")),"call at t-2 requires current t>=102");
  ck("late8.first_prefix",norm(E).includes(norm("wordPrefix (columnSum d L) 3 ≠ [11,14,2]")),"a=1,b=0");
  ck("late8.second_prefix",norm(E).includes(norm("wordPrefix (columnSum d L) 3 ≠ [11,14,11]")),"a=1,b=1");
  ck("late8.status",I.sources.late8.status==="SOURCE_ONLY_NATIVE_PENDING","accepted Forward coverage is distinct");
  ck("terminal_and_emission_min_width",5<9 && 6<=9 && 5<10 && 6<=10,"minimum retained R=9,K=10");
  const cornerIndices=[
    {R:9,reflected5:3,far5:4,nextFar:3},
    {R:10,reflected5:4,far5:5,nextFar:4},
    {R:11,reflected5:5,far5:6,nextFar:5},
    {R:12,reflected5:6,far5:7,nextFar:6}
  ];
  for(const c of cornerIndices)ck("indices.R"+c.R,c.R-1-5===c.reflected5&&c.R-5===c.far5&&c.R-6===c.nextFar,c);
  ck("scope.no_inverse_or_native",Object.values(I.restrictions).every(x=>x===0),I.restrictions);
  return {schema:"p196-010011-sixth-coupling-source-api-check-result-v1",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,qualification:"Static source/API identity checks and fixed index arithmetic only. The mathematical assessment is separate. No Lean execution or inverse/profile enumeration."};
}

