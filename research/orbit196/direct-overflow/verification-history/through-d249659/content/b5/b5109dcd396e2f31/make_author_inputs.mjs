function makeAuthorInputs(F, pin) {
  const source=F.source, audit=F.audit, parent=F.parent;
  const a=parent.indexOf("def ThreeSevenSevenNineEarlierAt");
  const z=parent.indexOf("\n\ntheorem refine_three_seven_seven_nine",a);
  if(a<0||z<0)throw Error("original parent declaration boundary");
  const decl=parent.slice(a,z);
  const parentBody=decl.slice(decl.indexOf(": Prop :=\n")+": Prop :=\n".length);
  const cut=parentBody.indexOf("\n    (Canonical");
  const parentPrefix=parentBody.slice(0,cut+1),parentTuple=parentBody.slice(cut+1);
  const newStart=source.indexOf("def ThreeSevenSevenNineSelectedAt");
  const newBodyStart=source.indexOf(": Prop :=\n",newStart)+": Prop :=\n".length;
  const newBodyEnd=source.indexOf("\n\n/-- Strengthen",newBodyStart);
  if(cut<0||newStart<0||newBodyEnd<0)throw Error("new predicate boundary");
  const newBody=source.slice(newBodyStart,newBodyEnd);
  const appended="    a=0 ∧ j=1 ∧ f=1 ∧ 10≤R ∧ 11≤n ∧ 8≤t ∧\n    _root_.Direct196Overflow.BTwelveFourTwelveSelectedReturn.TwelveFourTwelveFifteenEarlierAt\n      (t-1) R r";
  const newSourceBodies={};
  for(const [module,key]of[
    ["BSixFourteenFourteenReturn","source61414"],
    ["BThreeSevenSevenNineReturn","parent"],
    ["BSixTwoOneObstruction","accepted621_source"],
    ["BOneTenElevenOneReturn","source110111"],
    ["BSixTwoSixThreeObstruction","source6263"],
    ["BSixTwoSixSevenReturn","source6267"],
    ["BTwelveFourTwelveSelectedReturn","selected12412_source"],
    ["BFwdW3LateTwelveThirteenReuse","late_source"],
    ["BFwdW3TwelveThirteenReuse","early_source"],
    ["BThreeSevenSevenNineSelectedReturn","source"]])
    newSourceBodies["P196.Direct196Overflow."+module]=F[key];
  return {source,audit,parent,parentBody,parentPrefix,parentTuple,newBody,appended,
    plan:JSON.parse(F.plan),p124:JSON.parse(F.selected12412_plan),
    p98:JSON.parse(F.old3779_providers),earlyPlan:JSON.parse(F.early_plan),
    joins:JSON.parse(F.identity_joins),
    actualOutcomes:{accepted3779:JSON.parse(F.old3779_outcome),
      accepted621:JSON.parse(F.accepted621_outcome),
      accepted110111:JSON.parse(F.accepted110111_outcome)},
    newSourceBodies,pin};
}
