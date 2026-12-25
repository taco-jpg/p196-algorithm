(I) => {
  const mod="P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour";
  const header="import P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition\n\n";
  const doc="/-!\nThe column after a selected first U-four, on the supplied A/E/U rows.\nThe seven-case profile keeps the next Q cover as an explicit conditional premise.\nThe separate no-immediate-NineRunState endpoint needs no next-Q cover or extra room.\nThe complete first-four state/profile is retained; every cut is an actual carry.\nNo inverse search, orbit census or native execution is part of this source.\n-/\n";
  const opens="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction ElevenSixFourteenUniformNineRun ElevenSixFourteenUniformFirstFourTransition\n";
  const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
  const body=[I.defs.outDef,I.defs.eDef,I.defs.aDef,I.helpers.back,I.helpers.growth,I.helpers.nongrowth,I.scalar,I.phaseScalars,I.physicalHelpers,I.aHelper,I.noStateHelper,I.public.type+I.public.body,I.second.type+I.second.body].join("\n");
  const pubs=[I.public,I.second],endpoints=pubs.map(p=>mod+"."+p.name);
  const source=header+doc+"namespace "+mod+"\n"+opens+options+"\n"+body+"\nend "+mod+"\n\n"+endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
  const expr=s=>s.slice(s.indexOf(" : Prop :=")+" : Prop :=".length).trim();
  const replace=(s,n,v)=>s.replace(new RegExp("\\b"+n+"\\b","g"),v);
  const expansions=[
    ["NineRunState a e u A E L ((i+1)+1) nextPhase",replace(replace(expr(I.parentDefs.run),"i","((i+1)+1)"),"k","nextPhase")],
    ["NineRunState a e u A E L i k",expr(I.parentDefs.run)],
    ["OutgoingNineProfile u L (i+1)",replace(expr(I.parentDefs.out),"j","(i+1)")],
    ["FirstFourPhaseProfile a e A E i k",expr(I.parentDefs.first)],
    ["AfterFourOutgoingProfile u L ((i+1)+1)",replace(expr(I.defs.outDef),"z","((i+1)+1)")],
    ["AfterFourEProfile e u E ((i+1)+1)",replace(expr(I.defs.eDef),"z","((i+1)+1)")],
    ["AfterFourAProfile a e u A i k",expr(I.defs.aDef)]
  ];
  const examples=pubs.map((p,index)=>{
    let example=p.type.replace("theorem "+p.name,"example");
    for(const [from,to] of expansions) example=example.split(from).join("("+to+")");
    const args="a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour"+(index===0?" hNextRoom hNextQ":"");
    return example+" := by\n  exact "+mod+"."+p.name+" "+args+"\n";
  });
  const auditHeader="import "+mod+"\n"+opens+options+"\n";
  const audit=auditHeader+examples.join("\n")+"\n"+endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
  const metadata={module:mod,imports:["P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition"],endpoints,audit_layout:"batched",audit_header:auditHeader,type_examples:examples,status:"SOURCE_ONLY_EXPLICIT_NEXT_Q_COVER_AND_NO_IMMEDIATE_STATE_NATIVE_PENDING"};
  return {source,audit,metadata,expansions};
}
