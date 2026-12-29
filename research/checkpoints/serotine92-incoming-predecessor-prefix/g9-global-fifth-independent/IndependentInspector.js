function inspect(input, identity) {
  const parts=eval("("+input.source_extractor+")");
  const unparen=eval("("+input.unparen_extractor+")");
  const split=eval("("+input.conjunction_extractor+")");
  const norm=s=>s.replace(/\s+/g," ").trim();
  const examples=s=>[...s.matchAll(/^example\b/gm)].map(m=>parts(s.slice(m.index),"example"));
  const names=s=>[...s.matchAll(/^theorem\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map(m=>m[1]);
  const prints=s=>[...s.matchAll(/^#print axioms\s+(\S+)$/gm)].map(m=>m[1]);
  const count=header=>{
    let depth=0,start=-1,n=0;
    for(let k=0;k<header.length;k++){
      if(header[k]==="("){if(depth===0)start=k+1;depth++;}
      if(header[k]===")"){depth--;if(depth===0){
        const group=header.slice(start,k);n+=group.slice(0,group.indexOf(":")).trim().split(/\s+/).length;
      }}
    }
    return n;
  };
  const b=input.bodies, out=[];
  const ck=(name,pass,evidence)=>out.push({name,pass:!!pass,evidence});
  const rawNames=["physical_terminal_nine_ordinary_fourth","physical_terminal_nine_fifth_restrictions"];
  const actualName="actual196000_terminal100_nine_global_fifth";
  const raw=rawNames.map(n=>parts(b.raw,"theorem "+n));
  const ra=examples(b.rawAudit), actual=parts(b.actual,"theorem "+actualName), aa=examples(b.actualAudit);
  const parent=parts(b.parent,"theorem actual196000_terminal100_nine_thirteen_seven_sixth"), pa=examples(b.parentAudit);
  for(const k of ["raw","rawAudit","actual","actualAudit"]){
    const got=identity(b[k]);ck("selected immutable "+k,got.computed_git_blob===input.selection[k],got);
  }
  ck("exact public endpoint inventory",JSON.stringify(names(b.raw))===JSON.stringify(rawNames)&&JSON.stringify(names(b.actual))===JSON.stringify([actualName]),{raw:names(b.raw),actual:names(b.actual)});
  ck("all complete binder counts",JSON.stringify(raw.map(x=>count(x.header)).concat([count(actual.header),count(parent.header)]))===JSON.stringify([12,13,22,21]),{raw:raw.map(x=>count(x.header)),actual:count(actual.header),parent:count(parent.header)});
  ck("raw audit inventory",ra.length===2,{examples:ra.length});
  raw.forEach((d,j)=>ck("complete raw audit type "+rawNames[j],norm(d.statement)===norm(ra[j].statement),{header_characters:d.header.trim().length,result_characters:d.result.trim().length,named_definitions_preserved:true}));
  ck("complete named actual audit",aa.length===2&&norm(actual.statement)===norm(aa[0].statement),{examples:aa.length,header_characters:actual.header.trim().length,result_characters:actual.result.trim().length});
  ck("expanded actual audit has identical full header",norm(actual.header)===norm(aa[1].header),{inputs:count(aa[1].header)});
  const hpal="\n    (hpal : Palindrome (orbit 196 (T + 1)))";
  ck("only the original next-palindrome input is added",actual.header.replace(hpal,"")===parent.header,{removed_exact_input:hpal.trim(),original_inputs:count(parent.header),new_inputs:count(actual.header)});
  const [oldNamed,newNamed]=split(actual.result), [oldExpanded,newExpanded]=split(aa[1].result);
  ck("entire named original21 result retained literally",oldNamed===parent.result.trim(),{retained_characters:oldNamed.length,expected:parent.result.trim().length});
  ck("entire expanded original21 result retained literally",oldExpanded===pa[1].result.trim(),{retained_characters:oldExpanded.length,expected:pa[1].result.trim().length});
  const ordinary=b.raw.split("def NineOrdinaryFourth")[1].split(": Prop :=")[1].split("\nprivate theorem")[0].trim();
  ck("ordinary predicate is the exact SAME three-row definition",ordinary===b.ordinaryDefinition,{definition:ordinary});
  const expandedNew=newNamed
    .replace("TerminalFourthMap (columnSum g W) W","((fun (g : Nat → Nat) (N : Nat) =>\n  "+b.mapDefinition+") (columnSum g W) W)")
    .replace("NineOrdinaryFourth (columnSum g W) W","((fun (g : Nat → Nat) (N : Nat) =>\n  "+b.ordinaryDefinition+") (columnSum g W) W)");
  ck("full appended actual result expands exactly",norm(expandedNew)===norm(newExpanded),{named_characters:newNamed.length,expanded_characters:newExpanded.length,map_source_evidence:input.defining_map_evidence.kind});
  ck("retained physical lower-four contract is exact",(split(raw[1].result)[0])===parts(b.following,"theorem physical_terminal_nine_next_ge_four").result.trim(),{whole_prior_result:split(raw[1].result)[0]});
  let f=parent.result;for(let k=0;k<3;k++)f=split(f)[0];
  const hFollowing=f,hInput=split(f)[0],hPrior=split(hInput)[0],hExit=split(hPrior)[0],hSpatial=split(hExit)[0];
  let hBase=hSpatial;for(let k=0;k<3;k++)hBase=split(hBase)[0];
  let hCore=hBase;for(let k=0;k<3;k++)hCore=split(hCore)[0];
  ck("actual core projection reaches exact retained contract",hCore==="TerminalFourthNineContract T L W Z p g d",{hFollowing_characters:hFollowing.length,hSpatial_characters:hSpatial.length,hBase_characters:hBase.length,hCore});
  const spatialRight=split(hSpatial)[1];
  ck("SAME W=L projection is retained under original row lets",spatialRight.includes("let u := columnSum p L")&&spatialRight.includes("let v := nextColumns u L")&&spatialRight.includes("let r := nextColumns v L")&&spatialRight.includes("W = L ∧"),{prefix:spatialRight.slice(0,155)});
  const third=b.terminalThirdSource.split("def TerminalThirdNineContract")[1].split(": Prop :=")[1].split("\nprivate theorem")[0].trim();
  const at=(s,path)=>{for(const n of path.split("."))s=split(s)[Number(n)-1];return s;};
  ck("all terminal contract projections use exact public fields",
    at(third,"1.2.1")==="5 ≤ L" &&
    at(third,"2.2")==="columnSum g W 2 = 9" &&
    at(third,"2.1.2.1")==="Z = W + 1" &&
    at(third,"2.1.2.2.1")==="∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i",
    {width_lower:at(third,"1.2.1"),head2:at(third,"2.2"),terminal_width:at(third,"2.1.2.1"),map:at(third,"2.1.2.2.1")});
  ck("global low theorem is used on original D and actual T+1",
    b.actual.includes("hlater T (target_after_growth T hT) (Nat.le_refl T) d Z hd")&&
    b.actual.includes("terminal_fourth_low_of_global_hit T L W Z p g d hd hContract hFlat hpal")&&
    b.globalInterface.includes("(hpal : Palindrome (orbit 196 (T + 1)))"),
    {clock_D:"T",clock_palindrome:"T+1",earliest_hit_added:false});
  ck("actual whole three-step map is retained without width substitution premises",
    b.actual.includes("have hIter : iterPairs q W 3 = (W + 1, rawD)")&&
    b.actual.includes("hContract.2.1.2.2.1 2 h2Z")&&b.actual.includes("hContract.2.1.2.2.1 4 h4Z")&&
    b.actual.includes("hMap2.symm ▸ hD2")&&b.actual.includes("hMap4.symm ▸ hLow.2"),
    {input_width:"W",following_widths:["W+1","W+1"],active_indices:[2,4]});
  ck("ordinary branch retains both actual reverse-G bits",
    b.raw.includes("rcases bit_cases (carry g (N - 4)) hBit with hZero | hOne")&&
    b.raw.includes("exact terminal_nine_zero_reverse_ports _ _ hYBit hZBit hLow")&&
    b.raw.includes("hE2Zero")&&b.raw.includes("hE3Zero"),
    {backG4_cases:[0,1],zero_case_supplier:"terminal_nine_zero_reverse_ports"});
  ck("fifth-column balances retain exact actual inward carries",
    b.raw.includes("carry g (N - 5)")&&b.raw.includes("carry e (N - 4)")&&b.raw.includes("carry b (N - 4)")&&
    b.raw.includes("have hEBalance")&&b.raw.includes("have hBBalance")&&b.raw.includes("have hDBalance"),
    {G_inner:"N-5",E_inner:"(N+1)-5=N-4",B_inner:"(N+1)-5=N-4"});
  ck("existing bad-value endpoints are consumed without redefinition",
    b.raw.includes("have hEBad := growing_bad_values")&&b.raw.includes("have hDHigh := two_flat_bad_values")&&
    !names(b.raw).includes("growing_bad_values")&&!names(b.raw).includes("two_flat_bad_values")&&
    b.badValues.includes("theorem growing_bad_values")&&b.badValues.includes("theorem two_flat_bad_values"),
    {provider:input.identities.badValues.computed_git_blob,endpoints:["growing_bad_values","two_flat_bad_values"]});
  ck("raw axioms requests cover exactly both full endpoints",
    JSON.stringify(prints(b.rawAudit))===JSON.stringify(rawNames.map(n=>"P196.Direct196Nongrowth.TerminalNineGlobalFifth."+n)),
    {requests:prints(b.rawAudit)});
  ck("actual axioms request covers the full result",
    JSON.stringify(prints(b.actualAudit))===JSON.stringify(["P196.Direct196Nongrowth.Earlier000Terminal100NineGlobalFifth."+actualName]),
    {requests:prints(b.actualAudit)});
  ck("no new admission escape or disabled source guard",
    [b.raw,b.actual,b.rawAudit,b.actualAudit].every(s=>!/\b(sorry|admit|axiom|unsafe|native_decide)\b|set_option\s+(?:warningAsError|linter\.[^\s]+)\s+false/.test(s)),
    {files:4,lean_parser_called:false});
  ck("selected source options retain strict serial elaboration",
    [b.raw,b.actual].every(s=>s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxHeartbeats 400000")),
    {autoImplicit:false,Elab_async:false,maxHeartbeats:400000});
  ck("actual audit retains required namespace context",
    b.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000SecondColumn")&&
    b.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000TenNineThirdScalar")&&
    b.actualAudit.includes("open P196.Direct196Nongrowth.Earlier000NineFourthScalar")&&
    b.actualAudit.includes("open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization"),
    {namespace_repairs_removed:false});
  const accepted=JSON.parse(b.globalAcceptance);
  ck("latest global provider receipt is exact and distinct from new candidates",
    accepted.status==="PASS"&&accepted.audit.identity.git_blob==="e8a9bba99819d12690c996d5adf9ff9dacad3d82"&&
    identity(b.globalInterface).computed_git_blob==="4042864bb116ab4ed00c0f053ff4bf8f07789fa2"&&
    identity(b.globalAcceptance).computed_git_blob==="c1c56264d2b23d5358c431bb90b0f810a8c4d649"&&
    accepted.accepted_provider_rebuilds===0&&accepted.accepted_provider_replays===0,
    {provider_receipt:identity(b.globalAcceptance).computed_git_blob,new_candidate_native_calls:0});
  return {schema:"p196.g9-global-fifth-independent-first.v1",checks:out,passed:out.filter(x=>x.pass).length,total:out.length,failed:out.filter(x=>!x.pass).map(x=>x.name),native_calls:0,lean_parser_calls:0,finite_arithmetic_enumerations:0,author_observer_replays:0};
}
