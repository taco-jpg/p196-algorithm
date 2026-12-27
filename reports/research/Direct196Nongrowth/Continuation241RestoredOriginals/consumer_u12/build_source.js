function p196TwelveTools(H) {
  const json = x => JSON.stringify(x, null, 2) + "\n";
  const esc = x => x.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
  const count = (s,x) => s.split(x).length-1;
  function one(s,oldText,newText,label) {
    if (count(s,oldText)!==1) throw Error(label+": expected one occurrence");
    return s.replace(oldText,newText);
  }
  function balanced(s) {
    const stack=[], close={")":"(","]":"[","}":"{"};
    for (let i=0;i<s.length;i++) {
      const c=s[i];
      if ("([{".includes(c)) stack.push(c);
      else if (")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("unbalanced delimiters at "+i);
      }
    }
    if(stack.length) throw Error("unclosed delimiters");
    return true;
  }
  function signature(s, name, kind="theorem") {
    const re = kind==="example" ? /^example\b/gm : new RegExp("^(?:private )?"+kind+" "+esc(name)+"\\b","gm");
    const m=re.exec(s); if(!m) throw Error("declaration absent "+name);
    const start=m.index, after=start+m[0].length;
    const stack=[], close={")":"(","]":"[","}":"{"};
    let colon=-1, end=-1;
    for(let i=after;i<s.length;i++) {
      const c=s[i];
      if(!stack.length && colon<0 && c===":" && s[i+1]!=="=") colon=i;
      if(!stack.length && s.slice(i,i+5)===":= by") { end=i; break; }
      if("([{".includes(c)) stack.push(c);
      else if(")]}".includes(c)) {
        if(stack.pop()!==close[c]) throw Error("header mismatch "+name+" at "+i);
      }
    }
    if(colon<0||end<0) throw Error("header boundary "+name);
    const binderText=s.slice(after,colon), names=[], groups=[];
    for(let i=0;i<binderText.length;) {
      if(/\s/.test(binderText[i])) {i++;continue;}
      if(!"([{".includes(binderText[i])) throw Error("unexpected binder token "+name);
      const b=i, st=[binderText[i++]];
      while(st.length && i<binderText.length) {
        const c=binderText[i++];
        if("([{".includes(c)) st.push(c);
        else if(")]}".includes(c) && st.pop()!==close[c]) throw Error("binder mismatch");
      }
      const g=binderText.slice(b,i), j=g.indexOf(":");
      if(j<0) throw Error("untyped binder "+g);
      const ns=g.slice(1,j).trim().split(/\s+/);
      names.push(...ns);groups.push(g);
    }
    return {start,after,colon,end,header:s.slice(start,end),binderText,groups,names,
      source_type:s.slice(after,end).trim(),returnType:s.slice(colon+1,end).trim()};
  }
  function decl(s,name) {
    const re=new RegExp("^(?:private )?(?:theorem|def) "+esc(name)+"\\b","gm");
    const m=re.exec(s);if(!m) throw Error("missing helper "+name);
    const n=/^(?:(?:private )?(?:theorem|def)\b|#print\b|end\b)/gm;
    n.lastIndex=m.index+m[0].length;
    const next=n.exec(s),end=next?next.index:s.length;
    return s.slice(m.index,end).trimEnd()+"\n";
  }
  function replaceNames(s,map) {
    return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,x=>Object.prototype.hasOwnProperty.call(map,x)?map[x]:x);
  }
  function exactPin(text,pin,label) {
    const a=H.textPin(text);
    for(const k of ["bytes","sha256","git_blob"]) if(pin[k]!==undefined&&a[k]!==pin[k]) throw Error(label+" "+k);
    return a;
  }
  return {json,esc,count,one,balanced,signature,decl,replaceNames,exactPin};
}

function buildActualPairedTwelve(I) {
  "use strict";
  const H=new Function(I.hash_source+";return {textPin};")();
  const U=p196TwelveTools(H), {json,count,one,balanced,signature,decl,replaceNames,exactPin}=U;
  const checks=[];
  function check(ok,name,evidence) {
    const row={name,passed:!!ok};
    if(evidence!==undefined) row.evidence=evidence;
    checks.push(row); if(!ok) throw Error(name);
  }
  const c=I.context;
  for(const [path,pin] of Object.entries(I.context_pins))
    check(JSON.stringify(H.textPin(c[path]))===JSON.stringify(pin),"Exact replay input: "+path,pin);
  const oldStem="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourAncestorFollowing";
  const newStem="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedTwelveSelected";
  const oldModule="P196.Direct196Nongrowth."+oldStem, module="P196.Direct196Nongrowth."+newStem;
  const oldName="actual196_q_sixteen_five_nine_swapped_r_five_four_ancestor_following";
  const name="actual196_q_sixteen_five_nine_swapped_r_five_four_paired_twelve_selected";
  const coreModule="P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected";
  const coreName="physical_twelve_alias_selected_exit";
  const psrc=c["parent_source.lean.txt"], pold=c["parent_original_source.lean.txt"];
  const pa=c["parent_audit.lean.txt"], pd=JSON.parse(c["parent_delta.json"]);
  const pep=JSON.parse(c["parent_original_endpoints.json"]);
  const cs=c["core_source.lean.txt"], cold=c["core_original_source.lean.txt"];
  const ca=c["core_audit.lean.txt"], cep=JSON.parse(c["core_original_endpoints.json"]);
  const repair=JSON.parse(c["dependency_repair_packet.json"]);
  const oldReview=JSON.parse(c["core_r2_independent_review.json"]);
  const failure=JSON.parse(c["original_failure_bundle.json"]);
  check(H.textPin(psrc).git_blob==="aecedd13cf913712ce463858f299132bba3a124f","Current parent proof-repair source identity");
  check(H.textPin(cs).git_blob==="97a04d6ad0bd4d07db9262a484ff7bfe640344a6","Current core analytic-repair source identity");
  check(H.textPin(c["dependency_repair_packet.json"]).git_blob==="da42fb9eb61c244f09ae6c365fac8a7198b20615","Actual combined repair packet identity");
  check(H.textPin(c["original_failure_bundle.json"]).git_blob==="a5d869582988e6fd3a23dfa74b5039c9d41e2813","Actual preserved original failure bundle");
  const ph=signature(psrc,oldName), poh=signature(pold,oldName);
  check(ph.header===poh.header,"Repaired parent retains the entire original public header");
  check(pa===repair.files["AncestorFollowingAudit.lean.txt"].content,"Parent complete imported audit unchanged");
  check(ca===repair.files["TwelveImmediateSelectedAudit.lean.txt"].content,"Core complete full2 audit unchanged");
  let inverseParent=psrc;
  for(const [i,d] of [...repair.proof_deltas.following.patches].reverse().entries()) {
    inverseParent=one(inverseParent,d.after,d.before,"Parent inverse "+i);
    check(true,"Parent proof-repair inverse span "+i);
  }
  check(inverseParent===pold,"Full parent inverse restores the failed original source");
  const rd=repair.proof_deltas.twelve;
  check(one(cs,rd.after,rd.before,"Core inverse")===cold,"Full core inverse restores original R2 source");
  for(const e of cep.endpoints) {
    check(signature(cs,e.name).header===signature(cold,e.name).header,"Core unchanged full public header: "+e.name);
    check(signature(cs,e.name).source_type===e.source_type,"Core exact original endpoint contract: "+e.name);
    check(signature(cs,e.name).names.length===e.argument_count,"Core endpoint arity: "+e.name,e.argument_count);
  }
  check(oldReview.source.git_blob===H.textPin(cold).git_blob,"Historical core review binds historical source only");
  check(failure.records.length===2,"Both actual original dependency failures retained");
  const frParent=failure.records.find(r=>r.result.module===oldModule), frCore=failure.records.find(r=>r.result.module===coreModule);
  check(frParent.result.status==="FAILED"&&frParent.result.stages.length===1&&frParent.result.stages[0].exit_code===1,"Parent original failed compilation only");
  check(frCore.result.status==="FAILED"&&frCore.result.stages.length===1&&frCore.result.stages[0].exit_code===-9,"Core original exited minus nine before replay/audit");
  check(frCore.raw_log.bytes===0&&frCore.raw_log.text==="","Original core raw log is empty; cause is not inferred");
  const ch=signature(cs,coreName), ce=cep.endpoints.find(e=>e.name===coreName);
  const cah=signature(ce.audit_example,"","example");
  const profileBody="u p=12 →\n  ("+ch.returnType+")";
  const profile="def PairedTwelveSelectedProfile\n    (e u : Nat → Nat) (E L p selected : Nat) : Prop :=\n  "+profileBody+"\n";
  const profileInstance="PairedTwelveSelectedProfile (columnSum e E) u E L (k+2*pairCount+1) selected";
  const oldTail=pd.new_tail, newTail=oldTail+" ∧ "+profileInstance;
  const header=one(ph.header,oldTail,newTail,"Complete existential tail").replace("theorem "+oldName,"theorem "+name);
  check(one(header.replace("theorem "+name,"theorem "+oldName),newTail,oldTail,"Header inverse")===ph.header,"Whole public header has an exact parent inverse");
  const boundary="  obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom⟩ := hOldSelected selected hSelectedExit";
  check(count(psrc,boundary)===1,"Unique original selected-proof boundary");
  const cut=psrc.indexOf(boundary,ph.end), prefix=psrc.slice(ph.end,cut);
  const previousCall="ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourPairedRoomThree.actual196_q_sixteen_five_nine_swapped_r_five_four_paired_room_three";
  const currentCall=oldStem+"."+oldName;
  const newPrefix=one(prefix,previousCall,currentCall,"Parent call replacement");
  check(one(newPrefix,currentCall,previousCall,"Prefix inverse")===prefix,"Reused witness/parent prefix differs only by parent call");
  check(prefix===pold.slice(poh.end,pold.indexOf(boundary,poh.end)),"No failed ancestor branch proof is copied into the new prefix");
  const next=c["MirroredNext.lean.txt"], accepted=JSON.parse(c["accepted_next_and_nine.json"]);
  exactPin(next,accepted.next_acceptance.source,"Accepted MirroredNext source");
  check(H.textPin(next).git_blob==="c3b01771ef0a47189a484f114bd6bc43ff78f507","Literal primitive supplier is the current accepted MirroredNext");
  const helperNames=["growth_equation","reflected_carry"], copied=helperNames.map(n=>decl(next,n));
  const opens=psrc.slice(psrc.indexOf("open DecimalDigits"),psrc.indexOf("def FirstMirroredAncestorProfile"));
  const source=
    "import "+oldModule+"\nimport "+coreModule+"\n\n"+
    "/- Preserve the complete actual parent and refine every U12 terminal of its SAME paired-stop witness. -/\n"+
    "namespace "+module+"\n"+opens+
    "open "+oldModule+"\nopen "+coreModule+"\n\n"+
    profile+"\n"+copied.join("\n")+"\n"+I.new_helpers+"\n"+
    header+newPrefix+I.selected_proof+"\n#print axioms "+name+"\nend "+module+"\n";
  const sh=signature(source,name);
  check(sh.names.length===13,"New endpoint retains exactly thirteen public arguments",sh.names);
  check(sh.binderText===ph.binderText,"Every original public binder is byte-identical");
  check(JSON.stringify(sh.names)===JSON.stringify(pep.endpoints[0].argument_names),"Original public argument names and order preserved");
  check(source.match(/^theorem /gm).length===1,"Exactly one public theorem");
  check(count(source,"def PairedTwelveSelectedProfile")===1,"Exactly one additive profile definition");
  check(count(header,"FirstMirroredAncestorProfile")===count(ph.header,"FirstMirroredAncestorProfile"),"Earlier complete ancestor profile retained");
  check(count(header,profileInstance)===1,"One implication is appended at the SAME paired stop");
  check(!/\bomega\b/.test(newPrefix+I.selected_proof),"Public proof composes bounded helpers without broad arithmetic automation");
  check(!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(source),"No placeholder, unsafe, or unavailable tactic bypass");
  check(!/^\s*(?:set_option\s+(?:maxHeartbeats|maxRecDepth)\s+0)/m.test(source),"No unlimited elaboration option");
  check(source.includes("set_option maxHeartbeats 4000000"),"Inherited heartbeat limit unchanged");
  check(source.includes("set_option maxRecDepth 100000"),"Inherited recursion limit unchanged");
  for(let i=0;i<helperNames.length;i++) check(decl(source,helperNames[i])===copied[i],"Literal private helper copy: "+helperNames[i],H.textPin(copied[i]));
  const coreAuditReturn=replaceNames(cah.returnType,{e:"(columnSum e E)",p:"twelveStop"});
  const expandedProfile="let twelveStop := k+2*pairCount+1;\nu twelveStop=12 →\n("+coreAuditReturn+")";
  const oldExt=pd.new_full_audit_extension;
  check(oldExt.endsWith(")"),"Original full audit extension has its existential closing delimiter");
  const newExt=oldExt.slice(0,-1)+" ∧ ("+expandedProfile+"))";
  let audit=one(pa,oldExt,newExt,"Expanded audit extension");
  audit=audit.split(oldModule).join(module).split(oldName).join(name);
  const inverseAudit=one(audit.split(module).join(oldModule).split(name).join(oldName),newExt,oldExt,"Complete audit inverse");
  check(inverseAudit===pa,"Complete literal imported audit has an exact parent inverse");
  const ah=signature(audit,"","example");
  check(ah.binderText===sh.binderText,"Imported audit has all thirteen exact public binders");
  check(count(audit,"\nexample\n")===1,"One full imported type example");
  check(count(audit,"#print axioms ")===1,"One exact endpoint axiom query");
  check(count(audit,"exact "+module+"."+name+" ")===1 || count(audit,"exact "+name+" ")===1,"Audit checks the actual exported theorem");
  for(const n of ["PairedTwelveSelectedProfile","FirstMirroredAncestorProfile","PairedTerminalProfile","MirroredPairedStop","AfterTwelvePoint","TwelveSelectedRows","TwelveSuccessorRows"])
    check(!new RegExp("\\b"+n+"\\b").test(audit),"Audit expands profile literally: "+n);
  check(balanced(sh.header),"Complete new public statement delimiters balanced");
  check(balanced(ah.header),"Complete imported type delimiters balanced");
  check(count(I.selected_proof,"hOldSelected selected hSelectedExit")===1,"SAME selected witness is consumed once");
  check(count(I.selected_proof,"pairCount,")===2,"Original pairCount is projected and returned without reselection");
  check(I.selected_proof.includes("hRoomAt : p+2<E := hRoom"),"Required physical room is inherited from the SAME stop");
  check(I.selected_proof.includes("hStop.1")&&I.selected_proof.includes("hFrame.1")&&I.selected_proof.includes("hFrame.2.1"),"Actual matched previous value and carry come from the retained stop frame");
  check(I.selected_proof.includes("heAdm.2.2.1 p hpE"),"Current E upper bound comes from actual admissibility");
  check(I.selected_proof.includes("growth_equation (columnSum e E) E p")&&I.selected_proof.includes("reflected_carry (columnSum e E) E p"),"Both actual growth and reflected equations are used");
  check(I.selected_proof.includes("terminal_twelve_next_cuts u L p selected"),"Strict U12 and all outgoing cuts come from the retained terminal profile");
  check(count(I.selected_proof,"physical_twelve_alias_selected_exit")===1,"Single complete twenty-five-argument core call");
  const callSuffix="(columnSum e E) u E L p selected heAdm hu hLE heg heu hcU hcT hcR\n    hRoomAt hAliases hUL hUB hTL hTB hRL hRB hBefore\n    (fun r hr hBeforeSelected =>\n      hNine r (Nat.le_trans hKP (Nat.le_of_lt hr)) hBeforeSelected) hExit";
  check(I.selected_proof.includes(callSuffix),"Exact argument order for full25 application");
  check(!/carry \(columnSum e E\) p\s*=\s*0/.test(I.selected_proof),"No extra zero low-E carry assumption");
  check(I.selected_proof.includes("hNine r (Nat.le_trans hKP (Nat.le_of_lt hr)) hBeforeSelected"),"Future Q9 cover is transported from SAME selected prefix");
  const terminal=c["PairedTerminal.lean.txt"], frame=c["PairedFirstExit.lean.txt"];
  for(const n of ["MirroredStrictTerminalRows","MirroredSelectedTerminalRows","PairedTerminalProfile"])
    check(decl(terminal,n).length>0,"Exact supplied terminal definition available: "+n);
  for(const n of ["MirroredPairFrame","MirroredPairedStop"])
    check(decl(frame,n).length>0,"Exact supplied stop definition available: "+n);
  check(count(I.new_helpers,"hTwelve.symm.trans hBad")===5,"All incompatible terminal branches use typed numeral contradiction");
  check(!/\bomega\b/.test(decl(I.new_helpers,"terminal_twelve_next_cuts")),"No arithmetic automation over large terminal disjunction");
  check(profileBody.includes("selected=q")&&profileBody.includes("e p=13"),"Result states immediate SAME selected and the surviving E13 alias");
  check(profileBody.includes("u q=3")&&profileBody.includes("e q=9"),"Result retains actual next U3/E9");
  check(profileBody.includes("AfterTwelvePoint u L q")&&profileBody.includes("TwelveSelectedRows"),"Complete core point and all selected alternatives retained");
  for(const q of [10,11,14]) check(coreAuditReturn.includes("(Q q)="+q),"Literal selected row retained: Q="+q);
  const suppliedAliases=[];
  for(const [value,back,nextCarry] of [[4,0,0],[13,1,1]])
    for(const beta of [0,1]) for(const inner of [0,1]) {
      const facts={value,beta,inner,back,nextCarry};
      check(Math.floor((value+inner)/10)===back&&Math.floor((value+beta)/10)===nextCarry&&
        12+10*(nextCarry+beta)===value+(8+9*beta)+beta+back&&
        value+back===4+10*nextCarry,"Corroborate one explicitly derived alias assignment",facts);
      suppliedAliases.push(facts);
    }
  const sourcePin=H.textPin(source),auditPin=H.textPin(audit);
  const endpoint={name,fully_qualified_name:module+"."+name,argument_count:13,argument_names:sh.names,
    source_type:sh.source_type,audit_example:audit.slice(ah.start,audit.indexOf("\n#print axioms",ah.start)).trimEnd()+"\n",
    full_expanded_type:ah.source_type};
  const dependencies={
    parent:{module:oldModule,current_source:H.textPin(psrc),original_packet:"165ffaeade24d2c6676a2e5c1f957232e449b32a",original_source:H.textPin(pold),audit:H.textPin(pa),
      current_repair_packet:H.textPin(c["dependency_repair_packet.json"]),public_header_unchanged:true,native_status:"UNCOMPILED_REPAIR_AFTER_ORIGINAL_COMPILE_FAILURE",independent_repair_review:"PENDING"},
    core:{module:coreModule,current_source:H.textPin(cs),original_packet:"256cdcccdf66cf08e664465f011430edc99e2649",original_source:H.textPin(cold),audit:H.textPin(ca),
      current_repair_packet:H.textPin(c["dependency_repair_packet.json"]),historical_source_review:H.textPin(c["core_r2_independent_review.json"]),public_headers_unchanged:true,native_status:"UNCOMPILED_REPAIR_AFTER_ORIGINAL_EXIT_MINUS_9_EMPTY_LOG",independent_repair_review:"PENDING"},
    original_failures:{pin:H.textPin(c["original_failure_bundle.json"]),acquisition:"Read only previously preserved Git data; no original provider acquisition.",cause_of_core_exit:"UNKNOWN"},
    literal_helpers:{module:"P196.Direct196Nongrowth.ElevenFiveFourMirroredNext",source:H.textPin(next),acceptance:"Retained complete Root acceptance in context/accepted_next_and_nine.json; no object acquisition or replay."}
  };
  const delta={schema:"p196-actual-paired-twelve-whole-parent-delta-v1",oldmodule:oldModule,module,parent_source:H.textPin(psrc),parent_original_source:H.textPin(pold),parent_audit:H.textPin(pa),
    old_tail:oldTail,new_tail:newTail,old_full_audit_extension:oldExt,new_full_audit_extension:newExt,added_profile:profileBody,expanded_profile:expandedProfile,
    original_public_name:oldName,current_public_name:name,prefix_before:prefix,prefix_after:newPrefix,
    complete_public_header_inverse_exact:true,complete_audit_inverse_exact:true,
    new_domain_premises:0,selected_rechosen:false,pairCount_rechosen:false,entire_parent_conclusion_retained:true};
  const provenance={schema:"p196-actual-paired-twelve-literal-helper-provenance-v1",supplier_source:H.textPin(next),
    supplier_context:"context/MirroredNext.lean.txt",supplier_acceptance_context:"context/accepted_next_and_nine.json",
    copies:helperNames.map((name,i)=>({name,visibility:"private literal copy",pin:H.textPin(copied[i]),complete_text:copied[i]}))};
  const files={}; function put(path,content){files[path]={...H.textPin(content),content};}
  put(newStem+".lean.txt",source);put("ImportedAudit.lean.txt",audit);
  put("ENDPOINTS.json",json({schema:"p196-actual-paired-twelve-selected-source-v1",module,source:sourcePin,audit:auditPin,
    imports:[oldModule,coreModule],full_endpoint_count:1,endpoints:[endpoint],status:"SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW",dependency_bindings:dependencies}));
  put("CONCLUSION_DELTA.json",json(delta));put("LITERAL_HELPER_PROVENANCE.json",json(provenance));
  put("DEPENDENCY_STATUS.json",json(dependencies));
  put("NewHelpers.lean.inc",I.new_helpers);put("SelectedProof.lean.inc",I.selected_proof);
  put("build_source.js",I.builder_source);put("BYTE_HASH.js",I.hash_source);
  put("CONSTRUCTION_HISTORY.json",json(I.construction_history));
  put("PROOF.md",I.proof_text);
  for(const [path,text] of Object.entries(c)) put("context/"+path,text);
  const report={schema:"p196-actual-paired-twelve-selected-author-data-checks-v1",status:"PASS",execution:"Actual pure JavaScript execution in Functions; no host, Lean, compiler, kernel, or imported audit execution.",
    module,source:sourcePin,audit:auditPin,full_endpoint_count:1,argument_counts:[13],check_count:checks.length,checks,
    supplied_alias_corroboration:suppliedAliases,assignment_search:false,
    copied_helpers:helperNames,whole_parent_inverse:true,full_audit_inverse:true,new_public_premises:0,
    native_processes:0,provider_original_acquisitions:0,ref_actions:0,
    qualification:"Author structural and data checks are not an independent source review or native acceptance. Current dependencies are uncompiled repairs; historical review pins are not relabeled."};
  put("AUTHOR_CHECKS.json",json(report));
  const packet={schema:"p196-actual-paired-twelve-selected-source-packet-v1",status:"SOURCE_ONLY_UNCOMPILED_PENDING_INDEPENDENT_REVIEW",
    module,source_path:newStem+".lean.txt",audit_path:"ImportedAudit.lean.txt",source:sourcePin,audit:auditPin,
    full_endpoint_count:1,endpoint_argument_counts:[13],dependency_bindings:dependencies,files};
  return {packet,packet_raw:json(packet),report,source,audit,context_manifest:I.context_pins};
}
