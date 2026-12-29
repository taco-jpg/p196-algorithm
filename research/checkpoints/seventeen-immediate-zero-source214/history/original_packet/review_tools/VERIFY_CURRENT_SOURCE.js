function verifyImmediateZeroSource(files, H) {
  const checks=[];
  const add=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,...(detail===null?{}:{detail})}); if(!pass)throw Error(name);};
  const src=files["source/OneEightLow111SeventeenImmediateZero.lean"];
  const aud=files["source/OneEightLow111SeventeenImmediateZeroAudit.lean"];
  const parent=files["reference/OneEightLow111SeventeenMatchedSuccessor.lean"];
  const parentAudit=files["reference/OneEightLow111SeventeenMatchedSuccessorAudit.lean"];
  const draft=files["history/Initial_Uncompiled_Draft.lean"];
  const delta=JSON.parse(files["SOURCE_DELTA.json"]);
  function declarations(t) {
    const starts=[...t.matchAll(/^(?:(private) )?(theorem|def) ([A-Za-z0-9_]+)/gm)];
    return starts.map((m,i)=>{
      const end=i+1<starts.length?starts[i+1].index:(t.indexOf("\n#check",m.index)>=0?t.indexOf("\n#check",m.index):t.length);
      const full=t.slice(m.index,end).trimEnd();
      const sep=full.indexOf(":= ");
      return {name:m[3],kind:m[2],private:!!m[1],full,head:sep<0?full:full.slice(0,sep).trimEnd(),body:sep<0?"":full.slice(sep)};
    });
  }
  function header(t,name) {
    const start=t.indexOf("theorem "+name);
    if(start<0)throw Error("Missing theorem "+name);
    const end=t.indexOf(" :\n",start);
    if(end<0)throw Error("Missing header split "+name);
    return t.slice(start+("theorem "+name).length,end);
  }
  function arity(h) {
    let depth=0,start=-1,total=0;
    for(let i=0;i<h.length;i++){
      if(h[i]==="("){if(depth===0)start=i+1;depth++;}
      else if(h[i]===")"){depth--;if(depth===0){const g=h.slice(start,i),colon=g.indexOf(":");if(colon<0)throw Error("No binder colon");total+=g.slice(0,colon).trim().split(/\s+/).length;}}
      if(depth<0)throw Error("Negative header depth");
    }
    if(depth!==0)throw Error("Unbalanced header");
    return total;
  }
  function balanced(t) {
    const stack=[],close={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of t){if(["(","[","{","⟨"].includes(c))stack.push(c);else if(close[c]&&stack.pop()!==close[c])return false;}
    return stack.length===0;
  }
  const sd=declarations(src),dd=declarations(draft),pd=declarations(parent),ad=declarations(aud);
  add("current source frozen identity",H.fingerprint(src).git_blob_sha1==="4cca55fbf07ffb7a952a29c678f7b8f45b9e8a45");
  add("current complete literal audit frozen identity",H.fingerprint(aud).git_blob_sha1==="c4c82cf16cb012872172767825c6dbba15d43ce7");
  add("accepted parent source exact",H.fingerprint(parent).git_blob_sha1==="fa45ae3a3da4984c4da269e4bd3a214530dc5999");
  add("accepted parent complete audit exact",H.fingerprint(parentAudit).git_blob_sha1==="a4c6c8c4b8cb9a30b4e8fc1390be54665d44cd5d");
  add("single parent source import",src.match(/^import .+$/gm).join("\n")==="import OneEightLow111SeventeenMatchedSuccessor");
  add("single new module audit import",aud.match(/^import .+$/gm).join("\n")==="import OneEightLow111SeventeenImmediateZero");
  add("source balanced delimiters",balanced(src));
  add("audit balanced delimiters",balanced(aud));
  add("thirteen declarations",sd.length===13);
  add("two public theorems",sd.filter(x=>x.kind==="theorem"&&!x.private).length===2);
  add("two named literal declarations",ad.length===2&&ad.every(x=>x.kind==="theorem"&&!x.private));
  add("same original18 wrapper header",header(src,"same_seventeen_immediate_zero_ports")===header(parent,"same_seventeen_filtered_successor"));
  add("generic22 arity",arity(header(src,"same_matched_zero_seven_successor_ports"))===22);
  add("wrapper18 arity",arity(header(src,"same_seventeen_immediate_zero_ports"))===18);
  add("literal generic22 arity",arity(header(aud,"literal_same_matched_zero_seven_successor_ports"))===22);
  add("literal wrapper18 arity",arity(header(aud,"literal_same_seventeen_immediate_zero_ports"))===18);
  add("literal wrapper exact parent telescope",header(aud,"literal_same_seventeen_immediate_zero_ports")===header(parentAudit,"literal_same_seventeen_filtered_successor"));
  add("one static draft adjustment",delta.operations.length===1&&delta.operations[0].after==="");
  const anchor="  obtain ⟨_matched,u17,ul,tl,rl,rHigh,_notAll⟩ := entry\n";
  add("exact whole draft inverse",src.replace(anchor,delta.operations[0].before+anchor)===draft);
  add("all draft declaration headers unchanged",sd.length===dd.length&&sd.every((x,i)=>x.name===dd[i].name&&x.head===dd[i].head));
  for(const name of ["row_bit","row_high","row_low","row_ng","room_after_nonhead","teen_residue"]){
    add("accepted helper exact reuse "+name,sd.find(x=>x.name===name).full===pd.find(x=>x.name===name).full);
  }
  for(const x of sd.filter(x=>x.name!=="same_seventeen_immediate_zero_ports"))add("other frozen declaration exact "+x.name,x.full===dd.find(y=>y.name===x.name).full);
  const qsrc=src.match(/^#(?:check|print axioms) .+$/gm);
  const qaud=aud.match(/^#(?:check|print axioms) .+$/gm);
  add("four ordered source commands",JSON.stringify(qsrc)===JSON.stringify([
    "#check same_matched_zero_seven_successor_ports","#print axioms same_matched_zero_seven_successor_ports",
    "#check same_seventeen_immediate_zero_ports","#print axioms same_seventeen_immediate_zero_ports"]));
  add("four ordered literal commands",JSON.stringify(qaud)===JSON.stringify([
    "#check literal_same_matched_zero_seven_successor_ports","#print axioms literal_same_matched_zero_seven_successor_ports",
    "#check literal_same_seventeen_immediate_zero_ports","#print axioms literal_same_seventeen_immediate_zero_ports"]));
  add("no placeholder or added axiom",!/\b(sorry|admit|native_decide)\b|^axiom\s|^unsafe\s/m.test(src+"\n"+aud));
  add("no known invalid proof API",!/\bby_contra\b|Nat\.strong_induction_on|rw[^\n]*Nat\.reduceMod/.test(src));
  const opaque=["MatchedZeroSevenPorts","SeventeenImmediateZeroPorts","HeadTenPositiveFirstExit","HeadTenPositiveExit","HeadTenTransientStep","HeadTenTransient","Matched","LowerMismatch","UpperMismatch","SeventeenZeroEntry","SeventeenZeroSuccessor"];
  for(const name of opaque)add("full literal expansion "+name,!new RegExp("\\b"+name+"\\b").test(aud));
  const build=new Function(files["review_tools/BUILD_LITERAL_AUDIT.js"]+";return buildImmediateZeroAudit;")();
  const generated=build(src,parentAudit);
  add("complete audit reproducible from current named/parent boundaries",generated.audit===aud);
  add("entire old literal conclusion retained",generated.wrapperConclusion.startsWith(generated.parentConclusion+" ∧\n"));
  add("whole parent returned before guarded appendix",src.includes("refine ⟨parent,?_⟩\n  intro matchedZero"));
  add("exact parent18 application",src.includes("P U W L k hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR hk entry"));
  add("generic22 exact application at same j",src.includes("P U W L j hP hU hT hR hLW hGrowP hPU hP0 hcU hcT hcR\n    atJ matchedZero uSeven uLow tLow rLow"));
  add("accepted same witness finite exit reused",src.includes("P U W j hP hGrowP hPU hP0 hj (Or.inr (Or.inl matched))"));
  add("accepted matched transition reused",src.includes("P U W j 0 hP room hGrowP hPU (by decide) matched"));
  add("actual three reflected bits retained",src.includes("let a := carry U (L-(j+1))")&&src.includes("let b := carry T (L-(j+1))")&&src.includes("let c := carry R (L-(j+1))"));
  add("strict next width retained",src.includes("j+1<W ∧"));
  add("Q next two through eight retained",src.includes("2≤Q j ∧ Q j≤8"));
  add("first-exit bound variables hygienic",aud.includes("∃ positiveFinish")&&aud.includes("∃ positiveBase")&&aud.includes("∀ transientIndex")&&aud.includes("∀ edgeIndex")&&!/\(\(k\)\+1\)<\(\(k\)\+1\)/.test(aud));
  const admission=JSON.parse(files["reference/ROOT_PARENT210_ADMISSION.json"]);
  add("actual parent source admitted",admission.exact_source===H.fingerprint(parent).git_blob_sha1&&admission.exact_audit===H.fingerprint(parentAudit).git_blob_sha1);
  add("actual parent three gates",admission.actual_gate_commands.length===3&&admission.actual_gate_commands.every(x=>x.returncode===0));
  add("actual parent original object",admission.actual_generated_object.bytes===999176&&admission.actual_generated_object.sha256==="989940f2bb919630b8b5dc2b166fce7ce6764b6f9821a5cf062060ba72b49567");
  return {schema:"p196-current-immediate-zero-source-data-checks-v1",status:"SOURCE_ONLY_UNCOMPILED",checks,count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,native_runs:0,accepted_stage_reruns:0,old_author_suites_rerun:0};
}
